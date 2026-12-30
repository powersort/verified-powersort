# The proof

This is the proof of the two guarantees of Powersort's merge policy, as it is formalized in `Powersort/`. It follows Section 3 of *Multiway Powersort* [1] for $`k=2`$. The [page with the pictures](https://powersort.github.io/verified-powersort/) explains the same proof with less notation.

## Words and notation

As in [1]: the input consists of runs $`R_0,\dots,R_{r-1}`$ with lengths $`L_i`$, $`n=\sum_i L_i`$, and normalized lengths $`\ell_i=L_i/n`$. The boundary $`B_i`$ between $`R_{i-1}`$ and $`R_i`$ has the **midpoint interval** $`(a_i,b_i]`$, from the middle of $`R_{i-1}`$ to the middle of $`R_i`$, as fractions of $`n`$. Its **power** is

```math
P_i=\min\{p\in\mathbb N : \lfloor a_i 2^p\rfloor<\lfloor b_i 2^p\rfloor\},
```

the least $`p`$ such that $`(a_i,b_i]`$ contains a multiple of $`2^{-p}`$. $`d_i`$ is the depth of $`R_i`$ in the merge tree, so the number of merges that it takes part in. $`M=\sum_i d_iL_i`$ is the merge cost, and $`\mathcal H=\sum_i \ell_i\lg(1/\ell_i)`$ the entropy.

The pictures, the names in Lean and the comments there use the same few words:

| word | in the picture | in formulas | in Lean |
|---|---|---|---|
| level | a row; level 1 is on top | $`p`$ | `p`, `P` |
| pole | stands at a multiple of $`n/2^p`$ and reaches up to level $`p`$ | multiple of $`2^{-p}`$ | `poles n p a` counts those that reach level $`p`$, up to `a` |
| rod | drops onto the tallest pole in its way | midpoint interval $`(a_i,b_i]`$ | `power n a b` is the level where it lands |
| slab | one merge, as wide as the runs that it joins, on the level of its power | inner node of the merge tree | `MergeTree.node P l r` |
| box | hangs above a run of length $`L`$ | $`\lfloor\lg(n/L)\rfloor+2`$ levels | `box n L` |
| column | a run and the slabs above it | $`R_i`$ and its $`d_i`$ merges | `MergeTree.columns` |

Lean works with whole numbers only. So positions are doubled and not normalized: a run that starts at index $`s`$ and has length $`L`$ has the middle `mid s L = 2*s + L`, which stands for $`(2s+L)/(2n)`$, and `poles n p a` is $`\lfloor a\,2^p/(2n)\rfloor`$.

## The proof on one page

### Poles and rods (`Power.lean`)

1. **A long rod always finds a pole** (`pole_of_long`): if $`b-a\ge 2^{-p}`$, then $`\lfloor a2^p\rfloor<\lfloor b2^p\rfloor`$.
2. **No rod drops deep** (`power_pos`, `power_le_log`): the middles of neighboring runs are at least $`1/n`$ apart, so $`1\le P_i\le\lfloor\lg n\rfloor+1`$.
3. **Both rods of a run land inside its box** (`boundaryPower_le`): $`(a_i,b_i]`$ and $`(a_{i+1},b_{i+1}]`$ each contain half of $`R_i`$, so their length is at least $`\ell_i/2\ge 2^{-(\lfloor\lg(n/L_i)\rfloor+2)}`$. By 1, $`P_i`$ and $`P_{i+1}`$ are at most $`\lfloor\lg(n/L_i)\rfloor+2`$.
4. **Every second pole is taller** (`poles_half`): $`\lfloor a2^p\rfloor=\lfloor\lfloor a2^{p+1}\rfloor/2\rfloor`$.
5. **Between two equal poles there is a taller one** (`no_tie`): let $`(x,y]`$ and $`(a,b]`$ be the midpoint intervals of two boundaries with $`y\le a`$, and let no multiple of $`2^{-p}`$ lie in $`(y,a]`$. Then they do not both have power $`p`$. For otherwise the counts $`\lfloor\cdot\,2^p\rfloor`$ at $`x`$, at $`y`$ and $`a`$, and at $`b`$ would be three different numbers with the same half, by 4. But only two numbers have the same half.

### In a power heap, every slab stays in its box (`Tree.lean`)

A merge tree is a **power heap** (`Heap`) if every node is labeled with the power of the boundary that it closes, and the labels strictly increase from parent to child. In other words, it is the Cartesian tree of the powers.

Let $`P`$ be the power of a node of a power heap. A child that is a merge has a larger power. A child that is a run $`R_i`$ is next to the boundary of this node, so $`P\le\lfloor\lg(n/L_i)\rfloor+2`$ by 3. (`HeapAt.parts_under`)

So on the way from the root down to $`R_i`$, the powers strictly increase, and the last one is at most $`\lfloor\lg(n/L_i)\rfloor+2`$ (`HeapAt.column`). They are at least 1, so there are at most $`\lfloor\lg(n/L_i)\rfloor+2`$ of them (`one_per_level`). That is $`d_i\le\lfloor\lg(n/L_i)\rfloor+2`$, and summing up over all runs gives **Guarantee 1**,

```math
M=\sum_i L_i d_i\le\sum_i L_i\bigl(\lfloor\lg(n/L_i)\rfloor+2\bigr)\le n(\mathcal H+2).
```

### Powersort builds a power heap (`Invariant.lean`)

The state of the algorithm is a stack of waiting runs, each with its power, and the run in hand. The invariant is one sentence: **if Powersort stopped reading now and finished all waiting merges, the result would be a power heap.** `finish` is this last loop of the algorithm.

- A merge in the loop (`collapse`) changes nothing: it only does one of these last merges early (`finish_collapse`).
- A new run turns the part in hand, $`c`$, into $`\mathrm{node}(P,c,R)`$ (`Heap.replace`). For this the power on top of the stack must be less than $`P`$, while the loop only makes it at most $`P`$. Equality is impossible by 5: the level where the run in hand has to wait is free (`level_free`).

The invariant also says that the powers on the stack strictly increase from the oldest entry to the newest (`Heap.levels`). They are between 1 and $`\lfloor\lg n\rfloor+1`$ by 2, so there are at most $`\lfloor\lg n\rfloor+1`$ of them, by `one_per_level` again. This is **Guarantee 2** (`stack_height`). For $`k=2`$ it is one better than Proposition 3.5 of [1] if $`n`$ is not a power of two.

### It sorts, and CPython's loop (`Sort.lean`, `Powerloop.lean`)

- Merging sorted runs along *any* tree gives the stable sort of the whole list, because `merge (mergeSort l₁) (mergeSort l₂) = mergeSort (l₁ ++ l₂)` for every split. Lean's library has this for balanced splits. The general case follows because the sorted order is unique once ties are broken by position.
- CPython's `powerloop` computes both midpoints divided by $`n`$, bit by bit, and stops at the first bit where they differ. The invariant of the loop is $`a\,2^{j}=q\cdot 2n+r_a`$, and the same for $`b`$ with the same quotient $`q`$.

## Why it is done this way

- **The policy sees only run lengths.** `powersortTree : List Nat → MergeTree` has no element type, no comparison function and no memory. Everything about the elements comes later, in `Sort.lean`, and only needs that the leaves of the tree are the runs.
- **Merge trees carry the powers**, so that being a power heap is a local property. All bounds are proved for power heaps; about the algorithm there is only one thing to show, that it builds one.
- **The proof of the cost is the picture.** `columns` lists the slabs above every run. That the merge cost is the sum of run length times number of slabs is counting the same area twice (`mergeCost_eq`).
- **`power` is a search**, so it can be computed. The proofs only use its specification (`pole_at_power`, `no_pole_above_power`).
- **No Mathlib**, except for the version with the entropy, which needs real logarithms.

## Do the definitions say what they should?

Lean cannot answer this. So the definitions were compared with an independent program:

1. `test/powersort_reference.py` contains Algorithm 2 of [2], transliterated line by line with exact fractions, the functions as they are written in Lean, and CPython's functions. Its self-test compares them on all 65,535 lists of run lengths with sum up to 16 and on 20,000 random ones: the three ways to compute powers agree, the trees agree, and the bounds hold.
2. `lake build CrossCheck` lets Lean evaluate its definitions on 405 lists of run lengths, 901 powers and 200 lists of numbers, and compares the results with that program.

CPython differs from the algorithm in one place. At the end of the input, it merges the runs that are left with the older rule from Timsort (`merge_force_collapse`). This can lead to another tree, but never to a more expensive one. It is not modeled here.

## What is open

- The lower bound: every merge order costs at least $`n\mathcal H`$ (Kraft's inequality). The page says so, but it is not proved here.
- Uniqueness: Powersort's tree is *the* power heap over the given runs.
- The number of comparisons, which is the rest of Theorem 3.3.
- Descending runs in `runs`, and Multiway Powersort for all $`k`$.
- A shorter proof: with the insertion into a Cartesian tree instead of an explicit stack, most of `Invariant.lean` should disappear. But then the definition no longer looks like the algorithm.

## References

1. W. Cawley Gelling, M. E. Nebel, B. Smith, S. Wild: *[Multiway Powersort](https://www.wild-inter.net/publications/cawley-gelling-nebel-smith-wild-2023)*. ALENEX 2023. [arXiv:2209.06909](https://arxiv.org/abs/2209.06909)
2. J. I. Munro, S. Wild: *[Nearly-Optimal Mergesorts: Fast, Practical Sorting Methods That Optimally Adapt to Existing Runs](https://www.wild-inter.net/publications/munro-wild-2018)*. ESA 2018. [arXiv:1805.04154](https://arxiv.org/abs/1805.04154)
