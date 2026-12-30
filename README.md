# Verified Powersort

[Powersort](https://powersort.github.io) decides in which order a sorting method merges the sorted runs of its input. Python's `sorted` and `list.sort` use it, among others. Two guarantees hold whatever the input looks like: its merges cost at most $`n(H+2)`$, while no order of merging gets by with less than $`nH`$, and at most $`\lg n+1`$ runs ever wait on its stack.

Here is a proof of both guarantees that a computer has checked, in less than 500 lines of [Lean 4](https://lean-lang.org).

**The same proof in pictures, with all of the Lean code next to them: <https://powersort.github.io/verified-powersort/>**

[![Every merge is a slab above its runs. Above each run hangs a box, and no slab sticks out of its box.](docs/page.png)](https://powersort.github.io/verified-powersort/)

## What is proved

For runs of lengths $`L_1,\dots,L_r`$ with sum $`n`$. The merge cost $`M`$ is the total length of all merge results, and $`H=\sum_i\frac{L_i}{n}\lg\frac{n}{L_i}`$ is the entropy of the run lengths ($`\lg`$ is the logarithm to base 2).

| statement | theorem |
|---|---|
| $`M\le n(H+2)`$ | `powersortTree_mergeCost_entropy` (needs Mathlib) |
| the same in whole numbers: $`M\le\sum_i L_i\left(\lfloor\lg(n/L_i)\rfloor+2\right)`$ | `powersortTree_mergeCost` |
| a run of length $`L`$ takes part in at most $`\lfloor\lg(n/L)\rfloor+2`$ merges | `powersortTree_merges` |
| at most $`\lfloor\lg n\rfloor+1`$ runs wait on the stack | `stack_height` |
| the result is sorted, and equal elements keep their order | `powersort_eq_mergeSort` |
| the integer loop `powerloop` in CPython computes the power | `powerloop_eq_power` |

**You need not read the proof to trust it, only what it says.** This is in one file, [Statements.lean](Statements.lean): all definitions and theorems, without the proofs. The rest is checked by Lean, and by four other proof checkers.

The proof follows Theorem 3.3 and Proposition 3.5 of *[Multiway Powersort](https://www.wild-inter.net/publications/cawley-gelling-nebel-smith-wild-2023)* (ALENEX 2023) for $`k=2`$. [docs/proof.md](docs/proof.md) has it on one page.

**What this is not:** a verified sorting library. The proof is about the merge policy, because that is what Powersort adds to a mergesort, and because it is so simple. Runs are lists here. There are no arrays, no galloping, no minimal run length and no descending runs. At the end of the input, CPython merges the runs that are left in the order of Timsort. This never costs more, but it is not part of the proof. Neither is the statement that no order of merging costs less than $`nH`$.

## Check it yourself

With [Lean](https://lean-lang.org/install/) installed:

    lake build                          # all theorems but the one with the entropy, in a few seconds
    lake env lean test/Axioms.lean      # the axioms that they rest on: Lean's three standard ones
    lake comparator --paranoid          # is Statements.lean what is proved, and do other checkers agree?

The last command is Lean's own tool for this question. It compares the statements with the proofs and has the proofs checked again, by Lean and by the four other checkers that come with it. It takes less than a minute and needs Linux with bubblewrap.

The theorem with the entropy needs Mathlib, 7 GB on disk:

    cd entropy
    lake exe cache get && lake build
    lake comparator --paranoid --inadvisably-no-sandbox      # the sandbox would hide the folder above

Do the definitions mean what the paper means? They were compared with a Python version of the algorithm in the paper:

    lake build CrossCheck                       # Lean and Python give the same results on some 1,500 inputs
    python3 test/powersort_reference.py         # and the Python version passes its own tests, 30 seconds

## Files

| | |
|---|---|
| [Statements.lean](Statements.lean) | what is proved |
| `Powersort/` | the proof. `Power.lean`: the power of a boundary. `Tree.lean`: merge trees and their cost. `Policy.lean`: Powersort. `Invariant.lean`: what stays true while it runs. `Main.lean`: the two guarantees. `Sort.lean`: it sorts. `Powerloop.lean`: the loop in CPython. |
| `entropy/` | $`M\le n(H+2)`$ with real numbers |
| [docs/proof.md](docs/proof.md) | the proof in words and formulas, and what is still open |
| `test/` | the checks above |
| [page/](page/README.md) | the sources of the page, and of an animation for lectures. The Lean code on the page is made from the files here, with Lean's own information about every name. |

Mistakes and ideas are welcome as issues, see [CONTRIBUTING.md](CONTRIBUTING.md).

## License

MIT, see [LICENSE](LICENSE), with two exceptions: the Powersort logo, and the short explanations of Lean's own functions on the page, which come from Lean and Mathlib (Apache License 2.0).

The Lean code and the page were written with Claude (Anthropic).
