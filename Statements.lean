/-
# What is proved: all definitions and theorems, without the proofs

Lean checks that the proofs in `Powersort/` are right.  It cannot check that the definitions and
statements say what they should.  So this file is what you have to read.  It needs nothing but Lean's
own library.  `lake comparator` makes sure that exactly this is proved (see `comparator.json`).

If you want to find a proof of your own, start here and replace every `sorry`.

Notation: Section 3 of *Multiway Powersort* (Cawley Gelling, Nebel, Smith, Wild; ALENEX 2023) for `k = 2`.
Positions are doubled, so that the middle of a run is a whole number.
-/

namespace Powersort

/-! ## Powers of run boundaries -/

/-- Number of poles that reach level `p`, at or to the left of the (doubled) middle `a`:
`⌊a/(2n) · 2^p⌋`.  These are the multiples of `2^-p` in `(0, a/(2n)]`. -/
def poles (n p a : Nat) : Nat := a * 2 ^ p / (2 * n)

/-- The first level, from `p` on, that is reached by a pole between `a` and `b`. -/
def powerFrom (n a b : Nat) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p => if poles n p a < poles n p b then p else powerFrom n a b fuel (p + 1)

/-- Power: the least `p` with `⌊a/(2n)·2^p⌋ < ⌊b/(2n)·2^p⌋`. -/
def power (n a b : Nat) : Nat := powerFrom n a b n 0

/-- Middle of the run that starts at index `s` and has length `L` (doubled, so that it is a whole
number). -/
def mid (s L : Nat) : Nat := 2 * s + L

/-- Power of the boundary between a run of length `L` starting at index `s` and the next run,
of length `L'`, in an input of `n` elements. -/
def boundaryPower (n s L L' : Nat) : Nat := power n (mid s L) (mid (s + L) L')

/-- Depth of the box above a run of length `L`: `⌊lg(n/L)⌋ + 2` levels. -/
def box (n L : Nat) : Nat := Nat.log2 (n / L) + 2

/-! ## Merge trees -/

/-- A run of length `L`, or the merge of two neighboring parts.  `P` is the power of the boundary between
them. -/
inductive MergeTree where
  | leaf (L : Nat)
  | node (P : Nat) (l r : MergeTree)
  deriving Repr, DecidableEq

namespace MergeTree
def size : MergeTree → Nat
  | leaf L => L
  | node _ l r => l.size + r.size
def leaves : MergeTree → List Nat
  | leaf L => [L]
  | node _ l r => l.leaves ++ r.leaves
/-- The sum of the lengths of all merge results. -/
def mergeCost : MergeTree → Nat
  | leaf _ => 0
  | node _ l r => (l.size + r.size) + l.mergeCost + r.mergeCost

/-- A run and the levels (powers) of the merges that it takes part in, from the root down. -/
structure Column where
  len : Nat
  levels : List Nat
  deriving Repr, DecidableEq

/-- One column per run, from left to right. -/
def columns : MergeTree → List Column
  | leaf L => [⟨L, []⟩]
  | node P l r => (l.columns ++ r.columns).map fun c => ⟨c.len, P :: c.levels⟩
end MergeTree

/-! ## The policy -/

/-- The runs that wait, the newest first, each with the power of the boundary to its right. -/
abbrev Stack := List (MergeTree × Nat)

/-- Merge the current run with the waiting ones as long as their power is larger than `p`. -/
def collapse (p : Nat) : Stack → MergeTree → Stack × MergeTree
  | [], cur => ([], cur)
  | (t, P) :: st, cur => if p < P then collapse p st (.node P t cur) else ((t, P) :: st, cur)

/-- At the end of the input: all merges that are left. -/
def finish : Stack → MergeTree → MergeTree
  | [], cur => cur
  | (t, P) :: st, cur => finish st (.node P t cur)

/-- The stack, and the run that was read last: where it starts, and its length. -/
structure State where
  stack : Stack
  s : Nat
  len : Nat

def init (L : Nat) : State := ⟨[], 0, L⟩

/-- One round of the loop: the next run has length `L`. -/
def step (n : Nat) (σ : State) (L : Nat) : State :=
  let P := boundaryPower n σ.s σ.len L
  let r := collapse P σ.stack (.leaf σ.len)
  { stack := (r.2, P) :: r.1, s := σ.s + σ.len, len := L }

def State.tree (σ : State) : MergeTree := finish σ.stack (.leaf σ.len)

/-- **Powersort's merge policy**, from run lengths to the merge tree. -/
def powersortTree : List Nat → MergeTree
  | [] => .leaf 0
  | L :: Ls => (Ls.foldl (step (L + Ls.sum)) (init L)).tree

/-- Powersort's state after it has read the first run and `k` more (all of them, if there are
fewer). -/
def stateAfter : List Nat → Nat → State
  | [], _ => init 0
  | L :: Ls, k => (Ls.take k).foldl (step (L + Ls.sum)) (init L)

/-! ## Sorting -/

open List

variable {α : Type} (le : α → α → Bool)

/-- The maximal sorted runs, from left to right. -/
def runs : List α → List (List α)
  | [] => []
  | x :: xs =>
    match runs xs with
    | (y :: r) :: rs => if le x y then (x :: y :: r) :: rs else [x] :: (y :: r) :: rs
    | rs => [x] :: rs

/-- Carry out the merges of a tree. -/
def MergeTree.mergeAlong : MergeTree → List α → List α
  | .leaf _, xs => xs
  | .node _ l r, xs =>
      merge (l.mergeAlong (xs.take l.size)) (r.mergeAlong (xs.drop l.size)) le

/-- **Powersort** on lists. -/
def powersort (xs : List α) : List α :=
  (powersortTree ((runs le xs).map List.length)).mergeAlong le xs

/-! ## CPython's power computation -/

/-- `a` and `b` are the middles of the two runs.  Compare their binary fractions `a/(2n)` and `b/(2n)` bit
by bit. -/
def powerloopAux (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, res => res
  | fuel + 1, a, b, res =>
    if n ≤ a then powerloopAux n fuel (2 * (a - n)) (2 * (b - n)) (res + 1)
    else if n ≤ b then res + 1
    else powerloopAux n fuel (2 * a) (2 * b) (res + 1)

/-- `powerloop` in CPython's `Objects/listobject.c`: runs of lengths `n1` and `n2`, the first one starts at
`s1`. -/
def powerloop (s1 n1 n2 n : Nat) : Nat :=
  powerloopAux n n (2 * s1 + n1) (2 * s1 + n1 + n1 + n2) 0

/-! ## What is proved about them -/

/-- **Guarantee 1.**  The merge cost is at most `Σ L·(⌊lg(n/L)⌋ + 2)`, and hence at most `n·(H + 2)`. -/
theorem powersortTree_mergeCost {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    (powersortTree Ls).mergeCost ≤ (Ls.map fun L => L * box Ls.sum L).sum := sorry

/- The same with the entropy `H` of the run lengths needs real numbers, and hence Mathlib.  It is in a
folder of its own: `entropy/EntropyStatement.lean`. -/

/-- **Guarantee 2.**  At any time, at most `⌊lg n⌋ + 1` runs wait on the stack. -/
theorem stack_height {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) (k : Nat) :
    (stateAfter Ls k).stack.length ≤ Nat.log2 Ls.sum + 1 := sorry

/-- The merge tree has exactly the given runs as leaves, in their order. -/
theorem powersortTree_leaves {Ls : List Nat} (hne : Ls ≠ []) (hpos : ∀ L ∈ Ls, 0 < L) :
    (powersortTree Ls).leaves = Ls := sorry

/-- **Powersort sorts, and is stable**: it returns the same list as the verified stable merge sort of
Lean's library. -/
theorem powersort_eq_mergeSort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : powersort le xs = xs.mergeSort le := sorry

/-- CPython's `powerloop` computes the power. -/
theorem powerloop_eq_power {s1 n1 n2 n : Nat} (h1 : 0 < n1) (h2 : 0 < n2)
    (hle : s1 + n1 + n2 ≤ n) : powerloop s1 n1 n2 n = boundaryPower n s1 n1 n2 := sorry

/-! ## The steps that the pictures show -/

/-- The powers of the merges of a run strictly increase from the root down, and are between 1 and
`⌊lg(n/L)⌋ + 2`.  (One slab per level, all of them in the box.) -/
theorem powersortTree_columns {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    ∀ c ∈ (powersortTree Ls).columns,
      c.levels.Pairwise (· < ·) ∧ ∀ p ∈ c.levels, 1 ≤ p ∧ p ≤ box Ls.sum c.len := sorry

/-- So a run of length `L` takes part in at most `⌊lg(n/L)⌋ + 2` merges. -/
theorem powersortTree_merges {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    ∀ c ∈ (powersortTree Ls).columns, c.levels.length ≤ box Ls.sum c.len := sorry

/-- The power of the boundary between two runs is at most `⌊lg(n/L)⌋ + 2` for both of their lengths `L`.
(Both rods of a run land in its box.) -/
theorem boundaryPower_le {n s L L' : Nat} (hL : 0 < L) (hL' : 0 < L') (hn : s + L + L' ≤ n) :
    boundaryPower n s L L' ≤ box n L ∧ boundaryPower n s L L' ≤ box n L' := sorry

/-- The powers on the stack are different, in order, and between 1 and `⌊lg n⌋ + 1`.  (At most one run
waits per level.) -/
theorem stack_levels {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) (k : Nat) :
    ((stateAfter Ls k).stack.map (·.2)).Pairwise (· > ·) ∧
      ∀ p ∈ (stateAfter Ls k).stack.map (·.2), 1 ≤ p ∧ p ≤ Nat.log2 Ls.sum + 1 := sorry

end Powersort
