import Powersort.Power
/-
# Merge trees and power heaps

A merge tree has the runs as leaves; an inner node is one merge and carries the power of the
run boundary that it closes.  A *power heap* is a merge tree in which every node carries the
power of its boundary and powers strictly increase on the way down.  (This is the Cartesian
tree of the powers.)  All bounds are proved for power heaps.

In pictures: every merge is a *slab*, as wide as the runs that it joins, drawn on the level of
its power.  The slabs above a run are its *column*.
-/

namespace Powersort

/-- A **merge tree**.  Its leaves are the runs, from left to right.  Every inner node is one
merge, drawn as one slab; `P` is its level: the power of the boundary between its two parts. -/
inductive MergeTree where
  /-- a run of length `L` -/
  | leaf (L : Nat)
  /-- the merge of two neighboring parts `l` and `r`, on level `P` -/
  | node (P : Nat) (l r : MergeTree)
  deriving Repr, DecidableEq

namespace MergeTree

/-- Number of elements in this part of the input, that is, the width of the slab. -/
def size : MergeTree → Nat
  | leaf L => L
  | node _ l r => l.size + r.size

/-- The run lengths, from left to right. -/
def leaves : MergeTree → List Nat
  | leaf L => [L]
  | node _ l r => l.leaves ++ r.leaves

/-- **Merge cost**: every merge costs one step per element of its result. -/
def mergeCost : MergeTree → Nat
  | leaf _ => 0
  | node _ l r => (l.size + r.size) + l.mergeCost + r.mergeCost

/-- Middle (doubled) of the first run of the tree, if the tree starts at index `s`. -/
def firstMid : MergeTree → Nat → Nat
  | leaf L, s => mid s L
  | node _ l _, s => l.firstMid s

/-- Middle (doubled) of the last run of the tree, if the tree starts at index `s`. -/
def lastMid : MergeTree → Nat → Nat
  | leaf L, s => mid s L
  | node _ l r, s => r.lastMid (s + l.size)

/-- `t.Below p`: the last merge of `t` lies below level `p`, that is, on a level with a larger
number.  (A single run has no merges, so nothing is required of it.) -/
def Below : MergeTree → Nat → Prop
  | leaf _, _ => True
  | node P _ _, p => p < P

/-- Below level `p` means also below every level above `p`. -/
theorem Below.mono {t : MergeTree} {p q : Nat} (h : t.Below p) (hle : q ≤ p) : t.Below q := by
  cases t <;> grind [Below]

/-- The run lengths add up to the size. -/
theorem sum_leaves (t : MergeTree) : t.leaves.sum = t.size := by
  induction t with
  | leaf L => simp [leaves, size]
  | node P l r ihl ihr => simp [leaves, size, ihl, ihr]

/-! ## The columns of the picture -/

/-- One **column** of the picture: a run and the slabs above it. -/
structure Column where
  /-- length of the run -/
  len : Nat
  /-- the levels of its slabs, from the top down: one slab for every merge of the run -/
  levels : List Nat
  deriving Repr, DecidableEq

/-- **The columns of the picture**, one per run, from left to right.  Every merge puts one more
slab on top of the columns of its two parts. -/
def columns : MergeTree → List Column
  | leaf L => [⟨L, []⟩]
  | node P l r => (l.columns ++ r.columns).map fun c => ⟨c.len, P :: c.levels⟩

/-- There is one column for every run. -/
theorem columns_len (t : MergeTree) : t.columns.map (·.len) = t.leaves := by
  induction t with
  | leaf L => rfl
  | node P l r ihl ihr => simp [columns, leaves, ← ihl, ← ihr, Function.comp_def]

/-- One more slab above every run of `t` costs `t.size` more. -/
theorem area_eq (t : MergeTree) (k : Nat) :
    (t.columns.map fun c => c.len * (c.levels.length + k)).sum = t.mergeCost + k * t.size := by
  induction t generalizing k with
  | leaf L => simp [columns, mergeCost, size, Nat.mul_comm]
  | node P l r ihl ihr =>
    have (m : Nat) : m + 1 + k = m + (k + 1) := by omega
    simp only [columns, List.map_map, Function.comp_def, List.length_cons, this, List.map_append,
      List.sum_append, ihl, ihr, mergeCost, size]
    grind

/-- **The merge cost is the colored area**, counted run by run instead of merge by merge: every
run pays its length once for every slab above it. -/
theorem mergeCost_eq (t : MergeTree) :
    t.mergeCost = (t.columns.map fun c => c.len * c.levels.length).sum := by
  simpa using (t.area_eq 0).symm

end MergeTree

open MergeTree

/-! ## Power heaps -/

/-- **Power heap**, or: *small levels are merged last*.  `HeapAt n t s` says about the tree `t`,
placed at index `s` of an input of `n` elements: no run is empty, every merge is on the level
of its power, and the merges inside it are on lower levels. -/
def HeapAt (n : Nat) : MergeTree → Nat → Prop
  | .leaf L, _ => 0 < L
  | .node P l r, s =>
      HeapAt n l s ∧ HeapAt n r (s + l.size) ∧
      P = power n (l.lastMid s) (r.firstMid (s + l.size)) ∧ l.Below P ∧ r.Below P

variable {n : Nat}

/-- The first middle lies to the right of the start of the tree. -/
theorem HeapAt.lt_firstMid {t : MergeTree} {s : Nat} (h : HeapAt n t s) :
    2 * s + 1 ≤ t.firstMid s := by
  induction t generalizing s with
  | leaf L => have : 0 < L := h; simp only [firstMid, mid]; omega
  | node P l r ihl _ => exact ihl h.1

/-- The last middle lies to the left of the end of the tree. -/
theorem HeapAt.lastMid_lt {t : MergeTree} {s : Nat} (h : HeapAt n t s) :
    t.lastMid s + 1 ≤ 2 * (s + t.size) := by
  induction t generalizing s with
  | leaf L => have : 0 < L := h; simp only [lastMid, mid, size]; omega
  | node P l r _ ihr => have := ihr h.2.1; simp only [lastMid, size]; omega

/-- The middles next to a boundary are at least one element apart. -/
theorem HeapAt.gap {l r : MergeTree} {s : Nat} (hl : HeapAt n l s) (hr : HeapAt n r (s + l.size)) :
    l.lastMid s + 2 ≤ r.firstMid (s + l.size) := by
  have := hl.lastMid_lt; have := hr.lt_firstMid; omega

/-- **No tall pole inside a merged run.**  If all merges of `t` lie below level `p`, then no pole
between its first and its last middle reaches level `p`: some rod would have landed on it. -/
theorem HeapAt.no_pole (hn : 0 < n) {t : MergeTree} {s p : Nat} (h : HeapAt n t s)
    (hp : t.Below p) : poles n p (t.firstMid s) = poles n p (t.lastMid s) := by
  induction t generalizing s with
  | leaf L => rfl
  | node P l r ihl ihr =>
    obtain ⟨hl, hr, hP, bl, br⟩ := h
    have hlt : p < P := hp
    calc poles n p (l.firstMid s)
        = poles n p (l.lastMid s) := ihl hl (bl.mono (by omega))
      _ = poles n p (r.firstMid (s + l.size)) := no_pole_above_power hn (hl.gap hr) (hP ▸ hlt)
      _ = poles n p (r.lastMid (s + l.size)) := ihr hr (br.mono (by omega))

/-! ## Every slab stays in its box (proof of Theorem 3.3 for `k = 2`) -/

/-- `Under n q t`: the tree `t` can hang directly under a merge on level `q`.  If `t` is a merge,
it must lie below level `q`.  If `t` is a run, level `q` must be inside the box of the run. -/
def Under (n q : Nat) : MergeTree → Prop
  | .leaf L => q ≤ box n L
  | .node P _ _ => q < P

/-- **Why the slabs stay in the boxes.**  Look at one merge and its two parts.  A part that is a
merge lies on a lower level.  A part that is a run is half covered by the rod of this merge,
so the rod has landed inside the box of the run (`power_le_of_long`). -/
theorem HeapAt.parts_under (hn : 0 < n) {P s : Nat} {l r : MergeTree}
    (h : HeapAt n (.node P l r) s) : Under n P l ∧ Under n P r := by
  obtain ⟨hl, hr, hP, bl, br⟩ := h
  have gap := hl.gap hr
  have h1 := hl.lastMid_lt
  have h2 := hr.lt_firstMid
  constructor
  · cases l with
    | leaf L =>
      exact hP ▸ power_le_of_long hn hl gap (by simp only [lastMid, mid, size] at h2 ⊢; omega)
    | node => exact bl
  · cases r with
    | leaf L =>
      exact hP ▸ power_le_of_long hn hr gap (by simp only [firstMid, mid] at h1 ⊢; omega)
    | node => exact br

/-- **Every column of a power heap**: from the top down, the levels of its slabs increase, and all
of them are inside the box of the run.  (If the tree hangs under a merge on level `q`, this
includes level `q`.) -/
theorem HeapAt.column (hn : 0 < n) {t : MergeTree} {s q : Nat} (h : HeapAt n t s)
    (hq : Under n q t) : ∀ c ∈ t.columns, q ≤ box n c.len ∧
      c.levels.Pairwise (· < ·) ∧ ∀ p ∈ c.levels, q < p ∧ p ≤ box n c.len := by
  induction t generalizing s q with
  | leaf L => simpa [columns] using (show q ≤ box n L from hq)
  | node P l r ihl ihr =>
    have hq : q < P := hq
    have left := ihl h.1 (h.parts_under hn).1
    have right := ihr h.2.1 (h.parts_under hn).2
    grind [columns, List.pairwise_cons]

end Powersort
