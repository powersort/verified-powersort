import Powersort.Invariant
/-
# The two guarantees

For a list `Ls` of positive run lengths with sum `n`:

* `powersortTree_leaves`   : Powersort merges exactly the given runs, in their order;
* `powersortTree_columns`  : above a run of length `L` there is at most one slab per level, and
                             all slabs are inside its box of `⌊lg(n/L)⌋ + 2` levels;
* `powersortTree_mergeCost`: merge cost `M ≤ Σ L·(⌊lg(n/L)⌋ + 2)`, hence `M ≤ n·(H + 2)`;
* `stack_levels`           : at any time, at most one run waits per level, on `⌊lg n⌋ + 1` levels;
* `stack_height`           : the stack never holds more than `⌊lg n⌋ + 1` runs.
-/

namespace Powersort
open MergeTree

/-- Powersort's merge tree is a power heap, and its leaves are the given runs. -/
theorem powersortTree_spec {Ls : List Nat} (hne : Ls ≠ []) (hpos : ∀ L ∈ Ls, 0 < L) :
    Heap Ls.sum (powersortTree Ls) ∧ (powersortTree Ls).leaves = Ls := by
  cases Ls with
  | nil => exact absurd rfl hne
  | cons L Ls =>
    have hL : 0 < L := hpos L List.mem_cons_self
    have := inv_foldl (n := L + Ls.sum) (by omega) Ls (init L) (inv_init hL (by omega))
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (by simp [init])
    exact ⟨this.1.heap, this.2⟩

/-- **Powersort merges exactly the given runs, in their original order.** -/
theorem powersortTree_leaves {Ls : List Nat} (hne : Ls ≠ []) (hpos : ∀ L ∈ Ls, 0 < L) :
    (powersortTree Ls).leaves = Ls :=
  (powersortTree_spec hne hpos).2

/-- **At most one per level.**  If the levels in a list increase, and all of them are between 1 and
`B`, the list has at most `B` entries.  Both guarantees follow from this. -/
theorem one_per_level {ps : List Nat} {B : Nat} (inc : ps.Pairwise (· < ·))
    (range : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ B) : ps.length ≤ B := by
  -- the same count for the levels below any level `q`
  have below : ∀ q, (∀ p ∈ ps, q < p ∧ p ≤ B) → ps.length ≤ B - q := by
    clear range
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro q range
      obtain ⟨above, inc⟩ := List.pairwise_cons.1 inc
      have here := range p List.mem_cons_self
      have rest := ih inc p (by grind)
      grind
  exact below 0 range

/-! ## Guarantee 1: merge cost -/

/-- **The picture, as a theorem.**  Above every run there is at most one slab per level: from the
top down, the levels increase.  And no slab sticks out of the box: a run of length `L` has all
its slabs within the first `⌊lg(n/L)⌋ + 2` levels. -/
theorem powersortTree_columns {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    ∀ c ∈ (powersortTree Ls).columns,
      c.levels.Pairwise (· < ·) ∧ ∀ p ∈ c.levels, 1 ≤ p ∧ p ≤ box Ls.sum c.len := by
  cases Ls with
  | nil => simp [powersortTree, columns]
  | cons L Ls =>
    have hn : 0 < (L :: Ls).sum := by
      have := hpos L List.mem_cons_self; simp only [List.sum_cons]; omega
    obtain ⟨⟨heap, top⟩, -⟩ := powersortTree_spec (List.cons_ne_nil L Ls) hpos
    have hq : Under (L :: Ls).sum 0 (powersortTree (L :: Ls)) := by
      revert top; cases powersortTree (L :: Ls) <;> simp [Under, Below]
    exact fun c hc => (heap.column hn hq c hc).2

/-- **Long runs are merged rarely.**  A run of length `L` takes part in at most `⌊lg(n/L)⌋ + 2`
merges. -/
theorem powersortTree_merges {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    ∀ c ∈ (powersortTree Ls).columns, c.levels.length ≤ box Ls.sum c.len := by
  intro c hc
  obtain ⟨inc, range⟩ := powersortTree_columns hpos c hc
  exact one_per_level inc range

/-- Sums can be compared term by term. -/
theorem sum_map_le {α : Type} {f g : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => grind

/-- **Guarantee 1, merge cost** (Theorem 3.3 for `k = 2`): the merge cost is at most the total area
of the boxes, `M ≤ Σ L·(⌊lg(n/L)⌋ + 2)`.  This is at most `n·(H + 2)` for the entropy
`H = Σ (L/n)·lg(n/L)` of the run lengths. -/
theorem powersortTree_mergeCost {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) :
    (powersortTree Ls).mergeCost ≤ (Ls.map fun L => L * box Ls.sum L).sum := by
  by_cases hne : Ls = []
  · subst hne; simp [powersortTree, mergeCost]
  calc (powersortTree Ls).mergeCost
      = ((powersortTree Ls).columns.map fun c => c.len * c.levels.length).sum := mergeCost_eq _
    _ ≤ ((powersortTree Ls).columns.map fun c => c.len * box Ls.sum c.len).sum :=
        sum_map_le fun c hc => Nat.mul_le_mul_left _ (powersortTree_merges hpos c hc)
    _ = (((powersortTree Ls).columns.map (·.len)).map fun L => L * box Ls.sum L).sum := by
        rw [List.map_map]; rfl
    _ = (Ls.map fun L => L * box Ls.sum L).sum := by
        rw [columns_len, powersortTree_leaves hne hpos]

/-! ## Guarantee 2: stack height -/

/-- **The invariant holds at every moment.** -/
theorem inv_stateAfter {L : Nat} {Ls : List Nat} (hpos : ∀ x ∈ L :: Ls, 0 < x) (k : Nat) :
    Inv (L + Ls.sum) (stateAfter (L :: Ls) k) := by
  have hL : 0 < L := hpos L List.mem_cons_self
  have split := congrArg List.sum (List.take_append_drop k Ls)
  rw [List.sum_append] at split
  exact (inv_foldl (by omega) (Ls.take k) (init L) (inv_init hL (by omega))
    (fun x hx => hpos x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
    (by simp only [init]; omega)).1

/-- **At most one run waits on each level.**  From the newest waiting run to the oldest, the level
numbers strictly decrease, and all of them are between 1 and `⌊lg n⌋ + 1`. -/
theorem stack_levels {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) (k : Nat) :
    ((stateAfter Ls k).stack.map (·.2)).Pairwise (· > ·) ∧
    ∀ p ∈ (stateAfter Ls k).stack.map (·.2), 1 ≤ p ∧ p ≤ Nat.log2 Ls.sum + 1 := by
  cases Ls with
  | nil => simp [stateAfter, init]
  | cons L Ls =>
    have hn : 0 < L + Ls.sum := by have := hpos L List.mem_cons_self; omega
    obtain ⟨dec, range⟩ := Heap.levels hn _ _ (inv_stateAfter hpos k).heap
    exact ⟨dec, fun p hp => ⟨(range p hp).1, (range p hp).2.2⟩⟩

/-- **Guarantee 2, stack height** (Proposition 3.5 for `k = 2`): the stack never holds more than
`⌊lg n⌋ + 1` runs (not counting the run in hand). -/
theorem stack_height {Ls : List Nat} (hpos : ∀ L ∈ Ls, 0 < L) (k : Nat) :
    (stateAfter Ls k).stack.length ≤ Nat.log2 Ls.sum + 1 := by
  obtain ⟨dec, range⟩ := stack_levels hpos k
  simpa using one_per_level (List.pairwise_reverse.2 dec) (by simpa using range)

end Powersort
