import Powersort.Policy
/-
# The loop invariant

One sentence: *finishing now would give a power heap.*

`collapse` does not change the tree that we get by finishing (it only does some of the last
merges early), so only the attachment of the new run needs an argument.
-/

namespace Powersort
open MergeTree

/-- A power heap for the whole input: it starts at index 0, and level 1 is the top. -/
def Heap (n : Nat) (t : MergeTree) : Prop := HeapAt n t 0 ∧ t.Below 0

/-- Number of elements in the waiting runs, which is also the start index of the run in hand. -/
def stackSize : Stack → Nat
  | [] => 0
  | (t, _) :: st => stackSize st + t.size

/-- The level on which the top run waits (0 if no run is waiting). -/
def topLevel : Stack → Nat
  | [] => 0
  | (_, P) :: _ => P

variable {n : Nat}

/-! ## `collapse` and `finish` -/

/-- **Merging early changes nothing.**  Finishing after `collapse` gives the same tree as
finishing before it. -/
theorem finish_collapse (p : Nat) (st : Stack) (cur : MergeTree) :
    finish (collapse p st cur).1 (collapse p st cur).2 = finish st cur := by
  induction st generalizing cur with
  | nil => rfl
  | cons e st ih => grind [collapse, finish]

/-- After `collapse p`, the merges of the run in hand lie below level `p`, and no run waits below
level `p`. -/
theorem collapse_levels (p : Nat) (st : Stack) (cur : MergeTree) (h : cur.Below p) :
    (collapse p st cur).2.Below p ∧ topLevel (collapse p st cur).1 ≤ p := by
  induction st generalizing cur with
  | nil => exact ⟨h, Nat.zero_le _⟩
  | cons e st ih => grind [collapse, topLevel, Below]

/-- Finishing merges everything: the waiting runs and the run in hand. -/
theorem size_finish (st : Stack) (c : MergeTree) :
    (finish st c).size = stackSize st + c.size := by
  induction st generalizing c with
  | nil => simp [finish, stackSize]
  | cons e st ih => grind [finish, stackSize, size]

/-- The last run stays the last run. -/
theorem lastMid_finish (st : Stack) (c : MergeTree) :
    (finish st c).lastMid 0 = c.lastMid (stackSize st) := by
  induction st generalizing c with
  | nil => rfl
  | cons e st ih => grind [finish, stackSize, lastMid]

/-- Runs that are appended to the run in hand are appended to the finished tree. -/
theorem leaves_finish (st : Stack) (c c' : MergeTree) (new : List Nat)
    (h : c'.leaves = c.leaves ++ new) :
    (finish st c').leaves = (finish st c).leaves ++ new := by
  induction st generalizing c c' with
  | nil => exact h
  | cons e st ih => grind [finish, leaves]

/-! ## The stack, seen through the finished tree -/

/-- **What the finished tree says about the run in hand.**  If finishing gives a power heap, the
run in hand `c` is a power heap, too, and it lies below the level of the top run. -/
theorem Heap.in_hand (st : Stack) (c : MergeTree) (h : Heap n (finish st c)) :
    HeapAt n c (stackSize st) ∧ c.Below (topLevel st) := by
  induction st generalizing c with
  | nil => exact h
  | cons e st ih => grind [finish, stackSize, topLevel, HeapAt]

/-- **Exchanging the run in hand.**  Replace the run in hand `c` by a power heap `c'` with the
same first run that also lies below the level of the top run.  Then finishing still gives a
power heap. -/
theorem Heap.replace (st : Stack) (c c' : MergeTree) (h : Heap n (finish st c))
    (heap : HeapAt n c' (stackSize st)) (below : c'.Below (topLevel st))
    (first : c'.firstMid (stackSize st) = c.firstMid (stackSize st)) :
    Heap n (finish st c') := by
  induction st generalizing c c' with
  | nil => exact ⟨heap, below⟩
  | cons e st ih =>
    have := Heap.in_hand st (.node e.2 e.1 c) h
    grind [finish, stackSize, topLevel, HeapAt, firstMid, Below]

/-- **The levels on the stack.**  From the newest waiting run to the oldest, the level numbers
strictly decrease: every waiting run waits on a level of its own.  They are between 1 and
`⌊lg n⌋ + 1`, because no rod drops deeper. -/
theorem Heap.levels (hn : 0 < n) (st : Stack) (c : MergeTree) (h : Heap n (finish st c)) :
    (st.map (·.2)).Pairwise (· > ·) ∧
    ∀ p ∈ st.map (·.2), 1 ≤ p ∧ p ≤ topLevel st ∧ p ≤ Nat.log2 n + 1 := by
  induction st generalizing c with
  | nil => simp
  | cons e st ih =>
    obtain ⟨⟨left, right, hP, -, -⟩, lower⟩ := Heap.in_hand st (.node e.2 e.1 c) h
    have lower : topLevel st < e.2 := lower
    have range : e.2 ≤ Nat.log2 n + 1 := hP ▸ power_le_log hn (left.gap right)
    have := ih (.node e.2 e.1 c) h
    simp only [List.map_cons, topLevel]
    grind [List.pairwise_cons]

/-! ## The loop invariant -/

/-- **The invariant** of the main loop, in one sentence: *finishing now would give a power
heap.* -/
structure Inv (n : Nat) (σ : State) : Prop where
  /-- finishing now gives a power heap -/
  heap : Heap n σ.tree
  /-- the run in hand starts where the waiting runs end -/
  start : stackSize σ.stack = σ.s
  /-- the runs read so far fit into the input -/
  le_n : σ.s + σ.len ≤ n

/-- The invariant holds at the start: a single run is a power heap. -/
theorem inv_init {L : Nat} (hL : 0 < L) (hn : L ≤ n) : Inv n (init L) :=
  ⟨⟨hL, trivial⟩, rfl, by simpa [init] using hn⟩

/-- **Level `P` is free.**  A new run arrives, and the rod in front of it lands on level `P`.  When
the merges below level `P` are done, no run waits on level `P` itself: its rod and the new
rod would lie on two poles of the same height, with no taller pole between them (`no_tie`). -/
theorem level_free (hn : 0 < n) {st : Stack} {cur : MergeTree} {L P : Nat}
    (h : Heap n (finish st cur)) (hL : 0 < L) (hle : stackSize st + cur.size + L ≤ n)
    (hP : power n (cur.lastMid (stackSize st)) (mid (stackSize st + cur.size) L) = P)
    (below : cur.Below P) (top : topLevel st ≤ P) : topLevel st < P := by
  obtain ⟨heap, -⟩ := Heap.in_hand st cur h
  have := heap.lastMid_lt
  have gap : cur.lastMid (stackSize st) + 2 ≤ mid (stackSize st + cur.size) L := by
    unfold mid; omega
  have inside : mid (stackSize st + cur.size) L < 2 * n := by unfold mid; omega
  cases st with
  | nil => exact hP ▸ power_pos hn gap inside
  | cons e st =>
    obtain ⟨⟨left, right, hQ, -, -⟩, -⟩ := Heap.in_hand st (.node e.2 e.1 cur) h
    apply Nat.lt_of_le_of_ne top
    intro tie
    exact no_tie hn (left.gap right) gap inside (hQ.symm.trans tie) hP fun k hk =>
      heap.no_pole hn (below.mono hk)

/-- **The invariant survives a new run.**  Finishing the merges below level `P` does not change the
finished tree (`finish_collapse`).  Level `P` is free (`level_free`), so the run in hand can
wait there for the new run, and the finished tree is a power heap again. -/
theorem inv_step {σ : State} {L : Nat} (hn : 0 < n) (h : Inv n σ) (hL : 0 < L)
    (hle : σ.s + σ.len + L ≤ n) : Inv n (step n σ L) := by
  obtain ⟨heap, start, -⟩ := h
  simp only [step]
  generalize hP : boundaryPower n σ.s σ.len L = P
  have same := finish_collapse P σ.stack (.leaf σ.len)
  obtain ⟨below, top⟩ := collapse_levels P σ.stack (.leaf σ.len) trivial
  generalize collapse P σ.stack (.leaf σ.len) = r at same below top ⊢
  obtain ⟨st, cur⟩ := r
  -- `st` and `cur` are what `collapse` leaves; finishing them gives the same tree as before
  replace heap : Heap n (finish st cur) := same ▸ heap
  have size : stackSize st + cur.size = σ.s + σ.len := by
    rw [← size_finish, same, size_finish, start]; rfl
  have last : cur.lastMid (stackSize st) = mid σ.s σ.len := by
    rw [← lastMid_finish, same, lastMid_finish, start]; rfl
  replace hP : power n (cur.lastMid (stackSize st)) (mid (stackSize st + cur.size) L) = P := by
    rw [last, size]; exact hP
  have free := level_free hn heap hL (by omega) hP below top
  have joined : HeapAt n (.node P cur (.leaf L)) (stackSize st) :=
    ⟨(heap.in_hand st cur).1, hL, hP.symm, below, trivial⟩
  exact ⟨heap.replace st cur _ joined free rfl, size, hle⟩

/-- Reading a run appends it to the runs of the finished tree. -/
theorem step_leaves (σ : State) (L : Nat) : (step n σ L).tree.leaves = σ.tree.leaves ++ [L] := by
  simp only [step, State.tree, finish]
  rw [← finish_collapse (boundaryPower n σ.s σ.len L) σ.stack]
  exact leaves_finish _ _ _ _ rfl

/-- The invariant holds after reading any number of runs, and the finished tree has exactly the
runs read so far. -/
theorem inv_foldl (hn : 0 < n) (Ls : List Nat) (σ : State) (h : Inv n σ) (hpos : ∀ L ∈ Ls, 0 < L)
    (hle : σ.s + σ.len + Ls.sum ≤ n) :
    Inv n (Ls.foldl (step n) σ) ∧ (Ls.foldl (step n) σ).tree.leaves = σ.tree.leaves ++ Ls := by
  induction Ls generalizing σ with
  | nil => simp [h]
  | cons L Ls ih =>
    have next := inv_step hn h (hpos L List.mem_cons_self)
      (by simp only [List.sum_cons] at hle; omega)
    have := step_leaves (n := n) σ L
    grind [step]

end Powersort
