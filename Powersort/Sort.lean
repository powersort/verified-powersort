import Powersort.Main
/-
# From the merge policy to a sorting function

`powersort le xs` splits `xs` into its maximal weakly increasing runs, asks the merge policy
for a merge tree (the policy sees only the run lengths), and carries out the merges.

For the correctness we need only one fact about the policy: the leaves of its tree are the runs
in their original order.  Merging sorted runs along *any* such tree gives the stable sort of
the input.  We state this as equality with Lean's own verified stable `List.mergeSort`.
-/

namespace Powersort
open List

variable {α : Type} (le : α → α → Bool)

/-- Maximal weakly increasing runs, from left to right. -/
def runs : List α → List (List α)
  | [] => []
  | x :: xs =>
    match runs xs with
    | (y :: r) :: rs => if le x y then (x :: y :: r) :: rs else [x] :: (y :: r) :: rs
    | rs => [x] :: rs

/-- Carry out the merges of the tree `t` on the list `xs`, whose runs have the lengths
`t.leaves`. -/
def MergeTree.mergeAlong : MergeTree → List α → List α
  | .leaf _, xs => xs
  | .node _ l r, xs =>
      merge (l.mergeAlong (xs.take l.size)) (r.mergeAlong (xs.drop l.size)) le

/-- **Powersort** on lists (natural runs, no descending runs, no minimal run length). -/
def powersort (xs : List α) : List α :=
  (powersortTree ((runs le xs).map List.length)).mergeAlong le xs

/-! ## Runs -/

/-- The runs, put back together, are the input. -/
theorem flatten_runs (xs : List α) : (runs le xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => grind [runs]

/-- Runs are not empty. -/
theorem ne_nil_of_mem_runs (xs : List α) : ∀ r ∈ runs le xs, r ≠ [] := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih => grind [runs]

attribute [local instance] boolRelToRel

variable {le}

/-- Every run is sorted. -/
theorem pairwise_of_mem_runs (trans : ∀ a b c, le a b → le b c → le a c) (xs : List α) :
    ∀ r ∈ runs le xs, r.Pairwise le := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih => grind [runs, List.pairwise_cons]

/-! ## Merging along a tree -/

/-- Lean's stability lemma `List.mergeSort_zipIdx`, with positions counted from `i`. -/
theorem mergeSort_zipIdx_from (i : Nat) (l : List α) :
    (mergeSort (l.zipIdx i) (zipIdxLE le)).map (·.1) = mergeSort l le := by
  rw [zipIdx_eq_map_add, ← map_mergeSort (r := zipIdxLE le), List.map_map]
  · exact mergeSort_zipIdx
  · rintro ⟨a, j⟩ _ ⟨b, k⟩ _; simp [zipIdxLE]

/-- **Merging two sorted parts sorts the whole, stably**, wherever the input was split.  (Lean's
library has this only for splits in the middle.  The idea: if ties are broken by position, there
is only one sorted order.) -/
theorem merge_mergeSort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (l₁ l₂ : List α) :
    merge (mergeSort l₁ le) (mergeSort l₂ le) le = mergeSort (l₁ ++ l₂) le := by
  have e1 : mergeSort l₁ le = (mergeSort l₁.zipIdx (zipIdxLE le)).map (·.1) :=
    mergeSort_zipIdx.symm
  have e2 : mergeSort l₂ le = (mergeSort (l₂.zipIdx l₁.length) (zipIdxLE le)).map (·.1) :=
    (mergeSort_zipIdx_from l₁.length l₂).symm
  have e3 : mergeSort (l₁ ++ l₂) le
      = (mergeSort (l₁ ++ l₂).zipIdx (zipIdxLE le)).map (·.1) := mergeSort_zipIdx.symm
  have tr := zipIdxLE_trans trans
  have to := zipIdxLE_total total
  rw [e1, e2, e3, ← merge_stable]
  · congr 1
    apply Perm.eq_of_pairwise (le := zipIdxLE le)
    · rintro ⟨a, i⟩ ⟨b, j⟩ ha hb
      have ha' : (a, i) ∈ (l₁ ++ l₂).zipIdx := by
        rw [mem_merge, mem_mergeSort, mem_mergeSort] at ha
        rw [zipIdx_append, mem_append]; simpa using ha
      have hb' : (b, j) ∈ (l₁ ++ l₂).zipIdx := by simpa using hb
      have ha'' := mem_zipIdx' ha'
      have hb'' := mem_zipIdx' hb'
      simp only [zipIdxLE]
      intro h1 h2
      have hij : i = j := by
        cases hab : le a b <;> cases hba : le b a <;> simp [hab, hba] at h1 h2
        omega
      subst hij
      rw [ha''.2, hb''.2]
    · exact pairwise_merge tr to _ _ (pairwise_mergeSort tr to _) (pairwise_mergeSort tr to _)
    · exact pairwise_mergeSort tr to _
    · refine (merge_perm_append _).trans ?_
      refine ((mergeSort_perm _ _).append (mergeSort_perm _ _)).trans ?_
      rw [zipIdx_append]
      simpa using (mergeSort_perm _ _).symm
  · rintro ⟨x, i⟩ ⟨y, j⟩ hx hy
    rw [mem_mergeSort] at hx hy
    have := mem_zipIdx hx
    have := mem_zipIdx hy
    show i ≤ j
    omega

/-- **Any merge tree sorts.**  If the leaves of `t` are the lengths of the sorted runs `rs`,
merging along `t` gives the stable sort of the whole list. -/
theorem mergeAlong_eq_mergeSort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (t : MergeTree) (rs : List (List α)) (hlen : t.leaves = rs.map List.length)
    (sorted : ∀ r ∈ rs, r.Pairwise le) :
    t.mergeAlong le rs.flatten = rs.flatten.mergeSort le := by
  induction t generalizing rs with
  | leaf L =>
    match rs, hlen, sorted with
    | [r], _, sorted =>
      simp only [MergeTree.mergeAlong, flatten_cons, flatten_nil, append_nil]
      exact (mergeSort_of_pairwise (sorted r mem_cons_self)).symm
    | [], h, _ => simp [MergeTree.leaves] at h
    | _ :: _ :: _, h, _ => simp [MergeTree.leaves] at h
  | node q l r ihl ihr =>
    obtain ⟨rs₁, rs₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hlen.symm
    have split : rs₁.flatten.length = l.size := by
      rw [length_flatten, h₁, MergeTree.sum_leaves]
    simp only [MergeTree.mergeAlong, flatten_append]
    rw [take_left' split, drop_left' split,
      ihl rs₁ h₁.symm (fun r hr => sorted r (mem_append_left _ hr)),
      ihr rs₂ h₂.symm (fun r hr => sorted r (mem_append_right _ hr)),
      merge_mergeSort trans total]

/-! ## Correctness of `powersort` -/

/-- **Powersort is a stable sort**: it returns exactly what Lean's verified stable merge
sort returns. -/
theorem powersort_eq_mergeSort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : powersort le xs = xs.mergeSort le := by
  cases xs with
  | nil => simp [powersort, runs, powersortTree, MergeTree.mergeAlong]
  | cons x xs =>
    have whole := flatten_runs le (x :: xs)
    have hne : (runs le (x :: xs)).map List.length ≠ [] := by
      intro h; simp [List.map_eq_nil_iff.1 h] at whole
    have hpos : ∀ L ∈ (runs le (x :: xs)).map List.length, 0 < L := by
      simpa [List.length_pos_iff] using ne_nil_of_mem_runs le (x :: xs)
    have := mergeAlong_eq_mergeSort trans total _ (runs le (x :: xs))
      (powersortTree_leaves hne hpos) (pairwise_of_mem_runs trans _)
    rwa [whole] at this

/-- The output is sorted. -/
theorem pairwise_powersort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : (powersort le xs).Pairwise le := by
  rw [powersort_eq_mergeSort trans total]; exact pairwise_mergeSort trans total xs

/-- The output is a permutation of the input. -/
theorem powersort_perm
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : powersort le xs ~ xs := by
  rw [powersort_eq_mergeSort trans total]; exact mergeSort_perm xs le

/-- Stability: every sorted sublist of the input is still a sublist of the output. -/
theorem sublist_powersort
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    {xs ys : List α} (hys : ys.Pairwise le) (h : ys <+ xs) : ys <+ powersort le xs := by
  rw [powersort_eq_mergeSort trans total]; exact sublist_mergeSort trans total hys h

end Powersort
