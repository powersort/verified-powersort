import Mathlib.Analysis.SpecialFunctions.Log.Base
import Powersort
/-
# The merge cost in terms of the entropy: `M ≤ n·(H + 2)`

The only file that needs real numbers, and hence Mathlib.  Everything about the algorithm is
proved in the Mathlib-free package.  Here we only compare `⌊lg(n/L)⌋` with `lg(n/L)`.
-/

namespace Powersort

/-- **Entropy** of the run lengths, `H = Σ (L/n)·lg(n/L)`: the average of `lg(n/L)` over all `n`
elements, where `L` is the length of the run that the element belongs to. -/
noncomputable def entropy (Ls : List ℕ) : ℝ :=
  (Ls.map fun L : ℕ => (L : ℝ) / Ls.sum * Real.logb 2 ((Ls.sum : ℝ) / L)).sum

/-- Rounding down only helps: `⌊lg(n/L)⌋ ≤ lg(n/L)`. -/
theorem natLog2_le_logb {n L : ℕ} (hL : 0 < L) (hLn : L ≤ n) :
    (Nat.log2 (n / L) : ℝ) ≤ Real.logb 2 ((n : ℝ) / L) := by
  rw [Nat.log2_eq_log_two]
  calc (Nat.log 2 (n / L) : ℝ) ≤ Real.logb 2 ((n / L : ℕ) : ℝ) := Real.natLog_le_logb _ _
    _ ≤ Real.logb 2 ((n : ℝ) / L) := by
        apply Real.logb_le_logb_of_le (by norm_num)
        · exact_mod_cast Nat.div_pos hLn hL
        · exact Nat.cast_div_le

/-- `Σ L·(f(L) + 2) = n · Σ (L/n)·f(L) + 2·Σ L`. -/
theorem sum_split (n : ℝ) (hn : n ≠ 0) (f : ℕ → ℝ) (Ls : List ℕ) :
    (Ls.map fun L : ℕ => (L : ℝ) * (f L + 2)).sum
      = n * (Ls.map fun L : ℕ => (L : ℝ) / n * f L).sum + 2 * (Ls.sum : ℕ) := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
    field_simp
    ring

/-- **Guarantee 1 with the entropy** (Theorem 3.3 of *Multiway Powersort* for `k = 2`, merge-cost
part): Powersort's merge cost is at most `n·(H + 2)`. -/
theorem powersortTree_mergeCost_entropy {Ls : List ℕ} (hpos : ∀ L ∈ Ls, 0 < L) :
    ((powersortTree Ls).mergeCost : ℝ) ≤ Ls.sum * (entropy Ls + 2) := by
  have boxes : ((powersortTree Ls).mergeCost : ℝ) ≤ ((Ls.map fun L => L * box Ls.sum L).sum : ℕ) :=
    mod_cast powersortTree_mergeCost hpos
  have fits : ∀ L ∈ Ls, L ≤ Ls.sum := fun L hL => List.single_le_sum (by simp) L hL
  rcases Nat.eq_zero_or_pos Ls.sum with h0 | hn
  · have : Ls = [] := List.eq_nil_iff_forall_not_mem.2 fun L hL => by
      have := hpos L hL; have := fits L hL; omega
    subst this; simpa using boxes
  calc ((powersortTree Ls).mergeCost : ℝ)
      ≤ ((Ls.map fun L => L * box Ls.sum L).sum : ℕ) := boxes
    _ = (Ls.map fun L : ℕ => (L : ℝ) * ((Nat.log2 (Ls.sum / L) : ℝ) + 2)).sum := by
        rw [Nat.cast_list_sum, List.map_map]; simp [Function.comp_def, box]
    _ ≤ (Ls.map fun L : ℕ => (L : ℝ) * (Real.logb 2 ((Ls.sum : ℝ) / L) + 2)).sum := by
        apply List.sum_le_sum
        intro L hL
        have := natLog2_le_logb (hpos L hL) (fits L hL)
        gcongr
    _ = Ls.sum * (entropy Ls + 2) := by
        rw [sum_split (Ls.sum : ℝ) (by positivity)]
        unfold entropy
        ring

end Powersort
