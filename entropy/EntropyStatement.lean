import Mathlib.Analysis.SpecialFunctions.Log.Base
import Powersort.Policy
/-
# What is proved with real numbers

The statement without the proof, for `lake comparator`.  All definitions but the entropy are in
`../Statements.lean`.
-/

namespace Powersort

/-- **Entropy** of the run lengths, `H = Σ (L/n)·lg(n/L)`. -/
noncomputable def entropy (Ls : List ℕ) : ℝ :=
  (Ls.map fun L : ℕ => (L : ℝ) / Ls.sum * Real.logb 2 ((Ls.sum : ℝ) / L)).sum

/-- **Guarantee 1**, `M ≤ n·(H + 2)`. -/
theorem powersortTree_mergeCost_entropy {Ls : List ℕ} (hpos : ∀ L ∈ Ls, 0 < L) :
    ((powersortTree Ls).mergeCost : ℝ) ≤ Ls.sum * (entropy Ls + 2) := sorry

end Powersort
