import Powersort
open Powersort

-- the axioms that the theorems rest on: Lean's three standard ones, and no `sorryAx`
#print axioms powersortTree_mergeCost
#print axioms stack_height
#print axioms powersortTree_leaves
#print axioms powersort_eq_mergeSort
#print axioms powerloop_eq_power
#print axioms powersortTree_columns
#print axioms powersortTree_merges
#print axioms boundaryPower_le
#print axioms stack_levels

-- Powersort can also be run: the example of the page
#eval powersortTree [5, 3, 3, 14, 1, 2]
#eval (powersortTree [5, 3, 3, 14, 1, 2]).mergeCost
#eval (powersortTree [5, 3, 3, 14, 1, 2]).columns
#eval (stateAfter [5, 3, 3, 14, 1, 2] 4).stack.map (·.2)
#eval powersort (fun a b => a ≤ b) [3, 4, 9, 1, 2, 8, 8, 0, 5]
