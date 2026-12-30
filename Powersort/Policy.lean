import Powersort.Tree
/-
# The Powersort merge policy  (Munro & Wild 2018, Algorithm 2)

The policy sees only run lengths.  It reads the runs from left to right.  One (merged) run is
*in hand*; the other unfinished ones *wait* on a stack, each on the level of the boundary to
its right.  For each new run, the policy

1. computes the power `P` of the boundary in front of it,
2. finishes the merges that wait below level `P`,
3. lets the run in hand wait on level `P` and takes the new run in hand.

At the end, all waiting merges are finished, from the lowest level up.
-/

namespace Powersort

/-- The **stack** of waiting runs, top first.  An entry `(t, P)` is a (merged) run `t` that waits
on level `P`, the power of the boundary to its right. -/
abbrev Stack := List (MergeTree × Nat)

/-- **Finish the merges that wait below level `p`**: merge the run in hand, `cur`, with the runs
on top of the stack, as long as they wait on a level below `p`.  Returns what is left of the
stack, and the merged run. -/
def collapse (p : Nat) : Stack → MergeTree → Stack × MergeTree
  | [], cur => ([], cur)
  | (t, P) :: st, cur => if p < P then collapse p st (.node P t cur) else ((t, P) :: st, cur)

/-- **Finish**: merge the run in hand with all waiting runs, from the top of the stack down. -/
def finish : Stack → MergeTree → MergeTree
  | [], cur => cur
  | (t, P) :: st, cur => finish st (.node P t cur)

/-- State between two runs: the stack, and the run in hand, which starts at index `s` and has
length `len`.  (It is the run read last; the merged runs are on the stack.) -/
structure State where
  /-- the waiting runs with their levels, top first -/
  stack : Stack
  /-- start index of the run in hand -/
  s : Nat
  /-- length of the run in hand -/
  len : Nat

/-- State after reading the first run. -/
def init (L : Nat) : State := ⟨[], 0, L⟩

/-- **Read the next run**, of length `L` (`n` is the input length): compute the power `P` of the
boundary in front of it, finish the merges that wait below level `P`, let the result wait on
level `P`, and take the new run in hand. -/
def step (n : Nat) (σ : State) (L : Nat) : State :=
  let P := boundaryPower n σ.s σ.len L
  let r := collapse P σ.stack (.leaf σ.len)
  { stack := (r.2, P) :: r.1, s := σ.s + σ.len, len := L }

/-- The merge tree that we get by finishing now. -/
def State.tree (σ : State) : MergeTree := finish σ.stack (.leaf σ.len)

/-- **Powersort's merge tree** for the run lengths `Ls`: take the first run in hand, read all
other runs, finish.  The input length `n` is the sum of the run lengths. -/
def powersortTree : List Nat → MergeTree
  | [] => .leaf 0
  | L :: Ls => (Ls.foldl (step (L + Ls.sum)) (init L)).tree

/-- Powersort's state after it has read the first run and `k` more (all of them, if there are
fewer). -/
def stateAfter : List Nat → Nat → State
  | [], _ => init 0
  | L :: Ls, k => (Ls.take k).foldl (step (L + Ls.sum)) (init L)

end Powersort
