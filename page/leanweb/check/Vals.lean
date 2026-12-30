import Powersort
open Powersort

def tstr : MergeTree → String
  | .leaf L => s!"leaf {L}"
  | .node P l r => s!"node {P} ({tstr l}) ({tstr r})"
def stackStr (st : Stack) : String := "[" ++ ", ".intercalate (st.map fun e => s!"({tstr e.1}, {e.2})") ++ "]"
def stateStr (σ : State) : String := "{ stack := " ++ stackStr σ.stack ++ s!", s := {σ.s}, len := {σ.len} }"
def starts : List Nat → Nat → List Nat
  | [], _ => []
  | L :: Ls, s => s :: starts Ls (s + L)
def report (Ls : List Nat) : IO Unit := do
  let n := Ls.sum
  let T := powersortTree Ls
  let ss := starts Ls 0
  IO.println s!"T {tstr T}"
  IO.println s!"M {T.mergeCost}"
  IO.println s!"B {(Ls.map fun L => L * box Ls.sum L).sum}"
  IO.println s!"COL {T.columns.map fun c => (c.len, c.levels)}"
  IO.println s!"LG {Nat.log2 n + 1}"
  for k in List.range Ls.length do
    IO.println s!"S {k} {stateStr (stateAfter Ls k)}"
    IO.println s!"TR {k} {tstr (stateAfter Ls k).tree}"
    IO.println s!"SZ {k} {stackSize (stateAfter Ls k).stack} {topLevel (stateAfter Ls k).stack} {(stateAfter Ls k).stack.length}"
  let trip := (ss.zip Ls).zip (Ls.drop 1)
  IO.println s!"BP {trip.map fun ((s, L), L') => boundaryPower n s L L'}"
  IO.println s!"PL {trip.map fun ((s, L), L') => powerloop s L L' n}"
  IO.println s!"MID {(ss.zip Ls).map fun (s, L) => mid s L}"
  for p in List.range 6 do
    IO.println s!"C {p} {(ss.zip Ls).map fun (s, L) => poles n p (mid s L)}"
  IO.println s!"BOX {Ls.map fun L => box n L}"

def main : IO Unit := do
  IO.println "== [5, 3, 3, 14, 1, 2]"
  report [5, 3, 3, 14, 1, 2]
  IO.println "== [1, 2, 4, 8, 16, 32]"
  report [1, 2, 4, 8, 16, 32]
  IO.println "== [4, 4, 4, 4, 4, 4, 4, 4]"
  report [4, 4, 4, 4, 4, 4, 4, 4]
  IO.println "== [1, 1, 1, 40, 1, 1, 1, 1]"
  report [1, 1, 1, 40, 1, 1, 1, 1]
  IO.println "== [8, 7, 6, 5, 4, 3, 2, 1]"
  report [8, 7, 6, 5, 4, 3, 2, 1]
  IO.println "== [30, 1, 1]"
  report [30, 1, 1]
  IO.println "== [7]"
  report [7]
  IO.println "== [1, 1]"
  report [1, 1]
  IO.println "== [2, 1]"
  report [2, 1]
  IO.println "== [7, 1, 2, 2, 6, 1]"
  report [7, 1, 2, 2, 6, 1]
  IO.println "== [1, 2, 7, 7, 2, 4, 2, 7, 1]"
  report [1, 2, 7, 7, 2, 4, 2, 7, 1]
  IO.println "== [1, 3, 3, 3, 1, 3, 3, 2, 1, 1, 1, 3, 1, 2]"
  report [1, 3, 3, 3, 1, 3, 3, 2, 1, 1, 1, 3, 1, 2]
  IO.println "== [2, 5, 3, 2, 4, 6, 2]"
  report [2, 5, 3, 2, 4, 6, 2]
  IO.println "== [3, 1, 3, 1, 2, 3, 3, 2, 2]"
  report [3, 1, 3, 1, 2, 3, 3, 2, 2]
  IO.println "== [24, 20, 16, 51, 12, 45, 50, 16]"
  report [24, 20, 16, 51, 12, 45, 50, 16]
  IO.println "== [17, 16]"
  report [17, 16]
  IO.println "== [19, 39, 5, 8, 33, 27]"
  report [19, 39, 5, 8, 33, 27]
  IO.println "== [5, 16, 14]"
  report [5, 16, 14]
  IO.println "== [3]"
  report [3]
  IO.println "== [11, 12, 20, 16, 19, 15, 3, 3, 9, 16]"
  report [11, 12, 20, 16, 19, 15, 3, 3, 9, 16]
  IO.println "== [1, 3, 3, 2, 3, 3, 3, 2, 2, 3, 2, 3]"
  report [1, 3, 3, 2, 3, 3, 3, 2, 2, 3, 2, 3]
  IO.println "== [2, 2, 1, 3, 1, 2]"
  report [2, 2, 1, 3, 1, 2]
  IO.println "== [5]"
  report [5]
  IO.println "== [7, 7, 8]"
  report [7, 7, 8]
  IO.println "== [8, 7]"
  report [8, 7]
  IO.println "== [5, 14, 18, 9, 14, 12, 13, 8, 5]"
  report [5, 14, 18, 9, 14, 12, 13, 8, 5]
  IO.println "== [3, 4]"
  report [3, 4]
  IO.println "== [1, 8, 3, 5, 5, 1, 3, 7, 6, 6, 3]"
  report [1, 8, 3, 5, 5, 1, 3, 7, 6, 6, 3]
  IO.println "== [2, 3, 3, 2, 2, 2, 2, 1, 2, 3, 2, 1]"
  report [2, 3, 3, 2, 2, 2, 2, 1, 2, 3, 2, 1]
  IO.println "== [1, 2, 1, 1]"
  report [1, 2, 1, 1]
  IO.println "== [1, 1, 3, 1, 3, 1]"
  report [1, 1, 3, 1, 3, 1]
  IO.println "== [1, 1, 3, 2, 1, 3]"
  report [1, 1, 3, 2, 1, 3]
  IO.println "== [20, 12, 16, 4, 4]"
  report [20, 12, 16, 4, 4]
  IO.println "== [30, 31, 31, 20, 6, 10, 7, 48, 22, 48, 17, 31, 54, 45]"
  report [30, 31, 31, 20, 6, 10, 7, 48, 22, 48, 17, 31, 54, 45]
  IO.println "== [1, 3, 2]"
  report [1, 3, 2]
  IO.println "== [3, 2, 3]"
  report [3, 2, 3]
  IO.println "== [3, 2, 3, 2, 1, 2, 1, 3, 3, 3, 2, 3, 1, 3]"
  report [3, 2, 3, 2, 1, 2, 1, 3, 3, 3, 2, 3, 1, 3]
  IO.println "== [4, 7, 4, 4, 8, 6, 1, 1, 5, 8, 5, 4, 6]"
  report [4, 7, 4, 4, 8, 6, 1, 1, 5, 8, 5, 4, 6]
  IO.println "== [12, 3, 8, 4, 8, 16, 7, 11]"
  report [12, 3, 8, 4, 8, 16, 7, 11]
  IO.println "== [40, 58, 40, 54]"
  report [40, 58, 40, 54]
  IO.println "== [59]"
  report [59]
  IO.println "== [3, 4, 13, 7, 16, 6, 14, 11, 3, 13, 15]"
  report [3, 4, 13, 7, 16, 6, 14, 11, 3, 13, 15]
  IO.println "== [3, 1, 1, 1, 1, 1, 3]"
  report [3, 1, 1, 1, 1, 1, 3]
  IO.println "== [8, 6, 3, 3, 1, 1, 2, 3]"
  report [8, 6, 3, 3, 1, 1, 2, 3]
  IO.println "== [4, 1, 5, 4, 5, 4, 6]"
  report [4, 1, 5, 4, 5, 4, 6]
  IO.println "== [54, 9, 4, 59, 48]"
  report [54, 9, 4, 59, 48]
  IO.println "== [43, 38, 53, 58, 34, 27]"
  report [43, 38, 53, 58, 34, 27]
  IO.println "== [3, 1, 8, 3, 1, 3, 3, 3, 8, 2, 1, 6, 8, 2]"
  report [3, 1, 8, 3, 1, 3, 3, 3, 8, 2, 1, 6, 8, 2]
  IO.println "== [1, 1, 2, 1, 1, 3, 2, 3, 1]"
  report [1, 1, 2, 1, 1, 3, 2, 3, 1]
  IO.println "== [2, 2, 3, 3, 3, 3, 1, 3, 2, 2, 3, 3, 2]"
  report [2, 2, 3, 3, 3, 3, 1, 3, 2, 2, 3, 3, 2]
  IO.println "== [5, 4, 8, 3, 7, 2, 7, 8, 6]"
  report [5, 4, 8, 3, 7, 2, 7, 8, 6]
  IO.println "== [7, 2]"
  report [7, 2]
  IO.println "== [4, 5, 12, 5]"
  report [4, 5, 12, 5]
  IO.println "== [8, 4, 2, 7, 8]"
  report [8, 4, 2, 7, 8]
  IO.println "== [3, 7, 7]"
  report [3, 7, 7]
  IO.println "== [13, 23, 21, 6, 47, 24]"
  report [13, 23, 21, 6, 47, 24]
  IO.println "== [18]"
  report [18]
  IO.println "== [46, 2, 25, 22, 34, 40, 19, 33]"
  report [46, 2, 25, 22, 34, 40, 19, 33]
  IO.println "== [1, 1]"
  report [1, 1]
  IO.println "== [9, 2]"
  report [9, 2]
  IO.println "== [5, 3, 7, 5, 7, 3, 8, 6, 2, 5, 1, 3, 7]"
  report [5, 3, 7, 5, 7, 3, 8, 6, 2, 5, 1, 3, 7]
  IO.println "== [1, 3]"
  report [1, 3]
  IO.println "== [3, 20, 8, 3, 9, 4, 15, 1, 11, 18, 14, 9, 20]"
  report [3, 20, 8, 3, 9, 4, 15, 1, 11, 18, 14, 9, 20]
  IO.println "== [3, 3, 1]"
  report [3, 3, 1]
  IO.println "== [5, 1]"
  report [5, 1]
  IO.println "== [5, 5, 4]"
  report [5, 5, 4]
  IO.println "== [33, 44, 12, 18, 23]"
  report [33, 44, 12, 18, 23]
  IO.println "== [2, 1, 1, 1, 3, 3, 3, 1, 3, 2, 1, 2, 1]"
  report [2, 1, 1, 1, 3, 3, 3, 1, 3, 2, 1, 2, 1]
  IO.println "== [43, 32, 35, 54, 57, 26, 33, 20, 45, 14, 15]"
  report [43, 32, 35, 54, 57, 26, 33, 20, 45, 14, 15]
