import Powersort.Power
/-
# CPython's `powerloop`

CPython (`Objects/listobject.c`) computes powers with whole numbers only: it carries out the
long division of the two middles by `n` bit by bit and stops at the first bit where the two
quotients differ.  This file shows that the loop computes the power.
-/

namespace Powersort

/-- The loop of `powerloop`.  `a` and `b` are the current remainders, `res` is the number of
completed rounds.  (`fuel` bounds the number of rounds; in C the loop is `for (;;)`.) -/
def powerloopAux (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, res => res
  | fuel + 1, a, b, res =>
    if n ≤ a then powerloopAux n fuel (2 * (a - n)) (2 * (b - n)) (res + 1)  -- both bits are 1
    else if n ≤ b then res + 1                                               -- the bits differ
    else powerloopAux n fuel (2 * a) (2 * b) (res + 1)                       -- both bits are 0

/-- CPython's `powerloop(s1, n1, n2, n)`: power of the boundary between the run of length `n1`
that starts at `s1` and the next run, of length `n2`, in an input of length `n`. -/
def powerloop (s1 n1 n2 n : Nat) : Nat :=
  powerloopAux n n (2 * s1 + n1) (2 * s1 + n1 + n1 + n2) 0

/-- Long division: if `x·2^p = q·(2n) + r` with a remainder `r < 2n`, the quotient `q` is the
number of poles that reach level `p`, up to position `x`. -/
theorem poles_eq_of_rem {n p x q r : Nat} (h : x * 2 ^ p = q * (2 * n) + r) (hr : r < 2 * n) :
    poles n p x = q := by
  unfold poles
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * n), Nat.div_eq_of_lt hr]
  omega

/-- The next round of the long division: the next bit of the quotient is 1 exactly if the
remainder `r` is at least `n`. -/
theorem next_bit {n p x q r : Nat} (h : x * 2 ^ p = q * (2 * n) + r) :
    (n ≤ r → x * 2 ^ (p + 1) = (2 * q + 1) * (2 * n) + 2 * (r - n)) ∧
    (r < n → x * 2 ^ (p + 1) = (2 * q) * (2 * n) + 2 * r) := by
  have e : x * 2 ^ (p + 1) = 2 * (q * (2 * n)) + 2 * r := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, h]; omega
  have e0 : (2 * q) * (2 * n) = 2 * (q * (2 * n)) := Nat.mul_assoc ..
  have e1 : (2 * q + 1) * (2 * n) = 2 * (q * (2 * n)) + 2 * n := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  omega

/-- **The loop invariant of `powerloop`.**  After `res` rounds, both middles have the same quotient
`q` (no pole between them reaches level `res`), and `ra`, `rb` are their remainders.  From
such a state the loop returns the power. -/
theorem powerloopAux_eq {n a b : Nat} (hn : 0 < n) (hab : a + 2 ≤ b) (fuel res q ra rb : Nat)
    (ha : a * 2 ^ res = q * (2 * n) + ra) (hra : ra < 2 * n)
    (hb : b * 2 ^ res = q * (2 * n) + rb) (hrb : rb < 2 * n)
    (lo : res < power n a b) (hi : power n a b ≤ res + fuel) :
    powerloopAux n fuel ra rb res = power n a b := by
  induction fuel generalizing res q ra rb with
  | zero => omega
  | succ fuel ih =>
    have order : ra ≤ rb := by
      have := Nat.mul_le_mul_right (2 ^ res) (show a ≤ b by omega); omega
    obtain ⟨a1, a0⟩ := next_bit ha
    obtain ⟨b1, b0⟩ := next_bit hb
    have landed := pole_at_power hn hab
    unfold powerloopAux
    split
    · next one =>          -- both bits are 1: no pole in between reaches level `res + 1`
      have fa := poles_eq_of_rem (a1 one) (by omega)
      have fb := poles_eq_of_rem (b1 (by omega)) (by omega)
      have : power n a b ≠ res + 1 := by intro h; rw [h, fa, fb] at landed; omega
      exact ih _ _ _ _ (a1 one) (by omega) (b1 (by omega)) (by omega) (by omega) (by omega)
    split
    · next zero one =>     -- the bits differ: a pole in between reaches level `res + 1`
      have fa := poles_eq_of_rem (a0 (by omega)) (by omega)
      have fb := poles_eq_of_rem (b1 one) (by omega)
      have := power_le_of_pole hn hab (p := res + 1) (by rw [fa, fb]; omega)
      omega
    · next zero zero' =>   -- both bits are 0: no pole in between reaches level `res + 1`
      have fa := poles_eq_of_rem (a0 (by omega)) (by omega)
      have fb := poles_eq_of_rem (b0 (by omega)) (by omega)
      have : power n a b ≠ res + 1 := by intro h; rw [h, fa, fb] at landed; omega
      exact ih _ _ _ _ (a0 (by omega)) (by omega) (b0 (by omega)) (by omega) (by omega) (by omega)

/-- **CPython's `powerloop` computes the power** (under the conditions that CPython asserts). -/
theorem powerloop_eq_power {s1 n1 n2 n : Nat} (h1 : 0 < n1) (h2 : 0 < n2)
    (hle : s1 + n1 + n2 ≤ n) : powerloop s1 n1 n2 n = boundaryPower n s1 n1 n2 := by
  have hn : 0 < n := by omega
  have hab : 2 * s1 + n1 + 2 ≤ 2 * s1 + n1 + n1 + n2 := by omega
  have hb : 2 * s1 + n1 + n1 + n2 < 2 * n := by omega
  have hlog := power_le_log hn hab
  have : Nat.log2 n < n := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  rw [boundaryPower, show mid (s1 + n1) n2 = 2 * s1 + n1 + n1 + n2 by unfold mid; omega]
  exact powerloopAux_eq hn hab n 0 0 _ _ (by simp) (by omega) (by simp) hb
    (power_pos hn hab hb) (by omega)

end Powersort
