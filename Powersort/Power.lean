/-
# Powers of run boundaries

Notation follows Cawley Gelling, Nebel, Smith, Wild: *Multiway Powersort* (ALENEX 2023),
Section 3, for `k = 2`: the boundary between two adjacent runs has the *midpoint interval*
`(a, b]`, from the middle of the left run to the middle of the right run, and its *power*
is the least `p` such that `(a, b]` contains a multiple of `2^-p` (Definition 3.1).

In pictures: poles stand along the input, one in the middle that reaches level 1 (the top),
two at the quarters that reach level 2, four at the eighths that reach level 3, and so on.
The midpoint interval is a rod that drops from the top until it lands on the tallest pole in
its way.  The level where it lands is the power.

To stay in `Nat`, positions are doubled and not normalized: a run starting at index `s` of
length `L` has its middle at `2*s + L`, which stands for the fraction `(2*s + L) / (2*n)`.
-/

namespace Powersort

/-- **The poles, as a count.**  `poles n p a` is the number of poles that reach level `p` and
stand at or to the left of `a`.  These poles are `n/2^p` elements apart.  (`a` is a doubled
position: it stands for the point `a/2` of the `n` elements.)  In symbols: `⌊a/(2n) · 2^p⌋`.
Between `a` and `b` stands a pole that reaches level `p` exactly if the two counts differ. -/
def poles (n p a : Nat) : Nat := a * 2 ^ p / (2 * n)

/-- Try the levels `p`, `p+1`, … from the top down (at most `fuel` of them) and return the first
one that is reached by a pole between `a` and `b`. -/
def powerFrom (n a b : Nat) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p => if poles n p a < poles n p b then p else powerFrom n a b fuel (p + 1)

/-- **Power**: the level on which the rod from `a` to `b` lands when it drops, that is, the level
of the tallest pole between `a` and `b`.  (Level `n` is always reached, so `n` tries are
enough.) -/
def power (n a b : Nat) : Nat := powerFrom n a b n 0

variable {n a b p : Nat}

/-! ## Counting poles -/

/-- Further to the right, the count is at least as large. -/
theorem poles_mono (h : a ≤ b) : poles n p a ≤ poles n p b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- **Every second pole is taller.**  Of the poles that reach level `p+1`, every second one also
reaches level `p`: half the count on level `p+1` is the count on level `p`. -/
theorem poles_half (n p a : Nat) : poles n (p + 1) a / 2 = poles n p a := by
  unfold poles
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]

/-- No pole inside the input reaches above level 1. -/
theorem poles_zero (h : a < 2 * n) : poles n 0 a = 0 := by
  unfold poles; simpa using Nat.div_eq_of_lt h

/-- **A long rod always finds a pole.**  The poles that reach level `p` are `n/2^p` elements
apart.  If the rod from `a` to `b` is at least that long, one of them stands under it. -/
theorem pole_of_long (hn : 0 < n) (h : a * 2 ^ p + 2 * n ≤ b * 2 ^ p) :
    poles n p a < poles n p b := by
  unfold poles
  have : a * 2 ^ p / (2 * n) + 1 ≤ b * 2 ^ p / (2 * n) := by
    rw [← Nat.add_div_right _ (by omega : 0 < 2 * n)]
    exact Nat.div_le_div_right h
  omega

/-- **On the deepest levels, every rod finds a pole.**  The middles of two neighboring runs are at
least one element apart.  If `2^p ≥ n`, the poles that reach level `p` are at most one apart. -/
theorem long_of_gap (hab : a + 2 ≤ b) (hp : n ≤ 2 ^ p) : a * 2 ^ p + 2 * n ≤ b * 2 ^ p := by
  have := Nat.mul_le_mul_right (2 ^ p) hab
  rw [Nat.add_mul] at this
  omega

/-! ## Where the rod lands -/

/-- What the search returns: a level that is reached by a pole between `a` and `b`, while the
levels tried before it are not. -/
theorem powerFrom_spec (fuel p : Nat) (h : poles n (p + fuel) a < poles n (p + fuel) b) :
    poles n (powerFrom n a b fuel p) a < poles n (powerFrom n a b fuel p) b ∧
    ∀ k, p ≤ k → k < powerFrom n a b fuel p → ¬ poles n k a < poles n k b := by
  induction fuel generalizing p with
  | zero => grind [powerFrom]
  | succ fuel ih =>
    replace ih := ih (p + 1) (by rwa [Nat.add_right_comm])
    unfold powerFrom
    split
    · next here => exact ⟨here, by omega⟩
    · next not_here =>
      exact ⟨ih.1, fun k h1 h2 => by rcases Nat.eq_or_lt_of_le h1 with rfl | h1 <;> grind⟩

/-- Level `n` is reached by a pole between the middles of two neighboring runs. -/
private theorem pole_at_n (hn : 0 < n) (hab : a + 2 ≤ b) :
    poles n (0 + n) a < poles n (0 + n) b := by
  simpa using pole_of_long hn (long_of_gap hab (Nat.le_of_lt Nat.lt_two_pow_self))

/-- Under the rod stands a pole that reaches the level of its power … -/
theorem pole_at_power (hn : 0 < n) (hab : a + 2 ≤ b) :
    poles n (power n a b) a < poles n (power n a b) b :=
  (powerFrom_spec n 0 (pole_at_n hn hab)).1

/-- … and none that reaches higher. -/
theorem no_pole_above_power (hn : 0 < n) (hab : a + 2 ≤ b) (h : p < power n a b) :
    poles n p a = poles n p b := by
  have h1 := (powerFrom_spec n 0 (pole_at_n hn hab)).2 p (Nat.zero_le _) h
  have h2 : poles n p a ≤ poles n p b := poles_mono (by omega)
  omega

/-- If a pole under the rod reaches level `p`, the rod lands on level `p` or higher up. -/
theorem power_le_of_pole (hn : 0 < n) (hab : a + 2 ≤ b) (h : poles n p a < poles n p b) :
    power n a b ≤ p := by
  apply Nat.le_of_not_lt
  intro hlt
  have := no_pole_above_power hn hab hlt
  omega

/-- Level 1 is the top: powers are at least 1. -/
theorem power_pos (hn : 0 < n) (hab : a + 2 ≤ b) (hb : b < 2 * n) : 0 < power n a b := by
  apply Nat.pos_of_ne_zero
  intro h0
  have h := pole_at_power hn hab
  rw [h0, poles_zero hb, poles_zero (by omega)] at h
  omega

/-- No rod drops below level `⌊lg n⌋ + 1`. -/
theorem power_le_log (hn : 0 < n) (hab : a + 2 ≤ b) : power n a b ≤ Nat.log2 n + 1 :=
  power_le_of_pole hn hab
    (pole_of_long hn (long_of_gap hab (Nat.le_of_lt Nat.lt_log2_self)))

/-- **The box above a run** of length `L` hangs down `⌊lg(n/L)⌋ + 2` levels. -/
def box (n L : Nat) : Nat := Nat.log2 (n / L) + 2

/-- **Half a run is long enough.**  If the rod from `a` to `b` covers half of a run of length `L`
(in doubled positions: `a + L ≤ b`), it lands inside the box of this run.  The reason: at the
bottom level of the box, the poles are at most `L/2` apart.  (Proof of Theorem 3.3:
`2^-p ≤ ℓ/2` implies `P ≤ p`.) -/
theorem power_le_of_long {L : Nat} (hn : 0 < n) (hL : 0 < L) (hab : a + 2 ≤ b)
    (hlong : a + L ≤ b) : power n a b ≤ box n L := by
  unfold box
  apply power_le_of_pole hn hab
  apply pole_of_long hn
  have h1 : n / L < 2 ^ ((n / L).log2 + 1) := Nat.lt_log2_self
  have h2 : n < L * (n / L + 1) := Nat.lt_mul_div_succ n hL
  have h3 : L * (n / L + 1) ≤ L * 2 ^ ((n / L).log2 + 1) := Nat.mul_le_mul_left L h1
  have h4 : L * 2 ^ ((n / L).log2 + 2) = 2 * (L * 2 ^ ((n / L).log2 + 1)) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
  have h5 := Nat.mul_le_mul_right (2 ^ ((n / L).log2 + 2)) hlong
  rw [Nat.add_mul] at h5
  omega

/-- **No tie: a taller pole always stands between two poles of the same height.**  Take two rods,
from `x` to `y` and, further right, from `a` to `b`.  If no pole between them (from `y` to `a`)
reaches level `p`, they cannot both land on level `p`: they would lie on two neighboring poles
of the same height, and `poles_half` says that one of these is taller. -/
theorem no_tie (hn : 0 < n) {x y : Nat} (hxy : x + 2 ≤ y) (hab : a + 2 ≤ b) (hb : b < 2 * n)
    (h1 : power n x y = p) (h2 : power n a b = p) (hya : ∀ k, k ≤ p → poles n k y = poles n k a) :
    False := by
  have hp : 0 < p := h2 ▸ power_pos hn hab hb
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  -- on level `k + 1`, a pole stands under each rod
  have under1 := h1 ▸ pole_at_power hn hxy
  have under2 := h2 ▸ pole_at_power hn hab
  -- one level higher, on level `k`, there is none, neither under the rods nor between them
  have above1 : poles n k x = poles n k y := no_pole_above_power hn hxy (by omega)
  have above2 : poles n k a = poles n k b := no_pole_above_power hn hab (by omega)
  have between := hya k (by omega)
  -- but among the poles that reach level `k + 1`, every second one reaches level `k`
  have := poles_half n k x
  have := poles_half n k b
  have := hya (k + 1) (Nat.le_refl _)
  omega

/-! ## Boundaries between runs

The statements below speak about runs (start index and length) instead of middles. -/

/-- Middle of the run that starts at index `s` and has length `L`.  It is *doubled*, `2·(s +
L/2)`, so that it is a whole number; all positions are doubled in this way. -/
def mid (s L : Nat) : Nat := 2 * s + L

/-- **Power of a boundary between two runs**: the run of length `L` that starts at index `s`,
and the next run, of length `L'`, in an input of `n` elements.  It is the level on which the
rod between the middles of the two runs lands. -/
def boundaryPower (n s L L' : Nat) : Nat := power n (mid s L) (mid (s + L) L')

/-- **A long run starts near the top.**  The rod between two runs of lengths `L` and `L'` covers
half of each of them.  So it lands inside the boxes of both. -/
theorem boundaryPower_le {n s L L' : Nat} (hL : 0 < L) (hL' : 0 < L') (hn : s + L + L' ≤ n) :
    boundaryPower n s L L' ≤ box n L ∧ boundaryPower n s L L' ≤ box n L' := by
  unfold boundaryPower mid
  exact ⟨power_le_of_long (by omega) hL (by omega) (by omega),
         power_le_of_long (by omega) hL' (by omega) (by omega)⟩

end Powersort
