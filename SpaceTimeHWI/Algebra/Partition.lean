/-
Equal-interval and floor arithmetic for the space-time HWI project.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Equal-interval partition estimates

Theorem 5.2 of arXiv:2611.04831v2 uses the partition count
`N = max 1 ⌊sqrt ρ * T⌋` and length `L = T / N`. This file verifies that
the count is positive, that the length lies below `2 / sqrt ρ`, and that
partitioning preserves the coefficient `max 1 (1 / (ρ * T ^ 2))`.

We use the natural-valued floor because `N` counts intervals. Its argument is
positive in the application, so it agrees with the ordinary integer floor.
The floor estimate for the iteration in Corollary 6.3 is also included.

These are arithmetic lemmas. No controlled-path estimate or entropy inequality
is asserted here.
-/

public section

namespace SpaceTimeHWI.Algebra

/-- The chosen number of intervals is always positive. -/
theorem max_one_floor_pos (s : ℝ) : 0 < max 1 ⌊s⌋₊ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Dividing by the chosen count produces a normalized length strictly below two. -/
theorem div_max_one_floor_lt_two (s : ℝ) :
    s / (max 1 ⌊s⌋₊ : ℕ) < 2 := by
  have hn : (0 : ℝ) < (max 1 ⌊s⌋₊ : ℕ) :=
    Nat.cast_pos.mpr (max_one_floor_pos s)
  have hone : (1 : ℝ) ≤ (max 1 ⌊s⌋₊ : ℕ) := by
    exact_mod_cast (le_max_left 1 ⌊s⌋₊)
  have hfloor : (⌊s⌋₊ : ℝ) ≤ (max 1 ⌊s⌋₊ : ℕ) := by
    exact_mod_cast (le_max_right 1 ⌊s⌋₊)
  apply (div_lt_iff₀ hn).2
  linarith only [Nat.lt_floor_add_one s, hone, hfloor]

/-- Above the crossover scale, the normalized length is at least one. -/
theorem one_le_div_max_one_floor {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ s / (max 1 ⌊s⌋₊ : ℕ) := by
  have hn : 1 ≤ ⌊s⌋₊ := (Nat.one_le_floor_iff s).2 hs
  have hnpos : (0 : ℝ) < (⌊s⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hs)
  rw [max_eq_right hn]
  exact (one_le_div₀ hnpos).2 (Nat.floor_le (zero_le_one.trans hs))

/-- The reciprocal-square cutoff factor is unchanged by the chosen partition. -/
theorem max_one_inv_sq_div_max_one_floor {s : ℝ} (hs : 0 < s) :
    max 1 (1 / (s / (max 1 ⌊s⌋₊ : ℕ)) ^ 2) = max 1 (1 / s ^ 2) := by
  by_cases hsmall : s ≤ 1
  · have hn : ⌊s⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hsmall
    simp only [max_eq_left hn, Nat.cast_one, div_one]
  · have hlarge : 1 ≤ s := (lt_of_not_ge hsmall).le
    have hratio := one_le_div_max_one_floor hlarge
    have hsq_ratio : 1 ≤ (s / (max 1 ⌊s⌋₊ : ℕ)) ^ 2 := by
      nlinarith only [hratio]
    have hsq : 1 ≤ s ^ 2 := by nlinarith only [hlarge]
    have hleft : 1 / (s / (max 1 ⌊s⌋₊ : ℕ)) ^ 2 ≤ 1 := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hsq_ratio)).2
      simpa only [one_mul] using hsq_ratio
    have hright : 1 / s ^ 2 ≤ 1 := by
      apply (div_le_iff₀ (pow_pos hs 2)).2
      simpa only [one_mul] using hsq
    rw [max_eq_left hleft, max_eq_left hright]

/-- The exact positive length bounds for the partition in Theorem 5.2. -/
theorem equal_partition_length_bounds {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    0 < T / (max 1 ⌊Real.sqrt ρ * T⌋₊ : ℕ) ∧
      T / (max 1 ⌊Real.sqrt ρ * T⌋₊ : ℕ) < 2 / Real.sqrt ρ := by
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hn : (0 : ℝ) < (max 1 ⌊Real.sqrt ρ * T⌋₊ : ℕ) :=
    Nat.cast_pos.mpr (max_one_floor_pos (Real.sqrt ρ * T))
  constructor
  · exact div_pos hT hn
  · apply (lt_div_iff₀ hsqrt).2
    rw [div_mul_eq_mul_div, mul_comm T (Real.sqrt ρ)]
    exact div_max_one_floor_lt_two (Real.sqrt ρ * T)

/-- The exact coefficient identity used when averaging the equal-interval estimates. -/
theorem equal_partition_max_coefficient {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    max 1 (1 / (ρ * (T / (max 1 ⌊Real.sqrt ρ * T⌋₊ : ℕ)) ^ 2)) =
      max 1 (1 / (ρ * T ^ 2)) := by
  simpa only [mul_div_assoc, mul_pow, Real.sq_sqrt hρ.le] using
    (max_one_inv_sq_div_max_one_floor (mul_pos (Real.sqrt_pos.mpr hρ) hT))

/-- The floor bound used for complete contraction intervals in Corollary 6.3. -/
theorem half_mul_le_floor_mul {rate t : ℝ} (hrate : 0 < rate) (ht : 1 / rate ≤ t) :
    rate * t / 2 ≤ (⌊rate * t⌋₊ : ℝ) := by
  have hscale : 1 ≤ rate * t := by
    simpa only [mul_comm t rate] using (div_le_iff₀ hrate).1 ht
  exact (Nat.div_two_lt_floor hscale).le

end SpaceTimeHWI.Algebra

end
