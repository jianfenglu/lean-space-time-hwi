module

public import SpaceTimeHWI.Analysis.EntropyTruncation
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalized Gibbs mixed products and literal weak-gradient pairings

Positive reference weight and nonnegative relative density identify the
ordinary normalized mixed product with the source current/gradient pairing
divided by density. Total real division handles vacuum directly. Applying
the actual entropy curvature then gives the literal second-derivative term.
These are pointwise algebraic identities; no weak PDE or chain rule is an
input or conclusion of this module.
-/

public section
set_option autoImplicit false

open scoped RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normalized ordinary mixed product, divided by the positive reference
weight, is the literal current/weak-gradient pairing divided by the relative
density. The identity includes density zero using total real division; it
requires no separate vacuum condition. -/
theorem normalized_gibbs_mixed_eq_pairing_div_density
    (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) (W S : H) :
    w⁻¹ * ⟪(Real.sqrt (w * q))⁻¹ • (w • W), (Real.sqrt (w * q))⁻¹ • S⟫ =
      ⟪W, w⁻¹ • S⟫ / q := by
  by_cases hq0 : q = 0
  · simp only [hq0, mul_zero, Real.sqrt_zero, inv_zero, zero_smul, inner_zero_left,
      div_zero]
  have hs : Real.sqrt (w * q) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hw (lt_of_le_of_ne hq (Ne.symm hq0)))).ne'
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  field_simp [hw.ne', hq0, hs]
  rw [Real.sq_sqrt (mul_nonneg hw.le hq)]

/-- The constructed source curvature converts the normalized truncated mixed
term into the literal second-derivative pairing, including density zero. -/
theorem entropy_cutoff_normalized_gibbs_mixed_eq_second_deriv
    (n : ℕ) (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) (W S : H) :
    entropyCutoff n q *
        (w⁻¹ * ⟪(Real.sqrt (w * q))⁻¹ • (w • W), (Real.sqrt (w * q))⁻¹ • S⟫) =
      deriv (deriv (entropyTruncation n)) q * ⟪W, w⁻¹ • S⟫ := by
  rw [normalized_gibbs_mixed_eq_pairing_div_density w q hw hq W S,
    entropyTruncation_second_deriv]
  change entropyCutoff n q * (⟪W, w⁻¹ • S⟫ / q) =
    (entropyCutoff n q / q) * ⟪W, w⁻¹ • S⟫
  ring


end SpaceTimeHWI.Analysis

end
