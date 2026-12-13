/-
Finite first moments of a concrete smooth positive Gaussian background.
-/
module

public import SpaceTimeHWI.Kinetic.RegularizedPathLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A smooth positive background with a genuine first moment

The literal normalized density `exp (-‖x‖ ^ 2)` has finite first moment in
every finite-dimensional real Hilbert space. Its weighted norm is dominated
by the integrable wider Gaussian `exp (-(1/2) * ‖x‖ ^ 2)`. The resulting
existence theorem retains the smoothness, strict positivity and normalization
of the earlier background construction and also gives integrability under
its actual density measure.

These are ordinary background estimates for compact superposition. They do
not construct a characteristic law or close source Lemma A.5.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (a : ℂ)) (by simpa only [Complex.ofReal_re] using ha) 0 (0 : E)
  have hc : Integrable
      (fun x : E => Complex.exp (((-a * ‖x‖ ^ 2) : ℝ) : ℂ)) volume := by
    simpa only [zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow] using h
  have hr : Integrable
      (fun x : E => (Complex.exp (((-a * ‖x‖ ^ 2) : ℝ) : ℂ)).re) volume := hc.re
  simpa only [Complex.exp_ofReal_re] using hr

/-- The concrete unnormalized Gaussian has a genuinely integrable weighted
norm. A wider integrable Gaussian supplies domination in every dimension. -/
theorem integrable_norm_mul_exp_neg_norm_sq :
    Integrable (fun x : E => ‖x‖ * Real.exp (-‖x‖ ^ 2)) volume := by
  have hg : Integrable
      (fun x : E => Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (by norm_num)
  refine hg.mono'
    (continuous_norm.mul (continuous_norm.pow 2).neg.rexp).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hpoly : ‖x‖ ≤ ‖x‖ ^ 2 / 2 + 1 := by
      nlinarith only [sq_nonneg (‖x‖ - 1)]
    have hexp : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 2) :=
      hpoly.trans (Real.add_one_le_exp _)
    calc
      ‖x‖ * Real.exp (-‖x‖ ^ 2) ≤
          Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- A concrete smooth strictly positive normalized Gaussian background has
finite first moment, both as a Lebesgue-weighted integral and under its
actual density measure. The zero-dimensional case is included. -/
theorem exists_smooth_positive_gaussian_background_first_moment :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < p x) ∧
      Integrable p volume ∧ (∫ x, p x) = 1 ∧
      Integrable (fun x => ‖x‖ * p x) volume ∧
      Integrable (fun x : E => ‖x‖)
        (volume.withDensity (fun x => ENNReal.ofReal (p x))) := by
  have hi : Integrable (fun x : E => Real.exp (-‖x‖ ^ 2)) volume := by
    simpa only [neg_one_mul] using
      (integrable_exp_neg_mul_norm_sq (E := E) (a := 1) (by norm_num))
  let Z : ℝ := ∫ x : E, Real.exp (-‖x‖ ^ 2)
  have hZ : 0 < Z := integral_exp_pos hi
  let p : E → ℝ := fun x => Real.exp (-‖x‖ ^ 2) / Z
  have hps : ContDiff ℝ ∞ p := ((contDiff_norm_sq ℝ).neg.exp).div_const Z
  have hp0 (x : E) : 0 < p x := div_pos (Real.exp_pos _) hZ
  have hpi : Integrable p volume := hi.div_const Z
  have hmass : (∫ x, p x) = 1 := by
    dsimp only [p]
    rw [integral_div]
    exact div_self hZ.ne'
  have hmoment : Integrable (fun x => ‖x‖ * p x) volume := by
    simpa only [p, mul_div_assoc] using
      (integrable_norm_mul_exp_neg_norm_sq (E := E)).div_const Z
  have hdensity : AEMeasurable (fun x : E => ENNReal.ofReal (p x)) volume :=
    hps.continuous.measurable.ennreal_ofReal.aemeasurable
  have hfinite : ∀ᵐ x : E ∂volume, ENNReal.ofReal (p x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨p, hps, hp0, hpi, hmass, hmoment, ?_⟩
  apply (integrable_withDensity_iff_integrable_smul₀' hdensity hfinite).2
  simpa only [ENNReal.toReal_ofReal (hp0 _).le, smul_eq_mul, mul_comm] using hmoment

end SpaceTimeHWI.Kinetic

end
