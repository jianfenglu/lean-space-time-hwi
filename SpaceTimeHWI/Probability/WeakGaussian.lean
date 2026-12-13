/-
Gaussian integration by parts for genuine weak gradients and compact tests.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
public import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Weak Gaussian integration by parts

The reference measure is Mathlib's actual standard Gaussian. Its literal
Lebesgue density is the pinned Gaussian-density provider, and its derivative
is computed here. Compact smooth tests then give Gaussian integration by
parts for the genuine weak derivative relation of `Analysis.WeakGradient`.

No global score identity, weak square rule, or Gaussian log-Sobolev inequality
is assumed or asserted by these local ordinary providers.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped Distributions RealInnerProductSpace ContDiff

namespace SpaceTimeHWI.Probability

variable {ι : Type*} [Fintype ι]

/-- The actual standard Gaussian density is smooth. -/
theorem contDiff_stdGaussianPDFReal :
    ContDiff ℝ ∞ (stdGaussianPDFReal (ι := ι)) := by
  unfold stdGaussianPDFReal
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const 2).exp)

/-- The exact directional derivative of the actual standard Gaussian density. -/
theorem fderiv_stdGaussianPDFReal_apply (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (stdGaussianPDFReal (ι := ι)) x v = -stdGaussianPDFReal x * ⟪x, v⟫ := by
  let c : ℝ := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card ι)⁻¹
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ ι =>
      c * Real.exp (-(‖y‖ ^ 2) / 2))
      (c • (Real.exp (-(‖x‖ ^ 2) / 2) •
        ((2 : ℝ)⁻¹ • -((2 : ℕ) • innerSL ℝ x)))) x := by
    simpa only [div_eq_mul_inv, Pi.neg_apply] using
      ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).mul_const
        ((2 : ℝ)⁻¹)).exp).const_mul c
  change fderiv ℝ (fun y => c * Real.exp (-(‖y‖ ^ 2) / 2)) x v =
    -(c * Real.exp (-(‖x‖ ^ 2) / 2)) * ⟪x, v⟫
  rw [h.fderiv]
  simp only [smul_apply, innerSL_apply_apply, neg_apply, smul_eq_mul, two_smul, add_apply]
  ring

/-- Gaussian integrability on a measurable set is exactly integrability of
the actual Lebesgue density times the function. -/
theorem integrableOn_stdGaussian_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ ι → F} :
    IntegrableOn f s (stdGaussian (EuclideanSpace ℝ ι)) ↔
      IntegrableOn (fun x => stdGaussianPDFReal x • f x) s volume := by
  rw [stdGaussian_eq_withDensity, IntegrableOn, restrict_withDensity hs]
  simpa only [IntegrableOn, ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg _)] using
    (integrable_withDensity_iff_integrable_smul'
      measurable_stdGaussianPDFReal.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) :
      Integrable f ((volume.restrict s).withDensity
          (fun x => ENNReal.ofReal (stdGaussianPDFReal x))) ↔ _)

/-- The actual Gaussian integral on a measurable set equals the weighted
Lebesgue integral; no artificial measure is introduced. -/
theorem setIntegral_stdGaussian_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s)
    (f : EuclideanSpace ℝ ι → F) :
    (∫ x in s, f x ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x in s, stdGaussianPDFReal x • f x := by
  rw [stdGaussian_eq_withDensity]
  simpa only [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg _)] using
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      measurable_stdGaussianPDFReal.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f hs

/-- Compact-test Gaussian integration by parts for a genuine weak gradient.
Each displayed pairing is proved integrable from local Lebesgue integrability;
neither the density nor its weak derivative is assumed smooth. -/
theorem _root_.SpaceTimeHWI.Analysis.HasWeakGradientAlong.gaussian_test {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ ι)} {L : V →L[ℝ] EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → V}
    (h : HasWeakGradientAlong Ω L u G) (φ : 𝓓(Ω, ℝ)) (v : V) :
    IntegrableOn (fun x => φ x * ⟪G x, v⟫) Ω (stdGaussian (EuclideanSpace ℝ ι)) ∧
      IntegrableOn (fun x => u x * fderiv ℝ φ x (L v)) Ω
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      IntegrableOn (fun x => u x * φ x * ⟪x, L v⟫) Ω
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x in Ω, φ x * ⟪G x, v⟫ ∂stdGaussian (EuclideanSpace ℝ ι)) =
        -(∫ x in Ω, u x * fderiv ℝ φ x (L v)
          ∂stdGaussian (EuclideanSpace ℝ ι)) +
          ∫ x in Ω, u x * φ x * ⟪x, L v⟫
            ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨hG, huD, huDw, heq⟩ := h.weighted_test contDiff_stdGaussianPDFReal φ v
  have hGκ : IntegrableOn (fun x => φ x * ⟪G x, v⟫) Ω
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (integrableOn_stdGaussian_iff Ω.isOpen.measurableSet).mpr
    simpa only [smul_eq_mul, mul_assoc] using hG
  have huDκ : IntegrableOn (fun x => u x * fderiv ℝ φ x (L v)) Ω
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (integrableOn_stdGaussian_iff Ω.isOpen.measurableSet).mpr
    simpa only [smul_eq_mul, mul_assoc] using huD
  have huxκ : IntegrableOn (fun x => u x * φ x * ⟪x, L v⟫) Ω
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (integrableOn_stdGaussian_iff Ω.isOpen.measurableSet).mpr
    apply huDw.neg.congr
    filter_upwards with x
    change -(u x * φ x * fderiv ℝ stdGaussianPDFReal x (L v)) =
      stdGaussianPDFReal x * (u x * φ x * ⟪x, L v⟫)
    rw [fderiv_stdGaussianPDFReal_apply]
    ring
  refine ⟨hGκ, huDκ, huxκ, ?_⟩
  have eG : (∫ x in Ω, stdGaussianPDFReal x * φ x * ⟪G x, v⟫) =
      ∫ x in Ω, φ x * ⟪G x, v⟫ ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [setIntegral_stdGaussian_eq Ω.isOpen.measurableSet]
    simp only [smul_eq_mul, mul_assoc]
  have eD : (∫ x in Ω, stdGaussianPDFReal x * u x * fderiv ℝ φ x (L v)) =
      ∫ x in Ω, u x * fderiv ℝ φ x (L v) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [setIntegral_stdGaussian_eq Ω.isOpen.measurableSet]
    simp only [smul_eq_mul, mul_assoc]
  have ex : (∫ x in Ω, u x * φ x * fderiv ℝ stdGaussianPDFReal x (L v)) =
      -(∫ x in Ω, u x * φ x * ⟪x, L v⟫ ∂stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [setIntegral_stdGaussian_eq Ω.isOpen.measurableSet, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [fderiv_stdGaussianPDFReal_apply]
    change u x * φ x * (-stdGaussianPDFReal x * ⟪x, L v⟫) =
      -(stdGaussianPDFReal x * (u x * φ x * ⟪x, L v⟫))
    ring
  rw [eG, eD, ex, sub_neg_eq_add] at heq
  exact heq

end SpaceTimeHWI.Probability

end
