/-
The actual Gibbs velocity score from a weak square-root gradient.
-/
module

public import SpaceTimeHWI.Probability.Gibbs
public import SpaceTimeHWI.Probability.WeakGaussian
public import SpaceTimeHWI.Analysis.WeakWeightedSquare
public import SpaceTimeHWI.Analysis.SquareScoreAction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The literal Gibbs weight and the ordinary velocity score

The reference measure is the actual spatial Gibbs law times the actual
standard Gaussian. Its positive smooth Lebesgue density has velocity
derivative `-v * w`. Applying the proved local square rule and smooth
multiplier rule therefore constructs the ordinary score from a genuine
weak velocity gradient of the square-root density.

This fixed-time infrastructure does not define source Fisher information,
postulate a time-dependent measurable gradient, or identify the action with
the full square-root energy on the zero set.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Probability

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "P" => E × V

local instance phaseVolume_isAddHaarMeasure : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance phaseVolume_isNegInvariant : (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure E).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The product Gibbs law is exactly the measure with its literal phase
Lebesgue density. The integrable partition function is part of its domain. -/
theorem gibbs_prod_stdGaussian_eq_withDensity (U : E → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      (volume : Measure P).withDensity (fun z => ENNReal.ofReal
        ((Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2)) := by
  rw [gibbsMeasure, stdGaussian_eq_withDensity,
    prod_withDensity₀ (integrable_gibbs_density hZ).aemeasurable.ennreal_ofReal
      measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable,
    Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (gibbs_density_pos hZ z.1).le).symm

/-- The literal phase Gibbs density is strictly positive, including in
dimension zero. -/
theorem gibbs_phase_density_pos (U : E → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) (z : P) :
    0 < (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2 := by
  apply mul_pos (gibbs_density_pos hZ z.1)
  unfold stdGaussianPDFReal
  positivity

/-- Smoothness belongs to the reference Gibbs weight; no smoothness of the
input probability density is imposed. -/
theorem contDiff_gibbs_phase_density (U : E → ℝ) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun z : P =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2) :=
  (((hU.comp contDiff_fst).neg.exp).div_const _).mul
    (contDiff_stdGaussianPDFReal.comp contDiff_snd)

/-- The actual directional velocity derivative of the literal Gibbs
Lebesgue density. Spatial and velocity dimensions may differ. -/
theorem fderiv_gibbs_phase_density_velocity (U : E → ℝ)
    (hU : ContDiff ℝ ∞ U) (z : P) (v : V) :
    fderiv ℝ (fun z : P =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2) z
      ((ContinuousLinearMap.inr ℝ E V) v) =
        -((Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2) *
          ⟪z.2, v⟫ := by
  let a : ℝ := Real.exp (-U z.1) / (∫ x, Real.exp (-U x))
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hs : HasFDerivAt (fun y : V => (z.1, y)) (ContinuousLinearMap.inr ℝ E V) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hc := ((contDiff_gibbs_phase_density U hU).differentiable (by simp) z).hasFDerivAt.comp z.2 hs
  change HasFDerivAt (fun y : V => a * stdGaussianPDFReal y)
    ((fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ E V)) z.2 at hc
  have hp := (contDiff_stdGaussianPDFReal.differentiable (by simp) z.2).hasFDerivAt.const_mul a
  have heq := congrArg (fun A : V →L[ℝ] ℝ => A v) (hc.unique hp)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at heq
  rw [fderiv_stdGaussianPDFReal_apply] at heq
  change fderiv ℝ w z ((ContinuousLinearMap.inr ℝ E V) v) = -(a * stdGaussianPDFReal z.2) * ⟪z.2, v⟫
  rw [heq]
  ring

/-- The actual Riesz representative of the Gibbs weight's selected velocity
derivative is exactly minus the velocity times that weight. -/
theorem riesz_gibbs_phase_density_velocity (U : E → ℝ)
    (hU : ContDiff ℝ ∞ U) (z : P) :
    (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ (fun z : P =>
        (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2) z).comp
          (ContinuousLinearMap.inr ℝ E V)) =
      (-((Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2)) • z.2 := by
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    fderiv_gibbs_phase_density_velocity U hU, inner_smul_left, conj_trivial]

/-- A genuine finite-energy weak velocity gradient of the square-root
density constructs the ordinary score, its actual weak derivative identity,
and finite extended action under the literal Gibbs reference measure. -/
theorem gibbs_weak_score_and_action (U : E → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} {G : P → V}
    (hweak : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ E V)
      (fun z => Real.sqrt (g z)) G)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hfinite : (4 : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ (∞ : ℝ≥0∞)) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : P → ℝ := fun z => w z * g z
    let S : P → V := fun z => (2 * w z * Real.sqrt (g z)) • G z
    HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ E V)
        ρ (fun z => S z - ρ z • z.2) ∧
      AEStronglyMeasurable S volume ∧
      (∀ᵐ z ∂volume, S z = ρ z • ((2 / Real.sqrt (g z)) • G z)) ∧
      (∀ z, ρ z = 0 → S z = 0) ∧
      (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ z)) ≤
        (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2)
          ∂(gibbsMeasure volume U hZ).prod (stdGaussian V) ∧
      (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ z)) ≠ (∞ : ℝ≥0∞) := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  let ρ : P → ℝ := fun z => w z * g z
  let S : P → V := fun z => (2 * w z * Real.sqrt (g z)) • G z
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hg0w : ∀ᵐ z ∂volume.withDensity (fun z => ENNReal.ofReal (w z)), 0 ≤ g z := by
    rw [← hμ]
    exact hg0
  have hmassw : (∫ z, g z ∂volume.withDensity (fun z => ENNReal.ofReal (w z))) = 1 := by
    rw [← hμ]
    exact hmass
  have hfinitew : (4 : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2)
      ∂volume.withDensity (fun z => ENNReal.ofReal (w z))) ≠ (∞ : ℝ≥0∞) := by
    rw [← hμ]
    exact hfinite
  have hfield := hweak.weighted_density_of_finite_sqrt_energy hw hw0 hg0w hmassw hfinitew
  have hR (z : P) : (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ E V)) = (-w z) • z.2 :=
    riesz_gibbs_phase_density_velocity U hU z
  have hscore : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ E V)
      ρ (fun z => S z - ρ z • z.2) := by
    refine hfield.congr_ae (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hR, smul_smul]
    change S z + (g z * -w z) • z.2 = S z - (w z * g z) • z.2
    have hc : g z * -w z = -(w z * g z) := by ring
    rw [hc, neg_smul, sub_eq_add_neg]
  have hback : volume ≪ volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    withDensity_absolutelyContinuous' hw.continuous.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hg0vol : ∀ᵐ z ∂volume, 0 ≤ g z := hback.ae_le hg0w
  have hgmeas : AEMeasurable g volume :=
    (integrable_of_integral_eq_one hmassw).aemeasurable.mono_ac hback
  have hGmeas : AEStronglyMeasurable G volume :=
    (locallyIntegrableOn_univ.mp hweak.2.1).aestronglyMeasurable
  have hSmeas : AEStronglyMeasurable S volume :=
    ((aemeasurable_const.mul hw.continuous.measurable.aemeasurable).mul
      hgmeas.sqrt).aestronglyMeasurable.smul hGmeas
  have hbound := lintegral_real_action_sqrt_le hw.continuous.measurable.aemeasurable
    (Eventually.of_forall fun z => (hw0 z).le) hg0vol hGmeas
  rw [← hμ] at hbound
  refine ⟨hscore, hSmeas, ?_, ?_, hbound, ne_top_of_le_ne_top hfinite hbound⟩
  · exact hg0vol.mono fun z hz => weighted_sqrt_score_eq (w z) (g z) (G z) hz
  · intro z hz
    exact square_root_score_zero_of_density_zero (w z) (g z) (G z) hz

end SpaceTimeHWI.Probability

end
