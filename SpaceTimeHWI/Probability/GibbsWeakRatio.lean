module

public import SpaceTimeHWI.Probability.WeakGibbsScore
public import SpaceTimeHWI.Analysis.WeakGradientProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The genuine weak gradient of the Gibbs density ratio

The reciprocal Gibbs weight has the actual velocity derivative v/w.
Multiplying the ordinary weak density gradient by this smooth reciprocal
cancels the Gaussian drift term and constructs the genuine weak velocity
gradient of rho/w. The resulting field carries local integrability and the
full compact-test identity. No classical derivative of the original density
or supplied ratio-gradient identity is assumed.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Probability

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- The reciprocal of the literal Gibbs density has selected velocity
derivative equal to velocity divided by that density. -/
theorem riesz_inv_gibbs_phase_density_velocity
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) (z : P) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal q.2
    (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ (fun q => (w q)⁻¹) z).comp (ContinuousLinearMap.inr ℝ V V)) =
      (w z)⁻¹ • z.2 := by
  intro w
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 : 0 < w z := gibbs_phase_density_pos U hZ z
  have hD := (hasDerivAt_inv hw0.ne').comp_hasFDerivAt z
    (hw.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt (fun q => (w q)⁻¹) (-(w z ^ 2)⁻¹ • fderiv ℝ w z) z at hD
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, hD.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.inr_apply]
  have hweight : fderiv ℝ w z (0, v) = -w z * ⟪z.2, v⟫ :=
    fderiv_gibbs_phase_density_velocity U hU z v
  rw [hweight, inner_smul_left, conj_trivial]
  field_simp [hw0.ne']

/-- A genuine ordinary weak score gives the actual weak velocity gradient
of the density ratio. The product rule proves local integrability of the
new gradient and preserves the full weak-test identity. -/
theorem gibbs_density_ratio_weak_velocity_gradient
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {r : P → ℝ} {S : P → V}
    (h : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      r (fun z => S z - r z • z.2)) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun z => r z / w z) (fun z => (w z)⁻¹ • S z) := by
  intro w
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hInv : ContDiff ℝ ∞ (fun z => (w z)⁻¹) := hw.inv (fun z => (hw0 z).ne')
  have hout := h.mul_smooth hInv
  apply hout.congr_ae
  · filter_upwards with z
    rw [div_eq_mul_inv, mul_comm]
  · filter_upwards with z
    rw [riesz_inv_gibbs_phase_density_velocity U hU hZ z]
    change (w z)⁻¹ • (S z - r z • z.2) + r z • ((w z)⁻¹ • z.2) =
      (w z)⁻¹ • S z
    module


end SpaceTimeHWI.Probability

end
