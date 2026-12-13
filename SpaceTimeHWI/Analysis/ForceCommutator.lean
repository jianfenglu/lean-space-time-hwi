/-
Actual force commutators for compact phase-space convolution kernels.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Force commutators and local increment bounds

Both convolutions in the force commutator are proved to exist at every point
from a continuous compact kernel, an actual integrable density, and a
continuous force. Only the force increments on the kernel support enter the
estimate; no global bound on the force or its derivative is assumed.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

variable {d : ℕ} {F : Type*}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private instance phaseVolume_isAddHaarMeasure : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance phaseVolume_isNegInvariant : (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The density and force-weighted density have actual compact-kernel
convolutions at every point, even when the force grows at infinity. -/
theorem force_convolution_existsAt
    {k r : P → ℝ} {G : V → F} (hk : Continuous k) (hc : HasCompactSupport k)
    (hr : Integrable r volume) (hG : Continuous G) (z : P) :
    ConvolutionExistsAt k r z (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
      ConvolutionExistsAt k (fun w : P => r w • G w.1) z
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  have hkr := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hr.locallyIntegrable
  have hrshift : Integrable (fun y : P => r (z - y)) volume :=
    ((volume : Measure P).measurePreserving_sub_left z).integrable_comp_of_integrable hr
  have hforce : Continuous (fun y : P => k y • G (z.1 - y.1)) :=
    hk.smul (hG.comp (continuous_const.sub continuous_fst))
  have hcforce : HasCompactSupport (fun y : P => k y • G (z.1 - y.1)) :=
    hc.smul_right
  have hprod := hrshift.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hforce hcforce
  refine ⟨hkr z, hprod.congr ?_⟩
  filter_upwards with y
  change r (z - y) • (k y • G (z.1 - y.1)) = k y • (r (z - y) • G (z.1 - y.1))
  rw [smul_smul, smul_smul, mul_comm]

/-- With actual integrability of both convolution terms, the force
commutator equals the integral of the actual local force increments. -/
theorem convolution_force_commutator_eq_integral [CompleteSpace F]
    {k r : P → ℝ} {G : V → F} (z : P)
    (hkr : ConvolutionExistsAt k r z (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    (hkG : ConvolutionExistsAt k (fun w : P => r w • G w.1) z
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z • G z.1 -
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w : P => r w • G w.1)) z =
      ∫ y, (k y * r (z - y)) • (G z.1 - G (z.1 - y.1)) := by
  have hscalar : Integrable (fun y : P => k y * r (z - y)) volume := hkr
  have hvector : Integrable (fun y : P => k y • (r (z - y) • G (z.1 - y.1))) volume := hkG
  simp only [convolution_lsmul, smul_eq_mul]
  rw [← integral_smul_const]
  change (∫ y : P, (k y * r (z - y)) • G z.1) -
    ∫ y : P, k y • (r (z - y) • G (z.1 - y.1)) = _
  rw [← integral_sub (hscalar.smul_const (G z.1)) hvector]
  apply integral_congr_ae
  filter_upwards with y
  simp only [smul_sub, mul_smul]

/-- An increment bound on the kernel support gives the exact pointwise
commutator bound by the smoothed density. -/
theorem norm_force_commutator_le [CompleteSpace F]
    {k r : P → ℝ} {G : V → F} (hk : Continuous k) (hc : HasCompactSupport k)
    (hkn : ∀ y, 0 ≤ k y) (hr : Integrable r volume) (hrn : ∀ᵐ y ∂volume, 0 ≤ r y)
    (hG : Continuous G) (z : P) {C : ℝ}
    (hincrement : ∀ y ∈ Function.support k, ‖G z.1 - G (z.1 - y.1)‖ ≤ C) :
    ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z • G z.1 -
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w : P => r w • G w.1)) z‖ ≤
      C * (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z := by
  obtain ⟨hkr, hkG⟩ := force_convolution_existsAt hk hc hr hG z
  rw [convolution_force_commutator_eq_integral z hkr hkG]
  have hscalar : Integrable (fun y : P => k y * r (z - y)) volume := hkr
  have hrshift : ∀ᵐ y ∂volume, 0 ≤ r (z - y) :=
    ((volume : Measure P).measurePreserving_sub_left z).quasiMeasurePreserving.ae hrn
  have hbound : ∀ᵐ y ∂volume,
      ‖(k y * r (z - y)) • (G z.1 - G (z.1 - y.1))‖ ≤ C * (k y * r (z - y)) := by
    filter_upwards [hrshift] with y hry
    by_cases hky : k y = 0
    · simp only [hky, zero_mul, zero_smul, norm_zero, mul_zero, le_refl]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkn y) hry)]
      exact (mul_le_mul_of_nonneg_left (hincrement y hky)
        (mul_nonneg (hkn y) hry)).trans_eq (mul_comm _ _)
  simpa only [integral_const_mul, convolution_lsmul, smul_eq_mul] using
    norm_integral_le_of_norm_le (hscalar.const_mul C) hbound

end SpaceTimeHWI.Analysis

end
