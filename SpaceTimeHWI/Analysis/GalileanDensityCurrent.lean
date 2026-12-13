/-
Actual density-law Galilean integrals and their literal convolutions.
-/
module

public import SpaceTimeHWI.Analysis.GalileanCurrentPairing
public import SpaceTimeHWI.Analysis.GalileanConvolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel

/-!
# Density-law and convolution formulas for Galilean currents

The scalar and vector law integrals are identified with convolutions of the
original Lebesgue density and current. Both law-side and Lebesgue-side
integrability are derived from the compact kernel and actual local current
integrability before any integral splitting is used.

The corrected current is then exactly the convolution expression appearing
in the strong normalized-current estimates. The force is only continuous
locally; no global force moment or original density smoothness is assumed.
These are ordinary identities for the approximation and renormalization
assembly, with no assertion of a source theorem or a smoothing limit.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Convolution

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private instance densityCurrentPhaseVolume_isAddHaarMeasure :
    (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance densityCurrentPhaseVolume_isNegInvariant :
    (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The actual law integral equals the literal convolution of its density.
Both displayed integrands are genuinely integrable at every observation
point. The density needs only almost-everywhere measurability and sign. -/
theorem integrable_galilean_kernel_eq_density_convolution
    {ν : Measure P} [IsFiniteMeasureOnCompacts ν]
    {r : P → ℝ} (hr : AEMeasurable r volume)
    (hr0 : ∀ᵐ y ∂volume, 0 ≤ r y)
    (hν : ν = volume.withDensity (fun y => ENNReal.ofReal (r y)))
    {k : P → ℝ} (hk : Continuous k) (hck : HasCompactSupport k) (t : ℝ) (z : P) :
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) ν ∧
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) * r y) volume ∧
    (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂ν) =
      ((fun y : P => k (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z := by
  have hi := (integrable_galilean_phase_kernel_and_current
    (μ := ν) (B := fun _ : P => (0 : V)) locallyIntegrable_zero hk hck t z).1
  have hi' := hi
  rw [hν] at hi'
  have hvol := (integrable_withDensity_iff_integrable_smul₀' hr.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi'
  refine ⟨hi, hvol.congr ?_, ?_⟩
  · filter_upwards [hr0] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]
  · rw [convolution_lsmul_swap, hν,
      integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hr0] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul, smul_eq_mul]
    exact mul_comm _ _

/-- The actual vector law integral equals the convolution of the original
density times its vector field. Compact kernel support transfers genuine
local integrability to both displayed weighted integrands. -/
theorem integrable_galilean_current_eq_density_convolution
    {ν : Measure P} [IsFiniteMeasureOnCompacts ν]
    {r : P → ℝ} (hr : AEMeasurable r volume)
    (hr0 : ∀ᵐ y ∂volume, 0 ≤ r y)
    (hν : ν = volume.withDensity (fun y => ENNReal.ofReal (r y)))
    {B : P → V} (hB : LocallyIntegrable B ν)
    {k : P → ℝ} (hk : Continuous k) (hck : HasCompactSupport k) (t : ℝ) (z : P) :
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y) ν ∧
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (r y • B y)) volume ∧
    (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y ∂ν) =
      ((fun y : P => k (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r y • B y)) z := by
  have hi := (integrable_galilean_phase_kernel_and_current hB hk hck t z).2
  have hi' := hi
  rw [hν] at hi'
  have hvol := (integrable_withDensity_iff_integrable_smul₀' hr.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi'
  have heq : (fun y : P => (ENNReal.ofReal (r y)).toReal •
      (k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y)) =ᵐ[volume]
      fun y : P => k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (r y • B y) := by
    filter_upwards [hr0] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_comm]
  refine ⟨hi, hvol.congr heq, ?_⟩
  rw [convolution_lsmul_swap, hν,
    integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae heq

/-- The force-corrected actual law current has exactly the convolution
formula used by the normalized-current convergence theorem. Only local
integrability of the control and continuity of the force are needed. -/
theorem galilean_corrected_law_current_eq_convolution
    {ν : Measure P} [IsFiniteMeasureOnCompacts ν]
    {r : P → ℝ} (hr : AEMeasurable r volume)
    (hr0 : ∀ᵐ y ∂volume, 0 ≤ r y)
    (hν : ν = volume.withDensity (fun y => ENNReal.ofReal (r y)))
    {A : P → V} (hA : LocallyIntegrable A ν)
    {G : V → V} (hG : Continuous G)
    {k : P → ℝ} (hk : Continuous k) (hck : HasCompactSupport k) (t : ℝ) (z : P) :
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (-G y.1 + A y)) ν ∧
    (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (-G y.1 + A y) ∂ν) +
        (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂ν) • G z.1 =
      ((fun y : P => k (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r y • A y)) z +
      (((fun y : P => k (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z) • G z.1 -
      ((fun y : P => k (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r y • G y.1)) z := by
  have hGl : LocallyIntegrable (fun y : P => G y.1) ν :=
    (hG.comp continuous_fst).locallyIntegrable
  have hR := integrable_galilean_kernel_eq_density_convolution hr hr0 hν hk hck t z
  have hI := integrable_galilean_current_eq_density_convolution hr hr0 hν hA hk hck t z
  have hJ := integrable_galilean_current_eq_density_convolution hr hr0 hν hGl hk hck t z
  have hB : LocallyIntegrable (fun y : P => -G y.1 + A y) ν := hGl.neg.add hA
  refine ⟨(integrable_galilean_phase_kernel_and_current hB hk hck t z).2, ?_⟩
  have heq : (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (-G y.1 + A y) ∂ν) =
      (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • A y ∂ν) -
        ∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • G y.1 ∂ν := by
    rw [← integral_sub hI.1 hJ.1]
    apply integral_congr_ae
    filter_upwards with y
    rw [show -G y.1 + A y = A y - G y.1 by abel, smul_sub]
  rw [heq, hR.2.2, hI.2.2, hJ.2.2]
  abel

end SpaceTimeHWI.Analysis

end
