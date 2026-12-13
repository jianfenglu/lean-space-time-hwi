/-
Weighted and convolution forms of the extended action Jensen inequality.
-/
module

public import SpaceTimeHWI.Analysis.WeightedActionJensen
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Action bounds for actual convolutions

This provider specializes the integral Jensen inequality to nonnegative
kernel weights. Both weighted Bochner integrals are proved integrable before
the convolution inequality is stated. In particular, the infinite-action
case never substitutes a default integral for a nonintegrable current.

The compact-kernel theorem requires only local integrability of the density
and current. It supplies the uncorrected-current upper bound used in the
proof of Lemma A.3, but does not prove the force/score commutator estimates or
the convergence of Galilean smoothing.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

section WeightedIntegral

variable {α F : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {μ : Measure α} {k r : α → ℝ} {B : α → F}

/-- Jensen under a nonnegative kernel weight. Both weighted integrals have
actual integrability premises, independent of whether the action is finite. -/
theorem quadraticAction_weighted_integral_le_lintegral [CompleteSpace F]
    (hk : AEMeasurable k μ) (hkn : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hrn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hkr : Integrable (fun x => k x * r x) μ)
    (hkB : Integrable (fun x => k x • B x) μ) :
    quadraticAction (∫ x, k x * r x ∂μ).toNNReal (∫ x, k x • B x ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (k x) * quadraticAction (r x).toNNReal (B x) ∂μ := by
  let w : α → ℝ≥0∞ := fun x => ENNReal.ofReal (k x)
  let ν := μ.withDensity w
  have hw : AEMeasurable w μ := hk.ennreal_ofReal
  have hwt : ∀ᵐ x ∂μ, w x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hr : Integrable r ν := by
    apply (integrable_withDensity_iff_integrable_smul₀' hw hwt).mpr
    exact hkr.congr (hkn.mono fun x hx => by
      simp only [w, ENNReal.toReal_ofReal hx, smul_eq_mul])
  have hB : Integrable B ν := by
    apply (integrable_withDensity_iff_integrable_smul₀' hw hwt).mpr
    exact hkB.congr (hkn.mono fun x hx => by
      simp only [w, ENNReal.toReal_ofReal hx])
  have hrnν : ∀ᵐ x ∂ν, 0 ≤ r x :=
    (withDensity_absolutelyContinuous μ w).ae_le hrn
  have hrint : (∫ x, r x ∂ν) = ∫ x, k x * r x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw hwt]
    exact integral_congr_ae (hkn.mono fun x hx => by
      simp only [w, ENNReal.toReal_ofReal hx, smul_eq_mul])
  have hBint : (∫ x, B x ∂ν) = ∫ x, k x • B x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw hwt]
    exact integral_congr_ae (hkn.mono fun x hx => by
      simp only [w, ENNReal.toReal_ofReal hx])
  have haction : (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (k x) * quadraticAction (r x).toNNReal (B x) ∂μ := by
    exact lintegral_withDensity_eq_lintegral_mul₀' hw
      (aemeasurable_quadraticAction hr.aestronglyMeasurable.aemeasurable.real_toNNReal
        hB.aestronglyMeasurable)
  simpa only [hrint, hBint, haction] using
    quadraticAction_integral_le_lintegral hr hrnν hB.aestronglyMeasurable

end WeightedIntegral

section Convolution

variable {X F : Type*}
variable [NormedAddCommGroup X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {μ : Measure X} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
variable {k r : X → ℝ} {B : X → F}

/-- The pointwise action bound for two genuine kernel convolutions. -/
theorem quadraticAction_convolution_le_of_existsAt (x : X)
    (hk : AEMeasurable k μ) (hkn : ∀ᵐ y ∂μ, 0 ≤ k y)
    (hrn : ∀ᵐ y ∂μ, 0 ≤ r y)
    (hkr : ConvolutionExistsAt k r x (ContinuousLinearMap.lsmul ℝ ℝ) μ)
    (hkB : ConvolutionExistsAt k B x (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    quadraticAction ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] r) x).toNNReal
      ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] B) x) ≤
      ∫⁻ y, ENNReal.ofReal (k y) *
        quadraticAction (r (x - y)).toNNReal (B (x - y)) ∂μ := by
  have hrn' : ∀ᵐ y ∂μ, 0 ≤ r (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hrn
  exact quadraticAction_weighted_integral_le_lintegral hk hkn hrn' hkr hkB

/-- A continuous nonnegative compact kernel gives actual convolutions of
locally integrable fields at every point, together with the action bound. -/
theorem convolution_exists_and_quadraticAction_le
    (hk : Continuous k) (hc : HasCompactSupport k) (hkn : ∀ x, 0 ≤ k x)
    (hr : LocallyIntegrable r μ) (hrn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : LocallyIntegrable B μ) :
    ConvolutionExists k r (ContinuousLinearMap.lsmul ℝ ℝ) μ ∧
      ConvolutionExists k B (ContinuousLinearMap.lsmul ℝ ℝ) μ ∧
      ∀ x, quadraticAction ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] r) x).toNNReal
        ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] B) x) ≤
          ∫⁻ y, ENNReal.ofReal (k y) *
            quadraticAction (r (x - y)).toNNReal (B (x - y)) ∂μ := by
  have hkr := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hr
  have hkB := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hB
  exact ⟨hkr, hkB, fun x => quadraticAction_convolution_le_of_existsAt x
    hk.measurable.aemeasurable (Eventually.of_forall hkn) hrn (hkr x) (hkB x)⟩

end Convolution

end SpaceTimeHWI.Analysis

end
