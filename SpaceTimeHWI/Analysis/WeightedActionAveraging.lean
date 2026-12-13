/-
Global extended-action bounds for actual measure-preserving averages.
-/
module

public import SpaceTimeHWI.Analysis.WeightedActionJensen
public import SpaceTimeHWI.Analysis.MeasurePreservingAverage
public import SpaceTimeHWI.Analysis.GalileanConvolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Integrated action bounds under phase-space averaging

The actual density and current averages are formed only from integrable input
fields. A measure-preserving product map proves their joint integrability.
Jensen and Tonelli then bound the entire extended quadratic action, including
the infinite case. The Galilean specialization fixes the time coordinate.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

variable {P X F : Type*} [MeasurableSpace P] [MeasurableSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {μ : Measure X} [SFinite μ] {A : P → X → X} {r : X → ℝ} {B : X → F}

/-- Nonnegative kernels preserve a.e. nonnegativity of the actual density
average. The change of variables handles arbitrary a.e. representatives. -/
theorem ae_nonneg_weighted_average {ν : Measure P} [SFinite ν] {k : P → ℝ}
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hkn : ∀ᵐ p ∂ν, 0 ≤ k p) (hn : ∀ᵐ x ∂μ, 0 ≤ r x) :
    ∀ᵐ x ∂μ, 0 ≤ ∫ p, k p * r (A p x) ∂ν := by
  have hskew : MeasurePreserving (fun z : P × X ↦ (z.1, A z.1 z.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hA
      (Eventually.of_forall fun p ↦ (hmp p).map_eq)
  have hmap : QuasiMeasurePreserving (fun z : X × P ↦ A z.2 z.1) (μ.prod ν) μ :=
    Measure.quasiMeasurePreserving_snd.comp
      (hskew.comp Measure.measurePreserving_swap).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hmap.ae hn)] with x hx
  apply integral_nonneg_of_ae
  filter_upwards [hkn, hx] with p hp hpx
  exact mul_nonneg hp hpx

/-- Probability averaging through a measurable family of measure-preserving
maps decreases the actual integrated extended quadratic action. -/
theorem lintegral_action_probability_average_le
    {κ : Measure P} [IsProbabilityMeasure κ]
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hr : Integrable r μ) (hn : ∀ᵐ x ∂μ, 0 ≤ r x) (hB : Integrable B μ) :
    (∫⁻ x, quadraticAction (∫ p, r (A p x) ∂κ).toNNReal
      (∫ p, B (A p x) ∂κ) ∂μ) ≤
      ∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ := by
  have hskew : MeasurePreserving (fun z : P × X ↦ (z.1, A z.1 z.2))
      (κ.prod μ) (κ.prod μ) :=
    (MeasurePreserving.id κ).skew_product hA
      (Eventually.of_forall fun p ↦ (hmp p).map_eq)
  have hmap : MeasurePreserving (fun z : X × P ↦ A z.2 z.1) (μ.prod κ) μ :=
    measurePreserving_snd.comp (hskew.comp Measure.measurePreserving_swap)
  have hrA : Integrable (fun z : X × P ↦ r (A z.2 z.1)) (μ.prod κ) :=
    hmap.integrable_comp_of_integrable hr
  have hBA : Integrable (fun z : X × P ↦ B (A z.2 z.1)) (μ.prod κ) :=
    hmap.integrable_comp_of_integrable hB
  have hnA : ∀ᵐ x ∂μ, ∀ᵐ p ∂κ, 0 ≤ r (A p x) :=
    Measure.ae_ae_of_ae_prod (hmap.quasiMeasurePreserving.ae hn)
  have hQ : AEMeasurable (fun x ↦ quadraticAction (r x).toNNReal (B x)) μ :=
    aemeasurable_quadraticAction hr.aestronglyMeasurable.aemeasurable.real_toNNReal
      hB.aestronglyMeasurable
  calc
    (∫⁻ x, quadraticAction (∫ p, r (A p x) ∂κ).toNNReal
      (∫ p, B (A p x) ∂κ) ∂μ) ≤
        ∫⁻ x, ∫⁻ p, quadraticAction (r (A p x)).toNNReal (B (A p x)) ∂κ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hrA.prod_right_ae, hBA.prod_right_ae, hnA] with x hrx hBx hnx
      exact quadraticAction_integral_le_lintegral hrx hnx hBx.aestronglyMeasurable
    _ = ∫⁻ z : X × P, quadraticAction (r (A z.2 z.1)).toNNReal
        (B (A z.2 z.1)) ∂μ.prod κ :=
      (lintegral_prod _ (hQ.comp_quasiMeasurePreserving hmap.quasiMeasurePreserving)).symm
    _ = ∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ := hmap.lintegral_comp' hQ

/-- A normalized nonnegative kernel gives the same integrated action bound
for the literal weighted Bochner averages. -/
theorem lintegral_action_weighted_average_le {ν : Measure P} [SFinite ν]
    {k : P → ℝ} (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hkn : ∀ᵐ p ∂ν, 0 ≤ k p) (hmass : ∫ p, k p ∂ν = 1)
    (hr : Integrable r μ) (hn : ∀ᵐ x ∂μ, 0 ≤ r x) (hB : Integrable B μ) :
    (∫⁻ x, quadraticAction (∫ p, k p * r (A p x) ∂ν).toNNReal
      (∫ p, k p • B (A p x) ∂ν) ∂μ) ≤
      ∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ := by
  let w := fun p ↦ ENNReal.ofReal (k p)
  let κ := ν.withDensity w
  have hw : AEMeasurable w ν := hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hwt : ∀ᵐ p ∂ν, w p < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure κ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk hkn, hmass, ENNReal.ofReal_one]
  let := hprob
  have hrint (x : X) : (∫ p, r (A p x) ∂κ) = ∫ p, k p * r (A p x) ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw hwt]
    apply integral_congr_ae
    filter_upwards [hkn] with p hp
    simp only [w, ENNReal.toReal_ofReal hp, smul_eq_mul]
  have hBint (x : X) : (∫ p, B (A p x) ∂κ) = ∫ p, k p • B (A p x) ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw hwt]
    apply integral_congr_ae
    filter_upwards [hkn] with p hp
    simp only [w, ENNReal.toReal_ofReal hp]
  have h := lintegral_action_probability_average_le (κ := κ) hA hmp hr hn hB
  simpa only [hrint, hBint] using h

/-- Galilean smoothing of the uncorrected density and current decreases
the full time-phase action, with no averaging or extension in time. -/
theorem lintegral_action_galilean_convolution_le {d : ℕ}
    {ν : Measure ℝ} [SFinite ν]
    {k : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    {r : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    {B : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → F}
    (hk : Integrable k volume) (hkn : ∀ᵐ y ∂volume, 0 ≤ k y)
    (hmass : ∫ y, k y = 1)
    (hr : Integrable r (ν.prod volume)) (hn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    (hB : Integrable B (ν.prod volume)) :
    (∫⁻ z, quadraticAction
      (((fun y => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (z.1, w))) z.2).toNNReal
      (((fun y => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => B (z.1, w))) z.2) ∂ν.prod volume) ≤
      ∫⁻ z, quadraticAction (r z).toNNReal (B z) ∂ν.prod volume := by
  simpa only [galilean_convolution_eq_average, smul_eq_mul] using
    lintegral_action_weighted_average_le
      continuous_galileanTranslation.measurable (measurePreserving_galileanTranslation ν)
      hk hkn hmass hr hn hB

end SpaceTimeHWI.Analysis

end
