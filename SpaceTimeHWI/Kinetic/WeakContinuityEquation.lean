/-
Actual occupation measures of narrowly continuous probability curves.
-/
module

public import SpaceTimeHWI.Analysis.WeakDivergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compact-interval probability curves and their weak equation

The curve is continuous in Mathlib's narrow topology on actual probability
measures. Its Markov kernel is constructed from narrow continuity, not assumed
as additional data. The constant endpoint extension only provides a kernel on
the whole real line; the occupation measure uses exactly `(a,b)`.

The continuity equation below is the spacetime distributional equation. No
endpoint integral identity or superposition law is part of its definition.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ProbabilityTheory Topology Distributions ENNReal

namespace SpaceTimeHWI.Kinetic

section ProbabilityCurves

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Narrow continuity gives genuine measurability into the Giry measure space.
This follows from open-set Portmanteau and the Borel pi-system. -/
theorem measurable_toMeasure_of_continuous {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {ν : α → ProbabilityMeasure X} (hν : Continuous ν) :
    Measurable (fun t => (ν t : Measure X)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro t
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν.continuousAt hs

/-- The actual curve law at the clamped time. The extension agrees with the
given compact-interval curve at every time in that interval. -/
@[expose] noncomputable def probabilityCurveKernel {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) : Kernel ℝ X where
  toFun t := (ν (projIcc a b hab t) : Measure X)
  measurable' := measurable_toMeasure_of_continuous
    (ν.continuous.comp continuous_projIcc)

instance probabilityCurveKernel_isMarkov {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    IsMarkovKernel (probabilityCurveKernel hab ν) where
  isProbabilityMeasure t := inferInstanceAs
    (IsProbabilityMeasure (ν (projIcc a b hab t) : Measure X))

/-- At every source time, including both endpoints, the kernel is exactly the
original probability law. -/
theorem probabilityCurveKernel_of_mem {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {t : ℝ} (ht : t ∈ Icc a b) :
    probabilityCurveKernel hab ν t = (ν ⟨t, ht⟩ : Measure X) := by
  change (ν (projIcc a b hab t) : Measure X) = _
  rw [projIcc_of_mem hab ht]

/-- The literal time-space occupation measure of the actual probability curve. -/
@[expose] noncomputable def occupationMeasure {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) : Measure (ℝ × X) :=
  (volume.restrict (Ioo a b)) ⊗ₘ probabilityCurveKernel hab ν

instance occupationMeasure_isFinite {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) : IsFiniteMeasure (occupationMeasure hab ν) := by
  unfold occupationMeasure
  infer_instance

/-- Total occupation mass is the length of the time interval. -/
theorem occupationMeasure_univ {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    occupationMeasure hab ν univ = ENNReal.ofReal (b - a) := by
  rw [occupationMeasure, Measure.compProd_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ioo]

/-- The time marginal is the exact restricted Lebesgue measure. -/
theorem occupationMeasure_fst {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    (occupationMeasure hab ν).fst = volume.restrict (Ioo a b) := by
  exact Measure.fst_compProd _ _

/-- The occupation measure is concentrated on the open time interval used in
the source spacetime equation. -/
theorem ae_mem_time_interval_occupationMeasure {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    ∀ᵐ z ∂occupationMeasure hab ν, z.1 ∈ Ioo a b := by
  exact Measure.ae_compProd_of_ae_fst (probabilityCurveKernel hab ν)
    measurableSet_Ioo (ae_restrict_mem measurableSet_Ioo)

/-- Restriction to the source spacetime strip leaves the occupation measure
unchanged. Endpoint masses are absent from time integration. -/
theorem occupationMeasure_restrict_time_interval {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    (occupationMeasure hab ν).restrict (Ioo a b ×ˢ (univ : Set X)) =
      occupationMeasure hab ν := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
  exact ⟨hz, mem_univ _⟩

/-- Tonelli's formula for the actual occupation measure, with no finiteness
assumption on the nonnegative observable. -/
theorem lintegral_occupationMeasure {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {f : ℝ × X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂occupationMeasure hab ν =
      ∫⁻ t in Ioo a b, ∫⁻ x, f (t, x) ∂probabilityCurveKernel hab ν t := by
  exact Measure.lintegral_compProd hf

/-- Fubini's formula is used only for an observable whose integrability has
already been proved. -/
theorem integral_occupationMeasure {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × X → F}
    (hf : Integrable f (occupationMeasure hab ν)) :
    ∫ z, f z ∂occupationMeasure hab ν =
      ∫ t in Ioo a b, ∫ x, f (t, x) ∂probabilityCurveKernel hab ν t := by
  exact Measure.integral_compProd hf

end ProbabilityCurves

section WeakEquation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The literal continuity equation for the given time-space measure and drift.
The time current is one; the spatial current is the actual drift. -/
@[expose] def HasWeakContinuityEquation (Ω : Opens (ℝ × X))
    (η : Measure (ℝ × X)) (b : ℝ × X → X) : Prop :=
  Analysis.HasWeakDivergenceZero Ω η (fun z => (1, b z))

omit [BorelSpace X] in
/-- Changing the drift on a null set does not change the weak equation. -/
theorem HasWeakContinuityEquation.congr_ae {Ω : Opens (ℝ × X)}
    {η : Measure (ℝ × X)} {b b' : ℝ × X → X}
    (h : HasWeakContinuityEquation Ω η b) (hb : b =ᵐ[η.restrict Ω] b') :
    HasWeakContinuityEquation Ω η b' := by
  apply Analysis.HasWeakDivergenceZero.congr_ae h
  filter_upwards [hb] with z hz
  rw [hz]

/-- Compact-test pairings of the continuity equation are integrable. -/
theorem HasWeakContinuityEquation.test_integrable {Ω : Opens (ℝ × X)}
    {η : Measure (ℝ × X)} {b : ℝ × X → X}
    (h : HasWeakContinuityEquation Ω η b) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun z => fderiv ℝ φ z (1, b z)) Ω η :=
  Analysis.HasWeakDivergenceZero.test_integrable h φ

/-- A weak drift has a genuine Borel representative on its open domain.
No additional global measurability or integrability is assumed. -/
theorem HasWeakContinuityEquation.exists_measurable_representative
    [SecondCountableTopology X] {Ω : Opens (ℝ × X)}
    {η : Measure (ℝ × X)} {b : ℝ × X → X}
    (h : HasWeakContinuityEquation Ω η b) :
    ∃ b' : ℝ × X → X, Measurable b' ∧ b =ᵐ[η.restrict Ω] b' ∧
      HasWeakContinuityEquation Ω η b' := by
  have hb : AEStronglyMeasurable b (η.restrict Ω) := h.1.aestronglyMeasurable.snd
  exact ⟨hb.mk b, hb.measurable_mk, hb.ae_eq_mk, h.congr_ae hb.ae_eq_mk⟩

/-- Literal density-current form of the measure continuity equation. The
density assumptions are local to the open source domain and allow vacuum. -/
theorem hasWeakContinuityEquation_withDensity_ofReal_iff [LocallyCompactSpace X]
    {Ω : Opens (ℝ × X)} {μ : Measure (ℝ × X)} {r : ℝ × X → ℝ} {b : ℝ × X → X}
    (hr : AEMeasurable r (μ.restrict Ω)) (hr0 : ∀ᵐ z ∂μ.restrict Ω, 0 ≤ r z) :
    HasWeakContinuityEquation Ω (μ.withDensity (fun z => ENNReal.ofReal (r z))) b ↔
      Analysis.HasWeakDivergenceZero Ω μ (fun z => (r z, r z • b z)) := by
  simpa only [HasWeakContinuityEquation, Prod.smul_mk, smul_eq_mul, mul_one] using
    (Analysis.hasWeakDivergenceZero_withDensity_ofReal_iff (J := fun z => (1, b z)) hr hr0)

end WeakEquation

end SpaceTimeHWI.Kinetic

end
