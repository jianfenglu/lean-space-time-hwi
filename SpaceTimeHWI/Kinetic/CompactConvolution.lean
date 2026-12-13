/-
Compact convolution from actual occupation-measure concentration.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import Mathlib.Analysis.Convolution

/-!
# Compact support from singular input laws

A current integrated against a measure concentrated on a compact set has a
compact convolution with a compact kernel. The proof replaces the input current
by its compact indicator only inside its actual measure integral, so it imposes
no pointwise drift restriction off a singular support. Actual compact marginal
concentration gives compact occupation concentration, including a singleton time
interval. A stationary background adds no spatial current, preserving compact
support of the literal quotient drift.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal ContDiff Convolution

namespace SpaceTimeHWI.Kinetic

/-- Compact concentration of the actual input measure and a compact kernel
force a compact convolution, even when the original measure is singular.
There is no pointwise support assumption on the input current. -/
theorem hasCompactSupport_measure_convolution_of_compact_concentration
    {X F G H : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (η : Measure X) {K : Set X} (hK : IsCompact K) (hη : η Kᶜ = 0)
    (L : F →L[ℝ] G →L[ℝ] H) (J : X → F) {k : X → G}
    (hk : HasCompactSupport k) : HasCompactSupport (J ⋆[L, η] k) := by
  have hc : HasCompactSupport (K.indicator J) :=
    HasCompactSupport.intro hK (fun x hx => indicator_of_notMem hx _)
  have hae : ∀ᵐ x ∂η, x ∈ K := ae_iff.mpr hη
  have heq : J ⋆[L, η] k = (K.indicator J) ⋆[L, η] k := by
    funext x
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    rw [indicator_of_mem hy]
  rw [heq]
  exact HasCompactSupport.convolution L hc hk

section Occupation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed compact set containing every closed-time law gives actual compact
concentration of the occupation measure, including a singleton time interval. -/
theorem occupationMeasure_compact_concentration
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    {K : Set E} (hK : IsCompact K) (hν : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0) :
    occupationMeasure hab ν (Icc a b ×ˢ K)ᶜ = 0 := by
  apply ae_iff.mp
  have hx : ∀ᵐ z ∂occupationMeasure hab ν, z.2 ∈ K := by
    apply Measure.ae_compProd_of_ae_ae (hK.measurableSet.preimage measurable_snd)
    exact Eventually.of_forall fun t => ae_iff.mpr (hν (projIcc a b hab t))
  filter_upwards [ae_mem_time_interval_occupationMeasure hab ν, hx] with z ht hz
  exact ⟨⟨ht.1.le, ht.2.le⟩, hz⟩

/-- Smoothing a compactly concentrated actual curve gives a compact full
current. Values of the drift off the actual occupation support are irrelevant. -/
theorem hasCompactSupport_occupation_current_convolution
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E)) {K : Set E} (hK : IsCompact K)
    (hν : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0)
    (B : ℝ × E → E) {k : ℝ × E → ℝ} (hk : HasCompactSupport k) :
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    HasCompactSupport ((fun z => ((1 : ℝ), B z)) ⋆[L, occupationMeasure hab ν] k) := by
  intro L
  exact hasCompactSupport_measure_convolution_of_compact_concentration
    (occupationMeasure hab ν) (isCompact_Icc.prod hK)
    (occupationMeasure_compact_concentration hab ν hK hν) L _ hk

omit [MeasurableSpace E] [BorelSpace E] in
/-- Adding a stationary positive background contributes no spatial current.
The resulting literal quotient therefore keeps the compact support supplied
by the original smoothed full current. -/
theorem hasCompactSupport_background_quotient_current [NormedSpace ℝ E]
    {J : ℝ × E → ℝ × E} (hJ : HasCompactSupport J) (p : E → ℝ) (δ : ℝ) :
    let J' : ℝ × E → ℝ × E := fun z => (1 - δ) • J z + δ • (p z.2, (0 : E))
    HasCompactSupport (fun z => ((J' z).1)⁻¹ • (J' z).2) := by
  intro J'
  apply hJ.mono'
  intro z hz
  by_contra hn
  have hzero : J z = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hz
  change ((J' z).1)⁻¹ • (J' z).2 = 0
  have hsp : (J' z).2 = 0 := by
    change ((1 - δ) • J z + δ • (p z.2, (0 : E))).2 = 0
    rw [hzero]
    change (1 - δ) • (0 : E) + δ • (0 : E) = 0
    simp
  rw [hsp, smul_zero]

end Occupation
end SpaceTimeHWI.Kinetic
