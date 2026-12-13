/-
Compact sets of actual continuous paths and a quantitative tightness criterion.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Compact path sets and actual measure tightness

The first ordinary provider proves compactness from literal pointwise
radius and common-modulus bounds on continuous paths. The second applies
Markov's inequality to actual nonnegative observables whose sublevels
are almost surely contained in common compact sets. Neither theorem
assumes tightness or constructs a trajectory law.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

/-- A fixed range radius and a common modulus vanishing at zero define a
compact set of actual continuous paths into a proper normed space. -/
theorem isCompact_continuousMap_radius_modulus
    {I E : Type*} [PseudoMetricSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [ProperSpace E]
    (R : ℝ) {ω : ℝ → ℝ} (hω : ContinuousAt ω 0) (hzero : ω 0 = 0) :
    IsCompact {γ : C(I, E) | (∀ t, ‖γ t‖ ≤ R) ∧
      ∀ s t, dist (γ s) (γ t) ≤ ω (dist s t)} := by
  let S : Set (BoundedContinuousFunction I E) := {γ | (∀ t, ‖γ t‖ ≤ R) ∧
    ∀ s t, dist (γ s) (γ t) ≤ ω (dist s t)}
  have hclosed : IsClosed S := by
    change IsClosed ({γ : BoundedContinuousFunction I E | ∀ t, ‖γ t‖ ≤ R} ∩
      {γ | ∀ s t, dist (γ s) (γ t) ≤ ω (dist s t)})
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t).norm continuous_const
    · simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  have hequi : Equicontinuous ((↑) : S → I → E) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_of_continuity_modulus ω
      (by simpa only [hzero] using hω.tendsto)
    intro s t γ
    exact γ.property.2 s t
  have hcompact : IsCompact S :=
    BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) S hclosed
      (fun γ t hγ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hγ.1 t)
      hequi
  let e := ContinuousMap.isometryEquivBoundedOfCompact I E
  have heq : e.symm '' S = {γ : C(I, E) | (∀ t, ‖γ t‖ ≤ R) ∧
      ∀ s t, dist (γ s) (γ t) ≤ ω (dist s t)} := by
    ext γ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hγ
      exact ⟨e γ, hγ, e.symm_apply_apply γ⟩
  rw [← heq]
  exact hcompact.image e.symm.continuous

/-- A uniform finite bound for actual nonnegative observables yields
uniform tightness when every finite sublevel is almost surely contained
in a common compact set. The observables may vary with the measures. -/
theorem isTightMeasureSet_of_uniform_lintegral_compact_sublevels
    {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ι → Measure X) {F : ι → X → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (F i) (μ i)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbound : ∀ i, (∫⁻ x, F i x ∂μ i) ≤ M)
    (hcompact : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧
      ∀ i, ∀ᵐ x ∂μ i, F i x ≤ n → x ∈ K) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  obtain ⟨n, hn, hsmall⟩ := ENNReal.exists_nat_pos_inv_mul_lt hM hε.ne'
  obtain ⟨K, hK, hsub⟩ := hcompact n
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  calc
    μ i Kᶜ ≤ μ i {x | (n : ℝ≥0∞) ≤ F i x} := by
      apply measure_mono_ae
      filter_upwards [hsub i] with x hx
      intro hxK
      exact (lt_of_not_ge (fun hle => hxK (hx hle))).le
    _ ≤ (∫⁻ x, F i x ∂μ i) / n :=
      meas_ge_le_lintegral_div (hF i) (by simp [← ENNReal.coe_natCast, hn.ne'])
        (by simp)
    _ = (n : ℝ≥0∞)⁻¹ * (∫⁻ x, F i x ∂μ i) := ENNReal.div_eq_inv_mul
    _ ≤ (n : ℝ≥0∞)⁻¹ * M := by
      simpa only [mul_comm] using mul_le_mul_left (hbound i) (n : ℝ≥0∞)⁻¹
    _ ≤ ε := hsmall.le

end SpaceTimeHWI.Analysis

end
