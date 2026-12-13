/-
Energy saturation and strong convergence of weighted L2 fields.
-/
module

public import SpaceTimeHWI.Analysis.WeightedField
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Strong convergence of weighted fields

These ordinary analytic theorems complete the weak-limit identification and
energy-saturation argument for genuine L2 fields. The final theorem constructs
weak subsequences and obtains strong convergence from distributional convergence
of the density-weighted fields and convergence of squared norms. The separate
quotient/action interface is needed to instantiate it with the precise data of
Lemma A.2 in Li--Lu, arXiv:2611.04831v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

section Saturation

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If the target agrees with a field wherever it is nonzero, and the field
has no larger squared norm, equality in L2 follows. -/
theorem lp_eq_of_zero_or_eq_of_norm_sq_le {b q : Lp F 2 μ}
    (hp : ∀ᵐ x ∂μ, q x = 0 ∨ b x = q x)
    (hn : ‖b‖ ^ 2 ≤ ‖q‖ ^ 2) : b = q := by
  have hi : ⟪b, q⟫_ℝ = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq q, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rcases hx with hzero | heq
    · simp only [hzero, inner_zero_right]
    · rw [heq]
  have hle : ‖b - q‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hi]
    linarith only [hn]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

/-- A weighted equality identifies the whole L2 field once the target vanishes
on the zero-weight set and its squared norm bounds that of the field. The
vanishing of the field on the zero-weight set is a consequence. -/
theorem lp_eq_of_smul_eq_of_norm_sq_le {a : α → ℝ} {b q : Lp F 2 μ}
    (hp : ∀ᵐ x ∂μ, a x • b x = a x • q x)
    (hz : ∀ᵐ x ∂μ, a x = 0 → q x = 0)
    (hn : ‖b‖ ^ 2 ≤ ‖q‖ ^ 2) : b = q := by
  apply lp_eq_of_zero_or_eq_of_norm_sq_le ?_ hn
  filter_upwards [hp, hz] with x hx hxzero
  by_cases ha : a x = 0
  · exact Or.inl (hxzero ha)
  · exact Or.inr ((smul_right_inj ha).mp hx)

end Saturation

section Convergence

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [TopologicalSpace.SeparableSpace F]
variable {μ : Measure X} [SFinite μ] {Ω : Set X}

/-- Convergence of density-weighted fields in distributions and convergence of
their squared L2 norms imply strong L2 convergence. The target field vanishes
where the limiting density is zero; no weak-convergence or weak-limit
identification premise is required. -/
theorem tendsto_of_weighted_distributional_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ}
    {q : ℕ → Lp F 2 (μ.restrict Ω)} {q₀ : Lp F 2 (μ.restrict Ω)}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hzero : ∀ᵐ x ∂μ.restrict Ω, s x = 0 → q₀ x = 0)
    (hnormsq : Tendsto (fun n => ‖q n‖ ^ 2) atTop (𝓝 (‖q₀‖ ^ 2)))
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r n x) • q n x) ∂μ.restrict Ω) atTop
        (𝓝 (∫ x, φ x • (Real.sqrt (s x) • q₀ x) ∂μ.restrict Ω))) :
    Tendsto q atTop (𝓝 q₀) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hnorm : Tendsto (fun n => ‖q n‖) atTop (𝓝 ‖q₀‖) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hnormsq.sqrt
  obtain ⟨c, hc⟩ := hnorm.bddAbove_range
  have hq : ∀ n, ‖q n‖ ≤ c := fun n => hc (Set.mem_range_self n)
  have hprod : Integrable (fun x => Real.sqrt (s x) • q₀ x) (μ.restrict Ω) :=
    memLp_one_iff_integrable.mp ((memLp_sqrt_of_integrable hs hsn).smul (Lp.memLp q₀))
  have hqzero : ∀ᵐ x ∂μ.restrict Ω, Real.sqrt (s x) = 0 → q₀ x = 0 := by
    filter_upwards [hsn, hzero] with x hx hz
    exact fun h => hz ((Real.sqrt_eq_zero hx).mp h)
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨b, φ, hφ, -, hweak⟩ := exists_subseq_inner_tendsto_of_norm_bounded
    (fun n => q (ns n)) c (fun n => hq (ns n))
  have hindices : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hid : ∀ᵐ x ∂μ.restrict Ω, Real.sqrt (s x) • b x = Real.sqrt (s x) • q₀ x :=
    ae_sqrt_smul_eq_of_distributional_tendsto hΩ
      (fun n => hr (ns (φ n))) hs (fun n => hrn (ns (φ n))) hsn
      (hrconv.comp hindices) (fun n => hq (ns (φ n))) hweak hprod
      (fun ψ hψ hsupp hinside => (hdist ψ hψ hsupp hinside).comp hindices)
  have hinner : Tendsto (fun n => ⟪q (ns (φ n)), b⟫_ℝ) atTop (𝓝 (‖b‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using hweak b
  have hbound : ‖b‖ ^ 2 ≤ ‖q₀‖ ^ 2 :=
    norm_sq_le_of_tendsto_norm_sq_and_inner (hnormsq.comp hindices) hinner
  have hb : b = q₀ := lp_eq_of_smul_eq_of_norm_sq_le hid hqzero hbound
  refine ⟨φ, tendsto_of_tendsto_norm_sq_and_inner (hnormsq.comp hindices) ?_⟩
  simpa only [hb, real_inner_self_eq_norm_sq] using hweak q₀

end Convergence

end SpaceTimeHWI.Analysis

end
