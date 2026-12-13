/-
Literal square-root density weighting from actual density-law integrals.
-/
module

public import SpaceTimeHWI.Analysis.WeightedActionConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Density-law integrals and weighted strong convergence

These ordinary providers derive actual square-root-weighted L2 membership
and norm identities from genuine integrability under a real density law.
They then apply the proved weighted-field criterion to actual action and
compact-test pairing limits. The density functions need only be measurable
almost everywhere; their nonnegativity is also an almost-everywhere property.

No infinite extended action is converted to a default real value. Genuine
integrability is proved before every real-action/norm identity is used.
The source transport construction and its convergence remain separate
obligations supplied by the consumer of this general measure theorem.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace SpaceTimeHWI.Analysis

section DensityIdentity

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

/-- A genuine square-integrable field under a real density law gives the
literal square-root-weighted L2 field, with exact equality of real actions. -/
theorem memLp_sqrt_density_smul_and_integral
    {r : X → ℝ} (hr : AEMeasurable r μ) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    {ξ : X → F} (hξ : AEStronglyMeasurable ξ μ)
    (hi : Integrable (fun x => ‖ξ x‖ ^ 2) (μ.withDensity (fun x => ENNReal.ofReal (r x)))) :
    MemLp (fun x => Real.sqrt (r x) • ξ x) 2 μ ∧
      (∫ x, ‖Real.sqrt (r x) • ξ x‖ ^ 2 ∂μ) =
        ∫ x, ‖ξ x‖ ^ 2 ∂μ.withDensity (fun x => ENNReal.ofReal (r x)) := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (r x) • ξ x) μ :=
    hr.sqrt.aestronglyMeasurable.smul hξ
  have hn : (fun x => ‖Real.sqrt (r x) • ξ x‖ ^ 2) =ᵐ[μ]
      fun x => (ENNReal.ofReal (r x)).toReal • ‖ξ x‖ ^ 2 := by
    filter_upwards [hr0] with x hx
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hx, ENNReal.toReal_ofReal hx, smul_eq_mul]
  have hiq : Integrable (fun x => ‖Real.sqrt (r x) • ξ x‖ ^ 2) μ :=
    ((integrable_withDensity_iff_integrable_smul₀' hr.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp hi).congr hn.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hiq, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae hn

/-- The extended L2 norm is the square root of the actual finite real
action under the density law. Finiteness comes from genuine integrability. -/
theorem eLpNorm_sqrt_density_smul_eq
    {r : X → ℝ} (hr : AEMeasurable r μ) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    {ξ : X → F} (hξ : AEStronglyMeasurable ξ μ)
    (hi : Integrable (fun x => ‖ξ x‖ ^ 2) (μ.withDensity (fun x => ENNReal.ofReal (r x)))) :
    eLpNorm (fun x => Real.sqrt (r x) • ξ x) 2 μ =
      (ENNReal.ofReal (∫ x, ‖ξ x‖ ^ 2 ∂μ.withDensity (fun x => ENNReal.ofReal (r x)))) ^
        (1 / 2 : ℝ) := by
  have hq := memLp_sqrt_density_smul_and_integral hr hr0 hξ hi
  have hiq := (memLp_two_iff_integrable_sq_norm hq.1.aestronglyMeasurable).mp hq.1
  rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hq.1.aestronglyMeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hiq
      (Eventually.of_forall fun x => sq_nonneg _), hq.2]

end DensityIdentity

section StrongConvergence

variable {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] {μ : Measure X} [SFinite μ]

/-- Actual density-law action and compact-test pairing limits imply
strong convergence of the literal square-root-weighted fields. This uses
the weighted-fields theorem after deriving all of its norm/zero-set inputs. -/
theorem weighted_displacements_of_density_law_integral_limits
    {rs : ℕ → X → ℝ} {r : X → ℝ} {ξs : ℕ → X → F} {ξ : X → F}
    (hrs : ∀ n, Integrable (rs n) μ) (hr : Integrable r μ)
    (hrs0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ rs n x) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hrconv : Tendsto (fun n => (hrs n).toL1 (rs n)) atTop (𝓝 (hr.toL1 r)))
    (hξs : ∀ n, AEStronglyMeasurable (ξs n) μ) (hξ : AEStronglyMeasurable ξ μ)
    (his : ∀ n, Integrable (fun x => ‖ξs n x‖ ^ 2)
      (μ.withDensity (fun x => ENNReal.ofReal (rs n x))))
    (hi : Integrable (fun x => ‖ξ x‖ ^ 2) (μ.withDensity (fun x => ENNReal.ofReal (r x))))
    (ha : Tendsto (fun n => ∫ x, ‖ξs n x‖ ^ 2
      ∂μ.withDensity (fun x => ENNReal.ofReal (rs n x))) atTop
      (𝓝 (∫ x, ‖ξ x‖ ^ 2 ∂μ.withDensity (fun x => ENNReal.ofReal (r x)))))
    (hd : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x • ξs n x
        ∂μ.withDensity (fun x => ENNReal.ofReal (rs n x))) atTop
        (𝓝 (∫ x, ψ x • ξ x ∂μ.withDensity (fun x => ENNReal.ofReal (r x))))) :
    (∀ n, MemLp (fun x => Real.sqrt (rs n x) • ξs n x) 2 μ) ∧
      MemLp (fun x => Real.sqrt (r x) • ξ x) 2 μ ∧
      Tendsto (fun n => eLpNorm
        (fun x => Real.sqrt (rs n x) • ξs n x - Real.sqrt (r x) • ξ x) 2 μ)
        atTop (𝓝 0) := by
  let q (n : ℕ) : X → F := fun x => Real.sqrt (rs n x) • ξs n x
  let q₀ : X → F := fun x => Real.sqrt (r x) • ξ x
  have hqs (n : ℕ) : MemLp (q n) 2 μ :=
    (memLp_sqrt_density_smul_and_integral (hrs n).aemeasurable (hrs0 n) (hξs n) (his n)).1
  have hq : MemLp q₀ 2 μ :=
    (memLp_sqrt_density_smul_and_integral hr.aemeasurable hr0 hξ hi).1
  have hnorm : Tendsto (fun n => eLpNorm (q n) 2 μ) atTop (𝓝 (eLpNorm q₀ 2 μ)) := by
    have hp : Continuous (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    have ht := (hp.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp ha)
    change Tendsto (fun n => eLpNorm (fun x => Real.sqrt (rs n x) • ξs n x) 2 μ) atTop
      (𝓝 (eLpNorm (fun x => Real.sqrt (r x) • ξ x) 2 μ))
    rw [eLpNorm_sqrt_density_smul_eq hr.aemeasurable hr0 hξ hi]
    exact ht.congr' (Eventually.of_forall fun n =>
      (eLpNorm_sqrt_density_smul_eq (hrs n).aemeasurable (hrs0 n) (hξs n) (his n)).symm)
  have heq (f : X → ℝ) (hf : AEMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
      (v : X → F) (ψ : X → ℝ) :
      (∫ x, ψ x • (Real.sqrt (f x) • (Real.sqrt (f x) • v x)) ∂μ) =
        ∫ x, ψ x • v x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hf0] with x hx
    simp only [ENNReal.toReal_ofReal hx, smul_smul, Real.mul_self_sqrt hx]
    rw [mul_comm]
  have hdist (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      Tendsto (fun n => ∫ x, ψ x • (Real.sqrt (rs n x) • q n x) ∂μ) atTop
        (𝓝 (∫ x, ψ x • (Real.sqrt (r x) • q₀ x) ∂μ)) := by
    change Tendsto (fun n => ∫ x, ψ x • (Real.sqrt (rs n x) •
      (Real.sqrt (rs n x) • ξs n x)) ∂μ) atTop
      (𝓝 (∫ x, ψ x • (Real.sqrt (r x) • (Real.sqrt (r x) • ξ x)) ∂μ))
    rw [heq r hr.aemeasurable hr0 ξ ψ]
    exact (hd ψ hψ hc).congr' (Eventually.of_forall fun n =>
      (heq (rs n) (hrs n).aemeasurable (hrs0 n) (ξs n) ψ).symm)
  have hz : ∀ᵐ x ∂μ, r x = 0 → q₀ x = 0 := by
    filter_upwards with x
    intro hx
    simp only [q₀, hx, Real.sqrt_zero, zero_smul]
  have htheorem := eLpNorm_sub_tendsto_zero_of_weighted_distributional_tendsto
    (μ := μ) (Ω := univ) (r := rs) (s := r) (q := q) (q₀ := q₀)
  simp only [Measure.restrict_univ] at htheorem
  have ht := htheorem isOpen_univ hrs hr hrs0 hr0 (by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm,
      Measure.restrict_univ] using tendsto_iff_norm_sub_tendsto_zero.mp hrconv) hq hz hnorm
    (fun ψ hψ hc _hinside => hdist ψ hψ hc)
  refine ⟨hqs, hq, ?_⟩
  simpa only [Pi.sub_def, q, q₀] using ht

end StrongConvergence
end SpaceTimeHWI.Analysis
end
