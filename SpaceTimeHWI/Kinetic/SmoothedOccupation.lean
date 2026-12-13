/-
Normalized product-kernel smoothing of actual occupation measures.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
import SpaceTimeHWI.Analysis.MeasurePreservingAverage
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Probability normalization for measure-based spacetime smoothing

The integration measure can be singular. Compact continuous kernels give
genuine product integrability and continuous densities. For the occupation
measure of an actual probability curve, a buffered time kernel preserves
unit spatial mass at every closed target time. Bounded continuous pairings
then construct a narrowly continuous curve of actual probability measures.

This module proves normalization and narrow continuity. It makes no claim
about a weak equation, a positive density, or a characteristic law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

private instance realVolume_isNegInvariant : (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun x : ℝ => -x) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem integrable_time_kernel_finite_measure
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (t : ℝ) :
    Integrable (fun z : ℝ × E => χ (t - z.1)) η := by
  obtain ⟨C, hC⟩ := hcχ.exists_bound_of_continuous hχ
  apply (integrable_const C).mono'
    (hχ.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
  exact Eventually.of_forall fun z => hC (t - z.1)

/-- The shifted product kernel is genuinely integrable under a finite input
measure and a translation-invariant spatial measure. -/
theorem integrable_product_kernel_occupation
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {ψ : E → ℝ} (hψ : Integrable ψ σ) (t : ℝ) :
    Integrable (fun q : (ℝ × E) × E => χ (t - q.1.1) * ψ (q.2 - q.1.2)) (η.prod σ) := by
  have hA : Measurable (fun q : (ℝ × E) × E => q.2 - q.1.2) :=
    (continuous_snd.sub continuous_fst.snd).measurable
  exact Analysis.integrable_smul_measurePreserving_integrand hA
    (fun z : ℝ × E => measurePreserving_sub_right σ z.2)
    (integrable_time_kernel_finite_measure η hχ hcχ t) hψ

/-- A finite input measure and compact continuous kernels give a jointly
continuous smoothed density, including for singular input measures. -/
theorem continuous_product_kernel_occupation
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Continuous (fun p : ℝ × E => ∫ z, χ (p.1 - z.1) * ψ (p.2 - z.2) ∂η) := by
  obtain ⟨C, hC⟩ := hcχ.exists_bound_of_continuous hχ
  obtain ⟨D, hD⟩ := hcψ.exists_bound_of_continuous hψ
  have hC0 : 0 ≤ C := (norm_nonneg (χ 0)).trans (hC 0)
  apply continuous_of_dominated
    (bound := fun _ : ℝ × E => C * D)
  · intro p
    exact ((hχ.comp (continuous_const.sub continuous_fst)).mul
      (hψ.comp (continuous_const.sub continuous_snd))).aestronglyMeasurable
  · intro p
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) hC0
  · exact integrable_const _
  · filter_upwards with z
    exact (hχ.comp (continuous_fst.sub continuous_const)).mul
      (hψ.comp (continuous_snd.sub continuous_const))

/-- Fubini and spatial translation invariance give the exact spatial mass
of the product-kernel average. -/
theorem integral_product_kernel_occupation
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {ψ : E → ℝ} (hψ : Integrable ψ σ) (t : ℝ) :
    Integrable (fun x : E => ∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) σ ∧
      (∫ x, ∫ z, χ (t - z.1) * ψ (x - z.2) ∂η ∂σ) =
        (∫ z, χ (t - z.1) ∂η) * ∫ x, ψ x ∂σ := by
  have hi := integrable_product_kernel_occupation η σ hχ hcχ hψ t
  refine ⟨hi.integral_prod_right, ?_⟩
  calc
    _ = ∫ z, ∫ x, χ (t - z.1) * ψ (x - z.2) ∂σ ∂η := (integral_integral_swap hi).symm
    _ = _ := by
      simp only [integral_const_mul, integral_sub_right_eq_self, integral_mul_const]

/-- The actual occupation time marginal makes every buffered closed-time
spatial slice integrable with mass one. -/
theorem normalized_product_kernel_occupation
    {c a b d ε : ℝ} (hcd : c ≤ d) (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχmass : ∫ s, χ s = 1) (hχsupport : ∀ s ∈ Function.support χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : Integrable ψ σ) (hψmass : ∫ x, ψ x ∂σ = 1)
    (t : Icc a b) :
    Integrable (fun x : E => ∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2)
      ∂occupationMeasure hcd ν) σ ∧
      (∫ x, ∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν ∂σ) = 1 := by
  have hi := integral_product_kernel_occupation (occupationMeasure hcd ν) σ hχ hcχ hψ t
  refine ⟨hi.1, ?_⟩
  rw [hi.2, hψmass, mul_one, integral_occupationMeasure hcd ν
    (integrable_time_kernel_finite_measure (occupationMeasure hcd ν) hχ hcχ t)]
  simp only [integral_const, probReal_univ, one_smul]
  calc
    (∫ s in Ioo c d, χ ((t : ℝ) - s)) = ∫ s, χ ((t : ℝ) - s) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      by_contra hn
      have hnorm := abs_le.mp (hχsupport ((t : ℝ) - s) hn)
      exact hs ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    _ = ∫ s, χ s := integral_sub_left_eq_self χ volume t
    _ = 1 := hχmass

/-- Every bounded continuous spatial observable has a continuous pairing
with the actual product-kernel density. -/
theorem continuous_pairing_product_kernel_occupation
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψi : Integrable ψ σ) (f : E →ᵇ ℝ) :
    Continuous (fun t : ℝ => ∫ x, (∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) * f x ∂σ) := by
  let g : ℝ × E → ℝ := fun z => ∫ x, ψ (x - z.2) * f x ∂σ
  have hg : StronglyMeasurable g :=
    (((hψ.comp (continuous_snd.sub continuous_fst.snd)).mul
      (f.continuous.comp continuous_snd)).stronglyMeasurable).integral_prod_right'
  let D : ℝ := (∫ x, ‖ψ x‖ ∂σ) * ‖f‖
  have hgb (z : ℝ × E) : ‖g z‖ ≤ D := by
    have hi : Integrable (fun x => ψ (x - z.2) * f x) σ :=
      (hψi.comp_sub_right z.2).mul_bdd f.continuous.aestronglyMeasurable
        (Eventually.of_forall f.norm_coe_le_norm)
    calc
      ‖g z‖ ≤ ∫ x, ‖ψ (x - z.2) * f x‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖ψ (x - z.2)‖ * ‖f‖ ∂σ := by
        apply integral_mono hi.norm ((hψi.comp_sub_right z.2).norm.mul_const ‖f‖)
        intro x
        change ‖ψ (x - z.2) * f x‖ ≤ ‖ψ (x - z.2)‖ * ‖f‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)
      _ = D := by
        rw [integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (fun x => ‖ψ x‖) z.2
  have heq (t : ℝ) :
      (∫ x, (∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) * f x ∂σ) =
        ∫ z, χ (t - z.1) * g z ∂η := by
    have hi := (integrable_product_kernel_occupation η σ hχ hcχ hψi t).mul_bdd
      (f.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun q : (ℝ × E) × E => f.norm_coe_le_norm q.2)
    calc
      _ = ∫ x, ∫ z, χ (t - z.1) * ψ (x - z.2) * f x ∂η ∂σ := by
        simp only [integral_mul_const]
      _ = ∫ z, ∫ x, χ (t - z.1) * ψ (x - z.2) * f x ∂σ ∂η :=
        (integral_integral_swap hi).symm
      _ = _ := by simp only [g, mul_assoc, integral_const_mul]
  have hfun : (fun t : ℝ => ∫ x, (∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) * f x ∂σ) =
      fun t => ∫ z, χ (t - z.1) * g z ∂η := funext heq
  rw [hfun]
  obtain ⟨C, hC⟩ := hcχ.exists_bound_of_continuous hχ
  have hC0 : 0 ≤ C := (norm_nonneg (χ 0)).trans (hC 0)
  apply continuous_of_dominated (bound := fun _ : ℝ × E => C * D)
  · intro t
    exact (hχ.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · intro t
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul (hC _) (hgb z) (norm_nonneg _) hC0
  · exact integrable_const _
  · filter_upwards with z
    exact (hχ.comp (continuous_id.sub continuous_const)).mul continuous_const

/-- Nonnegative normalized product kernels construct an actual narrowly
continuous probability curve with the exact density at every closed time. -/
theorem exists_narrow_product_kernel_probability_curve
    {c a b d ε : ℝ} (hcd : c ≤ d) (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ Function.support χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1) :
    ∃ ν' : C(Icc a b, ProbabilityMeasure E),
      ∀ t : Icc a b, (ν' t : Measure E) = σ.withDensity
        (fun x => ENNReal.ofReal
          (∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν)) := by
  let R : ℝ × E → ℝ := fun p =>
    ∫ z, χ (p.1 - z.1) * ψ (p.2 - z.2) ∂occupationMeasure hcd ν
  have hR : Continuous R := continuous_product_kernel_occupation
    (occupationMeasure hcd ν) hχ hcχ hψ hcψ
  have hR0 (p : ℝ × E) : 0 ≤ R p :=
    integral_nonneg fun z => mul_nonneg (hχ0 _) (hψ0 _)
  have hψi : Integrable ψ σ := integrable_of_integral_eq_one hψmass
  have hnorm (t : Icc a b) : Integrable (fun x => R (t, x)) σ ∧
      (∫ x, R (t, x) ∂σ) = 1 :=
    normalized_product_kernel_occupation hcd hca hbd ν σ hχ hcχ hχmass hχsupport
      hψi hψmass t
  have hp (t : Icc a b) : IsProbabilityMeasure
      (σ.withDensity (fun x => ENNReal.ofReal (R (t, x)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hnorm t).1
        (Eventually.of_forall fun x => hR0 (t, x)), (hnorm t).2, ENNReal.ofReal_one]
  let ν' : Icc a b → ProbabilityMeasure E := fun t =>
    ⟨σ.withDensity (fun x => ENNReal.ofReal (R (t, x))), hp t⟩
  have hν' : Continuous ν' := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    have hc : Continuous (fun t : Icc a b =>
        ∫ x, (∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν) * f x ∂σ) :=
      (continuous_pairing_product_kernel_occupation
        (occupationMeasure hcd ν) σ hχ hcχ hψ hψi f).comp continuous_subtype_val
    have heq (t : Icc a b) : (∫ x, f x ∂(ν' t : Measure E)) =
        ∫ x, R (t, x) * f x ∂σ := by
      change (∫ x, f x ∂σ.withDensity (fun x => ENNReal.ofReal (R (t, x)))) = _
      have hRm : Measurable (fun x : E => ENNReal.ofReal (R ((t : ℝ), x))) :=
        (hR.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hRm
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (ENNReal.ofReal (R ((t : ℝ), x))).toReal • f x =
          R ((t : ℝ), x) * f x
        rw [ENNReal.toReal_ofReal (hR0 (t, x)), smul_eq_mul]
    convert hc using 1
    funext t
    exact heq t
  exact ⟨⟨ν', hν'⟩, fun _ => rfl⟩

end SpaceTimeHWI.Kinetic
end
