/-
Actual integrability of graph observables on original occupation measures.
-/
module

public import SpaceTimeHWI.Transport.CurrentStability
public import SpaceTimeHWI.Transport.KernelQuadraticIntegral
public import SpaceTimeHWI.Transport.WassersteinMoment
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Graph observables under the original laws

A measurable map with the actual target pushforward has an extended graph
moment equal to the source moment plus target moment. Quadratic growth then
bounds the full extended integral of an observable's norm.

For a jointly measurable family, this bound proves integrability on the
original measure-kernel composition product. The closed-interval curve
specialization derives its uniform source moment bound from compact W2
continuity. It assumes no integrated displacement bound. This makes later
Fubini and density-current identities genuine integrals, while retaining
infinite moments in the first, unconditional bound.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [NormedAddCommGroup F]

/-- An actual target pushforward bounds a graph observable's extended
norm integral by the literal source and target second moments. -/
theorem lintegral_eNorm_graph_observable_le
    (μ : ProbabilityMeasure X) (σ : ProbabilityMeasure Y)
    {H : X → Y} (hH : Measurable H) (hpush : (μ : Measure X).map H = σ)
    {φ : WithLp 2 (X × Y) → F} (hφ : StronglyMeasurable φ)
    {C : ℝ≥0} (hbound : ∀ j, ‖φ j‖ ≤ (C : ℝ) * (1 + ‖j‖ ^ 2)) :
    (∫⁻ x, ‖φ (WithLp.toLp 2 (x, H x))‖ₑ ∂(μ : Measure X)) ≤
      (C : ℝ≥0∞) * (1 + ((∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) +
        ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y))) := by
  let γ := μ.map (fun x => WithLp.toLp 2 (x, H x))
  have hg : Measurable (fun x => WithLp.toLp 2 (x, H x)) :=
    (WithLp.measurable_toLp 2 (X × Y)).comp (measurable_id.prodMk hH)
  have he : (∫⁻ x, ‖φ (WithLp.toLp 2 (x, H x))‖ₑ ∂(μ : Measure X)) =
      ∫⁻ j, ‖φ j‖ₑ ∂(γ : Measure (WithLp 2 (X × Y))) := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hφ.eNorm hg]
  have hm : (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂(γ : Measure (WithLp 2 (X × Y)))) =
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) +
        ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y) := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_two_moment_graph_map _ hH, hpush]
  rw [he, ← hm]
  exact lintegral_eNorm_le_quadratic_moment γ hbound

/-- Joint measurable maps with the actual fixed target law give genuinely
integrable graph observables on the original occupation measure. -/
theorem integrable_compProd_graph_observable
    {T : Type*} [MeasurableSpace T] (η : Measure T) [IsFiniteMeasure η]
    (κ : Kernel T X) [IsMarkovKernel κ] (σ : ProbabilityMeasure Y)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y)) < ⊤)
    {H : T × X → Y} (hH : StronglyMeasurable H)
    (hpush : ∀ t, (κ t).map (fun x => H (t, x)) = σ)
    {φ : T × WithLp 2 (X × Y) → F} (hφ : StronglyMeasurable φ)
    {C : ℝ≥0} (hbound : ∀ t j, ‖φ (t, j)‖ ≤ (C : ℝ) * (1 + ‖j‖ ^ 2))
    {M : ℝ≥0∞} (hMfin : M < ⊤)
    (hM : ∀ᵐ t ∂η, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κ t) ≤ M) :
    Integrable (fun p : T × X => φ (p.1, WithLp.toLp 2 (p.2, H p))) (η ⊗ₘ κ) := by
  have hm : StronglyMeasurable (fun p : T × X => φ (p.1, WithLp.toLp 2 (p.2, H p))) :=
    hφ.comp_measurable (measurable_fst.prodMk
      ((WithLp.measurable_toLp 2 (X × Y)).comp (measurable_snd.prodMk hH.measurable)))
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [Measure.lintegral_compProd hm.eNorm]
  let B : ℝ≥0∞ := (C : ℝ≥0∞) * (1 + (M +
    ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y)))
  have hBfin : B < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.add_lt_top.mpr ⟨hMfin, hσ2⟩⟩)
  apply lt_of_le_of_lt (lintegral_mono_ae ?_)
    (show (∫⁻ _ : T, B ∂η) < ⊤ from ?_)
  · filter_upwards [hM] with t ht
    have hHt : Measurable (fun x => H (t, x)) :=
      hH.measurable.comp (measurable_const.prodMk measurable_id)
    have hφt : StronglyMeasurable (fun j => φ (t, j)) :=
      hφ.comp_measurable (measurable_const.prodMk measurable_id)
    exact (lintegral_eNorm_graph_observable_le ⟨κ t, inferInstance⟩ σ
      hHt (hpush t) hφt (hbound t)).trans
        (mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add ht le_rfl)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top hBfin (measure_lt_top η univ)

/-- Compact W2-continuous source curves supply the moment bound for every
actual time-space graph observable. No integrated displacement moment is
assumed, and both source endpoints remain part of the curve hypotheses. -/
theorem integrable_graph_observable_on_probability_curve [CompleteSpace X]
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure X))
    (hν2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure X)) < ⊤)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0))
    (σ : ProbabilityMeasure Y)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y)) < ⊤)
    {H : ℝ × X → Y} (hH : StronglyMeasurable H)
    (hpush : ∀ t, (Kinetic.probabilityCurveKernel hab ν t).map (fun x => H (t, x)) = σ)
    {φ : ℝ × WithLp 2 (X × Y) → F} (hφ : StronglyMeasurable φ)
    {C : ℝ≥0} (hbound : ∀ t j, ‖φ (t, j)‖ ≤ (C : ℝ) * (1 + ‖j‖ ^ 2)) :
    Integrable (fun p : ℝ × X => φ (p.1, WithLp.toLp 2 (p.2, H p)))
      (Kinetic.occupationMeasure hab ν) := by
  obtain ⟨M, hMfin, hM⟩ := bounded_second_moments_of_wasserstein_continuity
    (fun t => ν t) hν2 hcont
  exact integrable_compProd_graph_observable (volume.restrict (Ioo a b))
    (Kinetic.probabilityCurveKernel hab ν) σ hσ2 hH hpush hφ hbound hMfin
      (Eventually.of_forall fun t => hM (projIcc a b hab t))

end SpaceTimeHWI.Transport
end
