/-
Concentration and first moments of actual regularized probability marginals.
-/
module

public import SpaceTimeHWI.Kinetic.SmoothedOccupation
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# First moments of actual positive product-kernel marginals

If the original probability curve is concentrated in a fixed closed ball,
spatial convolution with a kernel of radius `r` concentrates every smoothed
law in the ball whose radius is enlarged by `r`. This is proved directly
from the literal occupation-density formula, including singular input laws.

Positive mixing then gives its exact extended first-moment bound. A fixed
background with finite first moment supplies one finite upper bound depending
only on the original radius, spatial-kernel radius and background, independent
of the time buffers, selected time, time kernel and mixing weight. This is
the ordinary initial-moment input needed for compact characteristic-law
tightness; it does not construct a rough path law or close Lemma A.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology E] in
/-- A literal product-kernel marginal is concentrated in the original ball
enlarged by the spatial support radius. No absolute continuity of the input
law or pointwise support condition on its density is assumed. -/
theorem product_kernel_probability_closedBall_compl_eq_zero
    {c d R r t : ℝ} (hcd : c ≤ d)
    (ν : C(Icc c d, ProbabilityMeasure E)) (σ : Measure E)
    (hν : ∀ s : Icc c d, (ν s : Measure E) (Metric.closedBall 0 R)ᶜ = 0)
    {χ : ℝ → ℝ} {ψ : E → ℝ}
    (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    (ν' : ProbabilityMeasure E)
    (hlaw : (ν' : Measure E) = σ.withDensity (fun x => ENNReal.ofReal
      (∫ z, χ (t - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν))) :
    (ν' : Measure E) (Metric.closedBall 0 (R + r))ᶜ = 0 := by
  have hx : ∀ᵐ z ∂occupationMeasure hcd ν, z.2 ∈ Metric.closedBall 0 R := by
    apply Measure.ae_compProd_of_ae_ae
      (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)
    exact Eventually.of_forall fun s => ae_iff.mpr (hν (projIcc c d hcd s))
  have hzero (x : E) (hxb : x ∉ Metric.closedBall 0 (R + r)) :
      (∫ z, χ (t - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν) = 0 := by
    have hxb' : R + r < ‖x‖ :=
      lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hxb)
    have heq : (fun z : ℝ × E => χ (t - z.1) * ψ (x - z.2)) =ᵐ[
        occupationMeasure hcd ν] fun _ => 0 := by
      filter_upwards [hx] with z hz
      have hz' : ‖z.2‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      by_cases hψ : ψ (x - z.2) = 0
      · rw [hψ, mul_zero]
      · have hnorm : ‖x‖ ≤ R + r := calc
          ‖x‖ ≤ ‖x - z.2‖ + ‖z.2‖ := norm_le_norm_sub_add x z.2
          _ ≤ r + R := add_le_add (hψsupport _ hψ) hz'
          _ = R + r := add_comm _ _
        exact (not_lt_of_ge hnorm hxb').elim
    simpa only [integral_zero] using integral_congr_ae heq
  rw [hlaw, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
  apply setLIntegral_eq_zero Metric.isClosed_closedBall.measurableSet.compl
  intro x hx'
  change ENNReal.ofReal _ = 0
  rw [hzero x hx', ENNReal.ofReal_zero]

omit [SecondCountableTopology E] in
/-- Probability normalization and the actual convolution support imply a
finite extended first-moment bound at the selected time. The radius is
independent of the time kernel and of the occupation interval. -/
theorem lintegral_eNorm_product_kernel_probability_le
    {c d R r t : ℝ} (hcd : c ≤ d)
    (ν : C(Icc c d, ProbabilityMeasure E)) (σ : Measure E)
    (hν : ∀ s : Icc c d, (ν s : Measure E) (Metric.closedBall 0 R)ᶜ = 0)
    {χ : ℝ → ℝ} {ψ : E → ℝ}
    (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    (ν' : ProbabilityMeasure E)
    (hlaw : (ν' : Measure E) = σ.withDensity (fun x => ENNReal.ofReal
      (∫ z, χ (t - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν))) :
    (∫⁻ x, ‖x‖ₑ ∂(ν' : Measure E)) ≤ ENNReal.ofReal (R + r) := by
  have hconc := product_kernel_probability_closedBall_compl_eq_zero
    hcd ν σ hν hψsupport ν' hlaw
  have hae : ∀ᵐ x ∂(ν' : Measure E), x ∈ Metric.closedBall 0 (R + r) :=
    ae_iff.mpr hconc
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (R + r) ∂(ν' : Measure E) := by
      apply lintegral_mono_ae
      filter_upwards [hae] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    _ = ENNReal.ofReal (R + r) := by
      rw [lintegral_const, measure_univ, mul_one]

omit [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E] in
private theorem withDensity_ofReal_probability_mixture (σ : Measure E)
    {r p : E → ℝ} (hr : Measurable r) (hp : Measurable p)
    (hr0 : ∀ x, 0 ≤ r x) (hp0 : ∀ x, 0 ≤ p x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    σ.withDensity (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • σ.withDensity (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x)) := by
  have hδc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have heq : (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • (fun x => ENNReal.ofReal (p x)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg hδc (hr0 x)) (mul_nonneg hδ0 (hp0 x)),
      ENNReal.ofReal_mul hδc, ENNReal.ofReal_mul hδ0]
  have hm : Measurable (ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x))) := by
    change Measurable (fun x => ENNReal.ofReal (1 - δ) * ENNReal.ofReal (r x))
    exact measurable_const.mul hr.ennreal_ofReal
  rw [heq, withDensity_add_left hm,
    withDensity_smul _ hr.ennreal_ofReal, withDensity_smul _ hp.ennreal_ofReal]

/-- The literal positive product-kernel marginal has the weighted first-moment
bound and one finite coarser bound depending only on `R`, `r` and the fixed
background. Its genuine vector first moment is integrable. The selected
closed time may be either endpoint, and the bound is uniform in the buffers,
time kernel and mixing weight. The background moment is a property of the
chosen regularizer, not an additional hypothesis on a source kinetic path. -/
theorem positive_product_kernel_probability_first_moment
    {c a b d ε R r : ℝ} (hcd : c ≤ d) (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    (hν : ∀ s : Icc c d, (ν s : Measure E) (Metric.closedBall 0 R)ᶜ = 0)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ Function.support χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1)
    (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    {p : E → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hpmoment : Integrable (fun x : E => ‖x‖)
      (σ.withDensity (fun x => ENNReal.ofReal (p x))))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : Icc a b) (ν' : ProbabilityMeasure E) :
    let ρ := fun x => ∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2) ∂occupationMeasure hcd ν
    (ν' : Measure E) = σ.withDensity
      (fun x => ENNReal.ofReal ((1 - δ) * ρ x + δ * p x)) →
    let mP := ∫⁻ x, ‖x‖ₑ ∂σ.withDensity (fun x => ENNReal.ofReal (p x))
    let M := ENNReal.ofReal (R + r) + mP
    M ≠ ⊤ ∧
      (∫⁻ x, ‖x‖ₑ ∂(ν' : Measure E)) ≤
        ENNReal.ofReal (1 - δ) * ENNReal.ofReal (R + r) + ENNReal.ofReal δ * mP ∧
      (∫⁻ x, ‖x‖ₑ ∂(ν' : Measure E)) ≤ M ∧
      Integrable (fun x : E => x) (ν' : Measure E) := by
  intro ρ hν' mP M
  obtain ⟨ν₀, hν₀⟩ := exists_narrow_product_kernel_probability_curve
    hcd hca hbd ν σ hχ hcχ hχ0 hχmass hχsupport hψ hcψ hψ0 hψmass
  have hρ : Measurable ρ :=
    ((continuous_product_kernel_occupation (occupationMeasure hcd ν)
      hχ hcχ hψ hcψ).comp (continuous_const.prodMk continuous_id)).measurable
  have hρ0 (x : E) : 0 ≤ ρ x :=
    integral_nonneg fun z => mul_nonneg (hχ0 _) (hψ0 _)
  have hmix : (ν' : Measure E) =
      ENNReal.ofReal (1 - δ) • (ν₀ t : Measure E) +
        ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x)) := by
    rw [hν', hν₀ t]
    exact withDensity_ofReal_probability_mixture σ hρ hp hρ0 hp0 hδ0 hδ1
  have hbase := lintegral_eNorm_product_kernel_probability_le
    hcd ν σ hν hψsupport (ν₀ t) (hν₀ t)
  have hweighted : (∫⁻ x, ‖x‖ₑ ∂(ν' : Measure E)) ≤
      ENNReal.ofReal (1 - δ) * ENNReal.ofReal (R + r) + ENNReal.ofReal δ * mP := by
    rw [hmix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact add_le_add (mul_le_mul' le_rfl hbase) le_rfl
  have hα : ENNReal.ofReal (1 - δ) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (sub_le_self 1 hδ0)
  have hδ : ENNReal.ofReal δ ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδ1
  have hcoarse : (∫⁻ x, ‖x‖ₑ ∂(ν' : Measure E)) ≤ M :=
    hweighted.trans (by
      simpa only [one_mul] using
        add_le_add (mul_le_mul' hα (le_rfl : ENNReal.ofReal (R + r) ≤ _))
          (mul_le_mul' hδ (le_rfl : mP ≤ mP)))
  have hpfinite : mP < ⊤ := by
    have hf := (hasFiniteIntegral_iff_eNorm).mp hpmoment.hasFiniteIntegral
    simpa only [eNorm_norm] using hf
  have hM : M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hpfinite.ne⟩
  refine ⟨hM, hweighted, hcoarse, ?_⟩
  refine ⟨continuous_id.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_eNorm).mpr (lt_of_le_of_lt hcoarse (lt_top_iff_ne_top.mpr hM))

end SpaceTimeHWI.Kinetic

end
