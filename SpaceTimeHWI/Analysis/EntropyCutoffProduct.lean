module

public import SpaceTimeHWI.Analysis.EntropyTruncationCoefficient
public import SpaceTimeHWI.Analysis.L2ProductConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy coefficients against genuine mixed L1 fields

These are ordinary providers for the final limit in Proposition A.1 of
arXiv:2611.04831v2. They retain vacuum and extended entropy. The kinetic
truncated identities remain a separate obligation and are not asserted here.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open SpaceTimeHWI.Analysis
open scoped Topology RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

/-- Actual entropy-cutoff coefficients can be removed in L1 against an
integrable field which vanishes on the density vacuum. -/
theorem integrable_and_tendsto_l1_entropy_cutoff_product
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {q J : X → ℝ}
    (hq : AEMeasurable q μ) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) (hJ : Integrable J μ)
    (hzero : ∀ᵐ x ∂μ, q x = 0 → J x = 0) :
    (∀ n : ℕ, Integrable (fun x => entropyCutoff n (q x) * J x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x, ‖entropyCutoff n (q x) * J x - J x‖ ∂μ)
        atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun x => entropyCutoff n (q x) * J x) μ := by
    apply hJ.bdd_mul (c := (1 : ℝ))
      ((entropyCutoff_contDiff n).continuous.measurable.comp_aemeasurable hq).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (entropyCutoff_nonneg n (q x))] using entropyCutoff_le_one n (q x)
  refine ⟨hi, ?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := (atTop : Filter ℕ))
    (F := fun n x => ‖entropyCutoff n (q x) * J x - J x‖) (f := fun _ => (0 : ℝ))
    (fun x => ‖J x‖)
    (Eventually.of_forall fun n => ((hi n).sub hJ).norm.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    hJ.norm ?_
  · simpa only [integral_zero] using ht
  · rw [show entropyCutoff n (q x) * J x - J x =
        (entropyCutoff n (q x) - 1) * J x by ring, norm_norm, norm_mul]
    have hfactor : ‖entropyCutoff n (q x) - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [entropyCutoff_nonneg n (q x), entropyCutoff_le_one n (q x)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor (norm_nonneg (J x))
  · filter_upwards [hq0, hzero] with x hx hz
    by_cases hqzero : q x = 0
    · simpa only [hz hqzero, mul_zero, sub_zero, norm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hp : 0 < q x := lt_of_le_of_ne hx (Ne.symm hqzero)
      simpa only [one_mul, sub_self, norm_zero] using
        (((entropyCutoff_tendsto_one hp).mul_const (J x)).sub (tendsto_const_nhds (x := J x))).norm

/-- Actual L2 normalized currents supply both the integrable mixed majorant
and its vacuum compatibility. The entropy coefficients may then be removed. -/
theorem tendsto_l1_entropy_cutoff_normalized_inner
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {r : X → ℝ} {B S : X → H}
    (hr : AEMeasurable r μ) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : MemLp (fun x => (Real.sqrt (r x))⁻¹ • B x) 2 μ)
    (hS : MemLp (fun x => (Real.sqrt (r x))⁻¹ • S x) 2 μ) :
    let J : X → ℝ := fun x =>
      inner ℝ ((Real.sqrt (r x))⁻¹ • B x) ((Real.sqrt (r x))⁻¹ • S x)
    Integrable J μ ∧
      (∀ n : ℕ, Integrable (fun x => entropyCutoff n (r x) * J x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x, ‖entropyCutoff n (r x) * J x - J x‖ ∂μ)
        atTop (𝓝 0) := by
  intro J
  have hi : Integrable J μ := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hB hS)
  refine ⟨hi, integrable_and_tendsto_l1_entropy_cutoff_product hr hr0 hi ?_⟩
  exact Eventually.of_forall fun x hx => by simp [J, hx]


/-- The source Gibbs ratio may differ from the Lebesgue density used to
normalize the two fields. Strict positivity of the reference weight connects
the two vacuum sets, so the actual ratio coefficients still disappear in L1. -/
theorem tendsto_l1_entropy_cutoff_density_ratio_inner
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {r w : X → ℝ} {B S : X → H}
    (hr : AEMeasurable r μ) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    (hB : MemLp (fun x => (Real.sqrt (r x))⁻¹ • B x) 2 μ)
    (hS : MemLp (fun x => (Real.sqrt (r x))⁻¹ • S x) 2 μ) :
    let J : X → ℝ := fun x =>
      inner ℝ ((Real.sqrt (r x))⁻¹ • B x) ((Real.sqrt (r x))⁻¹ • S x)
    Integrable J μ ∧
      (∀ n : ℕ, Integrable (fun x => entropyCutoff n (r x / w x) * J x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x, ‖entropyCutoff n (r x / w x) * J x - J x‖ ∂μ)
        atTop (𝓝 0) := by
  intro J
  have hi : Integrable J μ := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hB hS)
  refine ⟨hi, integrable_and_tendsto_l1_entropy_cutoff_product (hr.div hw) ?_ hi ?_⟩
  · filter_upwards [hr0, hw0] with x hx hwx
    exact div_nonneg hx hwx.le
  · filter_upwards [hw0] with x hwx
    intro hx
    have hz : r x = 0 := (div_eq_zero_iff).mp hx |>.resolve_right hwx.ne'
    simp only [J, hz, Real.sqrt_zero, inv_zero, zero_smul, inner_zero_left]

end SpaceTimeHWI.Analysis
