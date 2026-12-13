/-
Bounded continuous coefficients and actual L1 convergence.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Bounded coefficients under convergence in measure

A bounded continuous scalar coefficient may be evaluated on densities that
converge only in measure. Multiplication by an actual L1 field still gives
L1 convergence. The proof extracts an almost-everywhere convergent
subsequence only inside the sequential criterion and uses genuine dominated
integrals; it does not assume pointwise convergence of the full family.

The second theorem allows the L1 field to vary as well. These ordinary
providers support the smoothing limit of the local renormalization formula;
they do not assert that a particular source density or score converges.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology NNReal

namespace SpaceTimeHWI.Analysis

variable {X E ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated]

/-- Convergence in measure of scalar inputs suffices for the actual L1
convergence of a bounded continuous coefficient multiplying a fixed L1
field. No pointwise convergence of the full family is assumed. -/
theorem integral_norm_bounded_comp_difference_smul_tendsto
    {r : ι → X → ℝ} {r₀ : X → ℝ}
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (hr₀ : AEStronglyMeasurable r₀ μ)
    (hmeasure : TendstoInMeasure μ r l r₀)
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ≥0}
    (hC : ∀ s, ‖a s‖ ≤ C) {p : X → E} (hp : Integrable p μ) :
    Tendsto (fun i => ∫ x, ‖(a (r i x) - a (r₀ x)) • p x‖ ∂μ) l (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _hms, hlim⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖(a (r (ns (ms n)) x) - a (r₀ x)) • p x‖) μ :=
    (((ha.comp_aestronglyMeasurable (hr _)).sub
      (ha.comp_aestronglyMeasurable hr₀)).smul hp.aestronglyMeasurable).norm
  have hbound (n : ℕ) : ∀ᵐ x ∂μ,
      ‖‖(a (r (ns (ms n)) x) - a (r₀ x)) • p x‖‖ ≤
        (2 * (C : ℝ)) * ‖p x‖ := by
    filter_upwards with x
    have hsub : ‖a (r (ns (ms n)) x) - a (r₀ x)‖ ≤ 2 * (C : ℝ) := by
      have h₁ := norm_sub_le (a (r (ns (ms n)) x)) (a (r₀ x))
      have h₂ := hC (r (ns (ms n)) x)
      have h₃ := hC (r₀ x)
      linarith
    rw [norm_norm, norm_smul]
    exact mul_le_mul_of_nonneg_right hsub (norm_nonneg (p x))
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖(a (r (ns (ms n)) x) - a (r₀ x)) • p x‖) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa only [Function.comp_def, sub_self, zero_smul, norm_zero] using
      ((((ha.tendsto (r₀ x)).comp hx).sub
        (tendsto_const_nhds (x := a (r₀ x)))).smul
        (tendsto_const_nhds (x := p x))).norm
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence
      (fun x => (2 * (C : ℝ)) * ‖p x‖) hm
      (hp.norm.const_mul (2 * (C : ℝ))) hbound hpoint

/-- Bounded continuous coefficients preserve the actual L1 limit when their
scalar arguments converge only in measure. Every field and every displayed
norm integral is genuinely integrable. -/
theorem integral_norm_bounded_comp_smul_sub_tendsto
    {r : ι → X → ℝ} {r₀ : X → ℝ}
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (hr₀ : AEStronglyMeasurable r₀ μ)
    (hmeasure : TendstoInMeasure μ r l r₀)
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ≥0}
    (hC : ∀ s, ‖a s‖ ≤ C)
    {p : ι → X → E} {p₀ : X → E}
    (hp : ∀ i, Integrable (p i) μ) (hp₀ : Integrable p₀ μ)
    (hL1 : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖a (r i x) • p i x - a (r₀ x) • p₀ x‖ ∂μ)
      l (𝓝 0) := by
  have hcoeff := integral_norm_bounded_comp_difference_smul_tendsto
    hr hr₀ hmeasure ha hC hp₀
  have hupper : Tendsto (fun i =>
      (C : ℝ) * (∫ x, ‖p i x - p₀ x‖ ∂μ) +
        ∫ x, ‖(a (r i x) - a (r₀ x)) • p₀ x‖ ∂μ) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hL1.const_mul (C : ℝ)).add hcoeff
  have hi (i : ι) : Integrable (fun x => a (r i x) • p i x) μ :=
    (hp i).bdd_smul (C : ℝ) (ha.comp_aestronglyMeasurable (hr i))
      (Eventually.of_forall fun x => hC (r i x))
  have hi₀ : Integrable (fun x => a (r₀ x) • p₀ x) μ :=
    hp₀.bdd_smul (C : ℝ) (ha.comp_aestronglyMeasurable hr₀)
      (Eventually.of_forall fun x => hC (r₀ x))
  have hidiff (i : ι) : Integrable (fun x => (a (r i x) - a (r₀ x)) • p₀ x) μ := by
    have hir := hp₀.bdd_smul (C : ℝ) (ha.comp_aestronglyMeasurable (hr i))
      (Eventually.of_forall fun x => hC (r i x))
    refine (hir.sub hi₀).congr (Eventually.of_forall fun x => ?_)
    change a (r i x) • p₀ x - a (r₀ x) • p₀ x =
      (a (r i x) - a (r₀ x)) • p₀ x
    rw [sub_smul]
  apply squeeze_zero (fun i => integral_nonneg (fun x => norm_nonneg _)) _ hupper
  intro i
  calc
    (∫ x, ‖a (r i x) • p i x - a (r₀ x) • p₀ x‖ ∂μ) ≤
        ∫ x, (C : ℝ) * ‖p i x - p₀ x‖ +
          ‖(a (r i x) - a (r₀ x)) • p₀ x‖ ∂μ := by
      apply integral_mono ((hi i).sub hi₀).norm
        (((hp i).sub hp₀).norm.const_mul (C : ℝ) |>.add (hidiff i).norm)
      intro x
      change ‖a (r i x) • p i x - a (r₀ x) • p₀ x‖ ≤
        (C : ℝ) * ‖p i x - p₀ x‖ + ‖(a (r i x) - a (r₀ x)) • p₀ x‖
      have heq : a (r i x) • p i x - a (r₀ x) • p₀ x =
          a (r i x) • (p i x - p₀ x) + (a (r i x) - a (r₀ x)) • p₀ x := by
        module
      rw [heq]
      have hb : ‖a (r i x) • (p i x - p₀ x)‖ ≤ (C : ℝ) * ‖p i x - p₀ x‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC (r i x)) (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add hb le_rfl)
    _ = _ := by
      change (∫ x, (C : ℝ) * ‖(p i - p₀) x‖ +
        ‖(a (r i x) - a (r₀ x)) • p₀ x‖ ∂μ) = _
      rw [integral_add (((hp i).sub hp₀).norm.const_mul (C : ℝ)) (hidiff i).norm,
        integral_const_mul]
      rfl

/-- The same limit needs genuine integrability only eventually along the
filter. The conclusion explicitly includes that integrable tail, so an
initial infinite-action part is not silently treated as an L1 family. -/
theorem integral_norm_bounded_comp_smul_sub_tendsto_of_eventually_integrable
    {r : ι → X → ℝ} {r₀ : X → ℝ}
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (hr₀ : AEStronglyMeasurable r₀ μ)
    (hmeasure : TendstoInMeasure μ r l r₀)
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ≥0}
    (hC : ∀ s, ‖a s‖ ≤ C)
    {p : ι → X → E} {p₀ : X → E}
    (hp : ∀ᶠ i in l, Integrable (p i) μ) (hp₀ : Integrable p₀ μ)
    (hL1 : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0)) :
    (∀ᶠ i in l, Integrable (fun x => a (r i x) • p i x) μ) ∧
    Tendsto (fun i => ∫ x, ‖a (r i x) • p i x - a (r₀ x) • p₀ x‖ ∂μ)
      l (𝓝 0) := by
  classical
  let p' : ι → X → E := fun i => if Integrable (p i) μ then p i else p₀
  have hp' (i : ι) : Integrable (p' i) μ := by
    by_cases hi : Integrable (p i) μ
    · simpa only [p', ite_eq_left hi] using hi
    · simpa only [p', ite_eq_right hi] using hp₀
  have hL1' : Tendsto (fun i => ∫ x, ‖p' i x - p₀ x‖ ∂μ) l (𝓝 0) := by
    apply hL1.congr'
    filter_upwards [hp] with i hi
    simp only [p', ite_eq_left hi]
  have hout := integral_norm_bounded_comp_smul_sub_tendsto hr hr₀ hmeasure ha hC hp' hp₀ hL1'
  constructor
  · filter_upwards [hp] with i hi
    exact hi.bdd_smul (C : ℝ) (ha.comp_aestronglyMeasurable (hr i))
      (Eventually.of_forall fun x => hC (r i x))
  · apply hout.congr'
    filter_upwards [hp] with i hi
    simp only [p', ite_eq_left hi]

end SpaceTimeHWI.Analysis

end
