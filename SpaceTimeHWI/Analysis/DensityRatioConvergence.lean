/-
Actual L1 density-ratio and renormalized trace estimates.
-/
module

public import SpaceTimeHWI.Analysis.BoundedCoefficient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

/-!
# L1 limits of density ratios and bounded traces

For a positive reference density, dividing by it exactly cancels the
change of measure in the L1 norm. Lipschitz renormalizations therefore
preserve actual trace convergence without requiring a global lower bound
on the reference density. A nonzero value of the renormalization at zero
is handled using the finite reference measure.

On a local region where the reciprocal reference density is bounded, the
original Lebesgue L1 limit also yields convergence of the density ratios
in measure. These ordinary estimates supply the trace, Hamiltonian, and
coefficient limits in local renormalization; no PDE or smoothing limit is
assumed to follow from these scalar estimates alone.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal Topology

namespace SpaceTimeHWI.Analysis

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}

/-- A positive reference density cancels exactly in the genuine L1 norm
of the density ratio. No global lower or upper bound on it is needed. -/
theorem integrable_density_ratio_and_integral_norm
    {w r : X → ℝ} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    (hr : Integrable r μ) :
    Integrable (fun x => r x / w x) (μ.withDensity (fun x => ENNReal.ofReal (w x))) ∧
    (∫ x, ‖r x / w x‖ ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, ‖r x‖ ∂μ := by
  have hcancel : (fun x => r x) =ᵐ[μ]
      fun x => (ENNReal.ofReal (w x)).toReal • (r x / w x) := by
    filter_upwards [hw0] with x hx
    rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]
    exact (mul_div_cancel₀ (r x) hx.ne').symm.trans (by ring)
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    exact hr.congr hcancel
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hw0] with x hx
    rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul, norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos hx]
    exact mul_div_cancel₀ _ hx.ne'

/-- A Lipschitz renormalization of the actual density ratio is integrable
under the finite reference measure, even when its value at zero is nonzero. -/
theorem integrable_lipschitz_density_ratio
    {w r : X → ℝ} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    [IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (w x)))]
    (hr : Integrable r μ) {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β) :
    Integrable (fun x => β (r x / w x))
      (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  have hg := (integrable_density_ratio_and_integral_norm hw hw0 hr).1
  apply ((hg.norm.const_mul (K : ℝ)).add (integrable_const ‖β 0‖)).mono'
    (hβ.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  filter_upwards with x
  calc
    ‖β (r x / w x)‖ ≤ ‖β (r x / w x) - β 0‖ + ‖β 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (K : ℝ) * ‖r x / w x‖ + ‖β 0‖ := by
      exact add_le_add (by simpa only [sub_zero] using hβ.norm_sub_le (r x / w x) 0) le_rfl

/-- The actual reference-weighted renormalized test difference is bounded
by the original unweighted L1 density difference. All trace integrals are
genuine, including a renormalization with nonzero value at vacuum. -/
theorem integral_norm_lipschitz_density_ratio_test_sub_le
    {w r s : X → ℝ} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    [IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (w x)))]
    (hr : Integrable r μ) (hs : Integrable s μ)
    {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β)
    {ψ : X → ℝ}
    (hψ : AEStronglyMeasurable ψ (μ.withDensity (fun x => ENNReal.ofReal (w x))))
    {C : ℝ≥0} (hC : ∀ᵐ x ∂μ.withDensity (fun x => ENNReal.ofReal (w x)), ‖ψ x‖ ≤ C) :
    Integrable (fun x => ψ x * β (r x / w x))
      (μ.withDensity (fun x => ENNReal.ofReal (w x))) ∧
    Integrable (fun x => ψ x * β (s x / w x))
      (μ.withDensity (fun x => ENNReal.ofReal (w x))) ∧
    (∫ x, ‖ψ x * β (r x / w x) - ψ x * β (s x / w x)‖
      ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) ≤
        ((C : ℝ) * K) * ∫ x, ‖r x - s x‖ ∂μ := by
  have hir := (integrable_lipschitz_density_ratio hw hw0 hr hβ).bdd_mul hψ hC
  have his := (integrable_lipschitz_density_ratio hw hw0 hs hβ).bdd_mul hψ hC
  have hd := integrable_density_ratio_and_integral_norm hw hw0 (hr.sub hs)
  refine ⟨hir, his, ?_⟩
  calc
    _ ≤ ∫ x, ((C : ℝ) * K) * ‖(r x - s x) / w x‖
        ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
      apply integral_mono_ae (hir.sub his).norm (hd.1.norm.const_mul ((C : ℝ) * K))
      filter_upwards [hC] with x hx
      change ‖ψ x * β (r x / w x) - ψ x * β (s x / w x)‖ ≤
        (C : ℝ) * K * ‖(r x - s x) / w x‖
      rw [← mul_sub, norm_mul]
      have hb := hβ.norm_sub_le (r x / w x) (s x / w x)
      rw [← sub_div] at hb
      exact (mul_le_mul hx hb (norm_nonneg _) C.coe_nonneg).trans_eq (mul_assoc _ _ _).symm
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact hd.2

/-- Genuine L1 density convergence gives the full L1 renormalized-test
limit under a positive finite reference density. -/
theorem tendsto_integral_norm_lipschitz_density_ratio_test
    {w : X → ℝ} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x)
    [IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (w x)))]
    {r : ι → X → ℝ} {s : X → ℝ}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hlim : Tendsto (fun i => ∫ x, ‖r i x - s x‖ ∂μ) l (𝓝 0))
    {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β)
    {ψ : X → ℝ}
    (hψ : AEStronglyMeasurable ψ (μ.withDensity (fun x => ENNReal.ofReal (w x))))
    {C : ℝ≥0} (hC : ∀ᵐ x ∂μ.withDensity (fun x => ENNReal.ofReal (w x)), ‖ψ x‖ ≤ C) :
    (∀ i, Integrable (fun x => ψ x * β (r i x / w x))
      (μ.withDensity (fun x => ENNReal.ofReal (w x)))) ∧
    Integrable (fun x => ψ x * β (s x / w x))
      (μ.withDensity (fun x => ENNReal.ofReal (w x))) ∧
    Tendsto (fun i => ∫ x, ‖ψ x * β (r i x / w x) - ψ x * β (s x / w x)‖
      ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) l (𝓝 0) := by
  refine ⟨fun i => (integral_norm_lipschitz_density_ratio_test_sub_le
    hw hw0 (hr i) hs hβ hψ hC).1,
    (integrable_lipschitz_density_ratio hw hw0 hs hβ).bdd_mul hψ hC, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i => (integral_norm_lipschitz_density_ratio_test_sub_le
      hw hw0 (hr i) hs hβ hψ hC).2.2)
  simpa only [mul_zero] using hlim.const_mul ((C : ℝ) * K)

/-- A locally bounded reciprocal reference density transfers a genuine L1
density limit to an actual L1 ratio limit and convergence in measure.
No finite-measure or almost-everywhere-convergence premise is required. -/
theorem integrable_div_and_tendstoInMeasure_of_l1
    {w : X → ℝ} (hw : AEMeasurable w μ) {C : ℝ≥0}
    (hC : ∀ᵐ x ∂μ, ‖(w x)⁻¹‖ ≤ C)
    {r : ι → X → ℝ} {s : X → ℝ}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hlim : Tendsto (fun i => ∫ x, ‖r i x - s x‖ ∂μ) l (𝓝 0)) :
    (∀ i, Integrable (fun x => r i x / w x) μ) ∧
    Integrable (fun x => s x / w x) μ ∧
    Tendsto (fun i => ∫ x, ‖r i x / w x - s x / w x‖ ∂μ) l (𝓝 0) ∧
    TendstoInMeasure μ (fun i x => r i x / w x) l (fun x => s x / w x) := by
  have hi (f : X → ℝ) (hf : Integrable f μ) : Integrable (fun x => f x / w x) μ := by
    have hb : Integrable (fun x => (w x)⁻¹ * f x) μ :=
      hf.bdd_mul hw.inv.aestronglyMeasurable hC
    exact hb.congr (Eventually.of_forall fun x => by
      change (w x)⁻¹ * f x = f x / w x
      rw [div_eq_mul_inv, mul_comm])
  have hratio : Tendsto (fun i => ∫ x, ‖r i x / w x - s x / w x‖ ∂μ) l (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (by simpa only [mul_zero] using hlim.const_mul (C : ℝ))
    intro i
    calc
      _ ≤ ∫ x, (C : ℝ) * ‖r i x - s x‖ ∂μ := by
        apply integral_mono_ae ((hi _ (hr i)).sub (hi _ hs)).norm ((hr i).sub hs |>.norm.const_mul (C : ℝ))
        filter_upwards [hC] with x hx
        change ‖r i x / w x - s x / w x‖ ≤ (C : ℝ) * ‖r i x - s x‖
        rw [← sub_div, div_eq_mul_inv, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  refine ⟨fun i => hi _ (hr i), hi _ hs, hratio, ?_⟩
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have heq (i : ι) : eLpNorm ((fun x => r i x / w x) - fun x => s x / w x) 1 μ =
      ENNReal.ofReal (∫ x, ‖r i x / w x - s x / w x‖ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hi _ (hr i)).sub (hi _ hs)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hi _ (hr i)).sub (hi _ hs))]
    rfl
  simpa only [heq, Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hratio

end SpaceTimeHWI.Analysis

end
