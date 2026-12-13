/-
Actual L1 convergence of normalized convolution approximate identities.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Strong L1 approximation by actual convolutions

The convolution is the ordinary Bochner integral of the kernel against a
translated representative. Its L1 error is bounded by averaging the L1
translation errors. Fubini identifies those actual integrals before strong
translation continuity is used. No replacement averaging operator is used
as the conclusion.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

variable {d : ℕ} {F : Type*}
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "X" => EuclideanSpace ℝ (Fin d)

/-- The integral of the norm of the error of a normalized convolution is
bounded by the integral of the L1 translation errors. -/
theorem integral_norm_convolution_sub_le
    {k : X → ℝ} {f : X → F} (hk : Integrable k) (hf : Integrable f)
    (hmass : ∫ y, k y = 1) :
    (∫ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x - f x‖) ≤
      ∫ y, ‖k y‖ * (∫ x, ‖f (x - y) - f x‖) := by
  let G : X × X → F := fun p => k p.2 • f (p.1 - p.2)
  let H : X × X → F := fun p => k p.2 • f p.1
  let K : X × X → F := G - H
  have hG : Integrable G ((volume : Measure X).prod volume) :=
    hk.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hH : Integrable H ((volume : Measure X).prod volume) := by
    simpa [H, Function.comp_def] using (hk.smul_prod hf).swap
  have hK : Integrable K ((volume : Measure X).prod volume) := hG.sub hH
  have herror : (∫ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x - f x‖) =
      ∫ x, ‖∫ y, K (x, y)‖ := by
    calc
      _ = ∫ x, ‖(∫ y, G (x, y)) - ∫ y, H (x, y)‖ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [G, H, convolution_lsmul, integral_smul_const, hmass, one_smul]
      _ = _ := (integral_fn_integral_sub norm hG hH).symm
  rw [herror]
  calc
    (∫ x, ‖∫ y, K (x, y)‖) ≤ ∫ x, ∫ y, ‖K (x, y)‖ := by
      exact integral_mono hK.integral_prod_left.norm hK.integral_norm_prod_left
        (fun x => norm_integral_le_integral_norm (fun y => K (x, y)))
    _ = ∫ y, ∫ x, ‖K (x, y)‖ := integral_integral_swap hK.norm
    _ = ∫ y, ‖k y‖ * (∫ x, ‖f (x - y) - f x‖) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [K, G, H, Pi.sub_apply, ← smul_sub, norm_smul, integral_const_mul]

/-- A bound on translation errors over the kernel support bounds the actual
L1 convolution error. -/
theorem norm_toL1_convolution_sub_le
    {k : X → ℝ} {f : X → F} (hk : Integrable k volume) (hf : Integrable f volume)
    (hkn : ∀ x, 0 ≤ k x) (hmass : ∫ y, k y = 1) {a : ℝ}
    (herror : ∀ y ∈ Function.support k, (∫ x, ‖f (x - y) - f x‖) ≤ a) :
    ‖(hk.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf).toL1
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) - hf.toL1 f‖ ≤ a := by
  rw [← Integrable.toL1_sub _ _ _ hf, L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply]
  calc
    (∫ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x - f x‖) ≤
        ∫ y, ‖k y‖ * (∫ x, ‖f (x - y) - f x‖) :=
      integral_norm_convolution_sub_le hk hf hmass
    _ ≤ ∫ y, k y * a := by
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _)
          (integral_nonneg fun x => norm_nonneg _)) (hk.mul_const a)
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (hkn y)]
      by_cases hy : k y = 0
      · simp only [hy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (herror y hy) (hkn y)
    _ = a := by rw [integral_mul_const, hmass, one_mul]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Strong continuity of translations, expressed by the raw integral of the
norm difference of actual integrable representatives. -/
theorem tendsto_integral_norm_sub_translate_zero {f : X → F} (hf : Integrable f) :
    Tendsto (fun y : X => ∫ x, ‖f (x - y) - f x‖) (𝓝 0) (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let u : Lp F 1 (volume : Measure X) := hf.toL1 f
  have hcont : Continuous (fun y : X => DomAddAct.mk (-y) +ᵥ u) :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hconv : Tendsto (fun y : X => DomAddAct.mk (-y) +ᵥ u) (𝓝 0) (𝓝 u) := by
    simpa only [neg_zero, DomAddAct.mk_zero, zero_vadd] using hcont.tendsto 0
  have heq (y : X) :
      ‖(DomAddAct.mk (-y) +ᵥ u) - u‖ = ∫ x, ‖f (x - y) - f x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    have hshift : (fun x : X => u (x - y)) =ᵐ[volume] fun x => f (x - y) :=
      (measurePreserving_sub_right (volume : Measure X) y).quasiMeasurePreserving.ae
        hf.coeFn_toL1
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-y) +ᵥ u) u,
      DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) u, hf.coeFn_toL1, hshift]
      with x hsub htr hux hsh
    rw [hsub, Pi.sub_apply, hux]
    congr 1
    rw [htr]
    simpa only [Equiv.symm_apply_apply, vadd_eq_add, sub_eq_add_neg, add_comm] using
      congrArg (fun z : F => z - f x) hsh
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hconv).congr'
    (Eventually.of_forall heq)

/-- Normalized nonnegative L1 kernels with shrinking support converge to the
identity on actual L1 functions, using the ordinary convolution. -/
theorem tendsto_toL1_convolution_of_support_tendsto
    {ι : Type*} {l : Filter ι} {k : ι → X → ℝ} {f : X → F}
    (hk : ∀ i, Integrable (k i)) (hf : Integrable f)
    (hkn : ∀ i x, 0 ≤ k i x) (hmass : ∀ i, ∫ y, k i y = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 (0 : X)).smallSets) :
    Tendsto (fun i => ((hk i).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf).toL1
        (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) l (𝓝 (hf.toL1 f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ y : X in 𝓝 0, (∫ x, ‖f (x - y) - f x‖) < ε / 2 :=
    (tendsto_integral_norm_sub_translate_zero hf).eventually
      (eventually_lt_nhds (half_pos hε))
  have hs : ∀ᶠ i in l, Function.support (k i) ⊆
      {y | (∫ x, ‖f (x - y) - f x‖) < ε / 2} :=
    (tendsto_smallSets_iff.mp hsupport) _ he
  filter_upwards [hs] with i hi
  rw [dist_eq_norm]
  exact (norm_toL1_convolution_sub_le (hk i) hf (hkn i) (hmass i)
    (fun y hy => (hi hy).le)).trans_lt (half_lt_self hε)

end SpaceTimeHWI.Analysis

end
