/-
Compact localization of genuine weak gradients in actual weighted L2.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradientProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SpaceTimeHWI.Analysis.WeightedAction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Compact approximation of actual weak gradients

For a fixed smooth bump, the explicit dilations `ψ (x / (n + 1))`
localize a function and its genuine distributional gradient. The product
gradient includes the actual Riesz representative of the cutoff derivative.
Both representatives converge in the original weighted L2 measure, and the
squared gradient energies converge to the original energy.

The original function and weak gradient are not assumed smooth, and the
weighting measure is arbitrary. For Gaussian square-root densities this is
the compact-localization step of weak H1 approximation. It does not yet
smooth the localized representatives or assert a logarithmic Sobolev or HWI
inequality. No entropy finiteness or positivity of the original function is
assumed, and no chosen gradient is introduced by a definition.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
private theorem scaled_bump_properties (ψ : ContDiffBump (0 : X)) :
    let χ : ℕ → X → ℝ := fun n x => ψ ((1 / ((n : ℝ) + 1)) • x)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1 ∧
          ‖fderiv ℝ (χ n) x‖ ≤ C * (1 / ((n : ℝ) + 1))) ∧
      ∀ x, ∀ᶠ n in atTop, χ n x = 1 := by
  dsimp only
  obtain ⟨C, hC⟩ := ((ψ.contDiff (n := 1)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (ψ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, ?_, ?_⟩
  · intro n
    have hs : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    refine ⟨(ψ.contDiff (n := ⊤)).comp (contDiff_id.const_smul _),
      ψ.hasCompactSupport.comp_smul hs.ne', ?_⟩
    intro x
    refine ⟨ψ.nonneg, ψ.le_one, ?_⟩
    have hχ : HasFDerivAt (fun y => ψ ((1 / ((n : ℝ) + 1)) • y))
        ((fderiv ℝ ψ ((1 / ((n : ℝ) + 1)) • x)).comp
          ((1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ X)) x :=
      ((ψ.contDiff (n := 1)).differentiable (by simp)
        ((1 / ((n : ℝ) + 1)) • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ((1 : ℝ) / ((n : ℝ) + 1)))
    rw [hχ.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
    refine (norm_smul_le _ (ContinuousLinearMap.id ℝ X)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le ContinuousLinearMap.norm_id_le
  · intro x
    have hs : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x)
        atTop (𝓝 (0 : X)) := by
      simpa only [zero_smul] using hs.smul_const x
    filter_upwards [hx.eventually (Metric.ball_mem_nhds (0 : X) ψ.rIn_pos)] with n hn
    exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hn)

/-- Literal dilations of a fixed smooth bump localize a genuine weak
gradient. The function and its actual product gradient have compact support,
belong to the original weighted L2 spaces, and converge in the integrated
squared difference. The arbitrary weighting measure need not be finite. -/
theorem HasWeakGradientAlong.compact_cutoff_approximation_two
    {μ : Measure X} {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hu : MemLp u 2 μ) (hG : MemLp G 2 μ) (ψ : ContDiffBump (0 : X)) :
    let χ : ℕ → X → ℝ := fun n x => ψ ((1 / ((n : ℝ) + 1)) • x)
    let un : ℕ → X → ℝ := fun n x => χ n x * u x
    let Gn : ℕ → X → V := fun n x => χ n x • G x +
      u x • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ (χ n) x).comp L)
    (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      HasCompactSupport (un n) ∧ HasCompactSupport (Gn n) ∧
      HasWeakGradientAlong (⊤ : Opens X) L (un n) (Gn n) ∧
      MemLp (un n) 2 μ ∧ MemLp (Gn n) 2 μ) ∧
    (∀ x, ∀ᶠ n in atTop, χ n x = 1) ∧
    Tendsto (fun n => ∫ x, ‖un n x - u x‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖Gn n x - G x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  dsimp only
  let χ : ℕ → X → ℝ := fun n x => ψ ((1 / ((n : ℝ) + 1)) • x)
  let D : ℕ → X → V := fun n x =>
    (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ (χ n) x).comp L)
  obtain ⟨C, hC0, hχ, hχone⟩ := scaled_bump_properties ψ
  change ∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
    ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1 ∧
      ‖fderiv ℝ (χ n) x‖ ≤ C * (1 / ((n : ℝ) + 1)) at hχ
  change ∀ x, ∀ᶠ n in atTop, χ n x = 1 at hχone
  have hs1 (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let B : ℝ := C * ‖L‖
  have hB0 : 0 ≤ B := mul_nonneg hC0 (norm_nonneg _)
  have hDm (n : ℕ) : Continuous (D n) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (((hχ n).1.continuous_fderiv (by simp)).clm_comp_const L)
  have hDb (n : ℕ) (x : X) :
      ‖D n x‖ ≤ B * (1 / ((n : ℝ) + 1)) := by
    dsimp only [D]
    rw [(InnerProductSpace.toDual ℝ V).symm.norm_map]
    calc
      ‖(fderiv ℝ (χ n) x).comp L‖ ≤ ‖fderiv ℝ (χ n) x‖ * ‖L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (1 / ((n : ℝ) + 1))) * ‖L‖ :=
        mul_le_mul_of_nonneg_right ((hχ n).2.2 x).2.2 (norm_nonneg _)
      _ = B * (1 / ((n : ℝ) + 1)) := by dsimp only [B]; ring
  have hDb' (n : ℕ) (x : X) : ‖D n x‖ ≤ B :=
    (hDb n x).trans (mul_le_of_le_one_right hB0 (hs1 n))
  have hDlim (x : X) : Tendsto (fun n => D n x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hDb n x)
      (by simpa only [mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B)
  have hDcompact (n : ℕ) : HasCompactSupport (D n) := by
    exact ((hχ n).2.1.fderiv ℝ).comp_left
      (g := fun A : X →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ V).symm (A.comp L))
      (by simp only [ContinuousLinearMap.zero_comp, map_zero])
  have hχnorm (n : ℕ) (x : X) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((hχ n).2.2 x).1]
    exact ((hχ n).2.2 x).2.1
  have hχsub (n : ℕ) (x : X) : ‖χ n x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [((hχ n).2.2 x).1, ((hχ n).2.2 x).2.1]
  have huMem (n : ℕ) : MemLp (fun x => χ n x * u x) 2 μ := by
    apply hu.of_le ((hχ n).1.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    filter_upwards with x
    change ‖χ n x * u x‖ ≤ ‖u x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχnorm n x)
  have hχGMem (n : ℕ) : MemLp (fun x => χ n x • G x) 2 μ := by
    apply hG.of_le ((hχ n).1.continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    filter_upwards with x
    change ‖χ n x • G x‖ ≤ ‖G x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχnorm n x)
  have huDMem (n : ℕ) : MemLp (fun x => u x • D n x) 2 μ := by
    apply hu.of_le_mul (c := B)
      (hu.aestronglyMeasurable.smul (hDm n).aestronglyMeasurable)
    filter_upwards with x
    change ‖u x • D n x‖ ≤ B * ‖u x‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hDb' n x) (norm_nonneg _)
  have hGMem (n : ℕ) : MemLp (fun x => χ n x • G x + u x • D n x) 2 μ :=
    (hχGMem n).add (huDMem n)
  refine ⟨?_, hχone, ?_, ?_⟩
  · intro n
    exact ⟨(hχ n).1, (hχ n).2.1,
      fun x => ⟨((hχ n).2.2 x).1, ((hχ n).2.2 x).2.1⟩,
      (hχ n).2.1.mul_right,
      (hχ n).2.1.smul_right.add (hDcompact n).smul_left,
      h.mul_smooth (hχ n).1, huMem n, hGMem n⟩
  · change Tendsto (fun n => ∫ x, ‖χ n x * u x - u x‖ ^ 2 ∂μ) atTop (𝓝 0)
    have hbound (n : ℕ) : ∀ᵐ x ∂μ,
        ‖‖χ n x * u x - u x‖ ^ 2‖ ≤ ‖u x‖ ^ 2 := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [show χ n x * u x - u x = (χ n x - 1) * u x by ring, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχsub n x)
    have hpoint : ∀ᵐ x ∂μ,
        Tendsto (fun n => ‖χ n x * u x - u x‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hχone x] with n hn
      simp only [hn, one_mul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    simpa only [integral_zero, Pi.pow_apply, Pi.sub_apply] using
      tendsto_integral_of_dominated_convergence
      (fun x => ‖u x‖ ^ 2)
      (fun n => ((huMem n).sub hu).aestronglyMeasurable.norm.pow 2)
      hu.norm.integrable_sq hbound hpoint
  · change Tendsto (fun n => ∫ x, ‖χ n x • G x + u x • D n x - G x‖ ^ 2 ∂μ)
      atTop (𝓝 0)
    have hbound (n : ℕ) : ∀ᵐ x ∂μ,
        ‖‖χ n x • G x + u x • D n x - G x‖ ^ 2‖ ≤
          2 * ‖G x‖ ^ 2 + (2 * B ^ 2) * ‖u x‖ ^ 2 := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have heq : χ n x • G x + u x • D n x - G x =
          (χ n x - 1) • G x + u x • D n x := by module
      have hb : ‖χ n x • G x + u x • D n x - G x‖ ≤ ‖G x‖ + B * ‖u x‖ := by
        rw [heq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχsub n x)
        · rw [norm_smul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hDb' n x) (norm_nonneg _)
      have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith only [hb2, sq_nonneg (‖G x‖ - B * ‖u x‖)]
    have hpoint : ∀ᵐ x ∂μ,
        Tendsto (fun n => ‖χ n x • G x + u x • D n x - G x‖ ^ 2)
          atTop (𝓝 0) := by
      filter_upwards with x
      have hc : Tendsto (fun n => χ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((hχone x).mono fun n hn => hn.symm)
      simpa only [one_smul, smul_zero, add_zero, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0)] using
        (((hc.smul (tendsto_const_nhds (x := G x))).add
          ((tendsto_const_nhds (x := u x)).smul (hDlim x))).sub_const (G x)).norm.pow 2
    simpa only [integral_zero, Pi.pow_apply, Pi.sub_apply] using
      tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖G x‖ ^ 2 + (2 * B ^ 2) * ‖u x‖ ^ 2)
      (fun n => ((hGMem n).sub hG).aestronglyMeasurable.norm.pow 2)
      ((hG.norm.integrable_sq.const_mul 2).add (hu.norm.integrable_sq.const_mul (2 * B ^ 2)))
      hbound hpoint

/-- The same actual compact product gradients recover the complete finite
squared energy. This is a strong L2 consequence, with every approximating
energy integral proved integrable before its real value is used. -/
theorem HasWeakGradientAlong.integral_norm_sq_compact_cutoff_gradient_tendsto
    {μ : Measure X} {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hu : MemLp u 2 μ) (hG : MemLp G 2 μ) (ψ : ContDiffBump (0 : X)) :
    let χ : ℕ → X → ℝ := fun n x => ψ ((1 / ((n : ℝ) + 1)) • x)
    let Gn : ℕ → X → V := fun n x => χ n x • G x +
      u x • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ (χ n) x).comp L)
    Tendsto (fun n => ∫ x, ‖Gn n x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖G x‖ ^ 2 ∂μ)) := by
  dsimp only
  let χ : ℕ → X → ℝ := fun n x => ψ ((1 / ((n : ℝ) + 1)) • x)
  let Gn : ℕ → X → V := fun n x => χ n x • G x +
    u x • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ (χ n) x).comp L)
  have hp := h.compact_cutoff_approximation_two hu hG ψ
  have hGn (n : ℕ) : MemLp (Gn n) 2 μ := (hp.1 n).2.2.2.2.2.2.2
  have hdiff : Tendsto (fun n => ∫ x, ‖Gn n x - G x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    hp.2.2.2
  have hLp : Tendsto (fun n => (hGn n).toLp (Gn n)) atTop (𝓝 (hG.toLp G)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hdiff.eventually (eventually_lt_nhds (sq_pos_of_pos hε))] with n hn
    have heq : ‖(hGn n).toLp (Gn n) - hG.toLp G‖ ^ 2 =
        ∫ x, ‖Gn n x - G x‖ ^ 2 ∂μ := by
      rw [← MemLp.toLp_sub (hGn n) hG, norm_toLp_sq_eq_integral_norm_sq]
      rfl
    rw [dist_eq_norm]
    rw [← heq] at hn
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn
  have hnorm := hLp.norm.pow 2
  simpa only [norm_toLp_sq_eq_integral_norm_sq] using hnorm

end SpaceTimeHWI.Analysis

end
