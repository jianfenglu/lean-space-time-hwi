/-
Smooth convex mollification and pointwise a.e. Hessian convergence to the Alexandrov Hessian.
-/
module

public import SpaceTimeHWI.Analysis.ConvexAlexandrov
public import SpaceTimeHWI.Analysis.StandardMollifier
public import SpaceTimeHWI.Analysis.ConvolutionL1
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mollification of convex potentials and Alexandrov Hessian convergence

For a globally convex function `ψ : V → ℝ` (`ConvexOn ℝ univ ψ`) on `V = EuclideanSpace ℝ (Fin d)`:

1. `mollifyConvex ψ ε` and `mollifyGradient ψ ε`: convex, `C¹`, symmetric PSD Hessian
   (`posSemidef_toMatrixEuclidean_fderiv_mollifyGradient`).
2. `tendsto_fderiv_mollifyGradient` and `tendsto_toMatrixEuclidean_fderiv_mollifyGradient`:
   pointwise convergence of `D(mollifyGradient ψ ε)(x)` to `alexandrovHessian ψ x` on
   `alexandrovSet ψ`.
3. `tendsto_setIntegral_norm_mollifyGradient_sub`: `L¹_loc` convergence of `mollifyGradient ψ ε`
   to `gradient ψ` on every compact set `K`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal ContDiff Convolution Matrix

namespace SpaceTimeHWI.Analysis

section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem convexOn_lipschitzOnWith_closedBall {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (x₀ : V) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ LipschitzOnWith (Real.nnabs K) ψ (closedBall x₀ R) := by
  have hcont := continuous_of_convexOn_univ hψ
  have hcb_ne : (closedBall x₀ (R + 1)).Nonempty := ⟨x₀, mem_closedBall_self (by linarith)⟩
  obtain ⟨xmax, _, hmax⟩ := (isCompact_closedBall x₀ (R + 1)).exists_isMaxOn hcb_ne hcont.continuousOn
  obtain ⟨xmin, _, hmin⟩ := (isCompact_closedBall x₀ (R + 1)).exists_isMinOn hcb_ne hcont.continuousOn
  let M := ψ xmax
  let m := ψ xmin
  have hmM : m ≤ M :=
    hmin (mem_closedBall_self (by linarith)) |>.trans (hmax (mem_closedBall_self (by linarith)))
  let K := M - m
  have hK : 0 ≤ K := sub_nonneg.mpr hmM
  refine ⟨K, hK, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  rw [Real.coe_nnabs, abs_of_nonneg hK, Real.dist_eq, dist_eq_norm]
  have hstep : ∀ u v : V, u ∈ closedBall x₀ R → v ∈ closedBall x₀ R → ψ v - ψ u ≤ K * ‖v - u‖ := by
    intro u v hu hv
    by_cases huv : v = u
    · simp [huv]
    · set r := ‖v - u‖
      have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      let w : V := v + r⁻¹ • (v - u)
      have hw_mem : w ∈ closedBall x₀ (R + 1) := by
        rw [mem_closedBall_iff_norm]
        calc
          ‖w - x₀‖ = ‖(v - x₀) + r⁻¹ • (v - u)‖ := by congr 1; simp [w]; abel
          _ ≤ ‖v - x₀‖ + ‖r⁻¹ • (v - u)‖ := norm_add_le _ _
          _ = ‖v - x₀‖ + r⁻¹ * r := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          _ ≤ R + 1 := by
              rw [inv_mul_cancel₀ hr.ne']
              linarith [mem_closedBall_iff_norm.mp hv]
      have hu_mem : u ∈ closedBall x₀ (R + 1) := closedBall_subset_closedBall (by linarith) hu
      have hw_le : ψ w ≤ M := hmax hw_mem
      have hu_ge : m ≤ ψ u := hmin hu_mem
      let t : ℝ := r / (r + 1)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hconv_v : (1 - t) • u + t • w = v := by
        have h1 : 1 - t = 1 / (r + 1) := by dsimp [t]; field_simp; ring
        have h2 : t * r⁻¹ = 1 / (r + 1) := by dsimp [t]; field_simp
        calc
          (1 - t) • u + t • (v + r⁻¹ • (v - u))
            = (1 - t) • u + t • v + (t * r⁻¹) • (v - u) := by rw [smul_add, smul_smul]; abel
          _ = (1 / (r + 1)) • u + (r / (r + 1)) • v + (1 / (r + 1)) • v - (1 / (r + 1)) • u := by
                rw [h1, h2, smul_sub]; abel
          _ = ((r + 1) / (r + 1)) • v := by rw [sub_eq_add_neg]; module
          _ = v := by rw [div_self (by linarith), one_smul]
      have hconv := hψ.2 (mem_univ u) (mem_univ w) (sub_nonneg.mpr ht1) ht0 (by ring)
      rw [smul_eq_mul, smul_eq_mul, hconv_v] at hconv
      have hsub : ψ v - ψ u ≤ t * (ψ w - ψ u) := by linarith
      have ht_le_r : t ≤ r := by dsimp [t]; exact div_le_self hr.le (by linarith)
      have hdiff_le : ψ w - ψ u ≤ K := by linarith [K]
      by_cases hsign : 0 ≤ ψ w - ψ u
      · exact hsub.trans ((mul_le_mul ht_le_r hdiff_le hsign hr.le).trans_eq (mul_comm r K))
      · push Not at hsign
        exact (hsub.trans (mul_nonpos_of_nonneg_of_nonpos ht0 hsign.le)).trans (mul_nonneg hK hr.le)
  rw [abs_le]
  refine ⟨?_, hstep b a hb ha⟩
  have h1 := hstep a b ha hb
  rw [norm_sub_rev] at h1
  linarith

private lemma measurable_gradient {ψ : V → ℝ} : Measurable (gradient ψ : V → V) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ ψ)

private lemma convex_gradient_bound_on_ball {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (x₀ : V) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall x₀ R, ‖gradient ψ z‖ ≤ K := by
  obtain ⟨K, hK, hLip⟩ := convexOn_lipschitzOnWith_closedBall hψ x₀ (R + 1) (by positivity)
  refine ⟨K, hK, fun z hz => ?_⟩
  have hz_ball : z ∈ ball x₀ (R + 1) :=
    mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hz).trans_lt (by linarith))
  have hLip_ball : LipschitzOnWith (Real.nnabs K) ψ (ball x₀ (R + 1)) :=
    hLip.mono ball_subset_closedBall
  have hf := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz_ball) hLip_ball
  rw [Real.coe_nnabs, abs_of_nonneg hK] at hf
  simpa [gradient, LinearIsometryEquiv.norm_map] using hf

/-- Mollified convex function `ψ_ε(x) = ∫ ψ(x - y) ρ_ε(y) dy`. -/
noncomputable def mollifyConvex (ψ : V → ℝ) (ε : ℝ) (x : V) : ℝ :=
  ∫ y : V, ψ (x - y) * stdMollifier d ε y

/-- Mollified gradient `(∇ψ)_ε(x) = ∫ ρ_ε(y) ∇ψ(x - y) dy`. -/
noncomputable def mollifyGradient (ψ : V → ℝ) (ε : ℝ) (x : V) : V :=
  ∫ y : V, stdMollifier d ε y • gradient ψ (x - y)

private lemma integrable_mollifyConvex_integrand {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x : V) :
    Integrable (fun y : V => ψ (x - y) * stdMollifier d ε y) (volume : Measure V) := by
  have hcont : Continuous (fun y : V => ψ (x - y) * stdMollifier d ε y) :=
    ((continuous_of_convexOn_univ hψ).comp (continuous_const.sub continuous_id)).mul
      (stdMollifier_contDiff (d := d) ε).continuous
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ε) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hy (by simp [stdMollifier_eq_zero_of_norm_ge hε hlt.le])

theorem convexOn_mollifyConvex {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (mollifyConvex ψ ε) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
  simp only [mollifyConvex, smul_eq_mul]
  have hint1 := integrable_mollifyConvex_integrand hψ hε x₁
  have hint2 := integrable_mollifyConvex_integrand hψ hε x₂
  have hadd := integral_add (hint1.const_mul a) (hint2.const_mul b)
  rw [integral_const_mul, integral_const_mul] at hadd
  rw [← hadd]
  refine integral_mono (integrable_mollifyConvex_integrand hψ hε (a • x₁ + b • x₂))
    ((hint1.const_mul a).add (hint2.const_mul b)) fun y => ?_
  have hxy : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc
      (a • x₁ + b • x₂) - y = (a • x₁ + b • x₂) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by module
  have hconv := hψ.2 (mem_univ (x₁ - y)) (mem_univ (x₂ - y)) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hconv
  have hmono := mul_le_mul_of_nonneg_right hconv (stdMollifier_nonneg hε y)
  rw [← hxy] at hmono
  linarith

theorem hasGradientAt_mollifyConvex {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x₀ : V) :
    HasGradientAt (mollifyConvex ψ ε) (mollifyGradient ψ ε x₀) x₀ := by
  let ρ := stdMollifier d ε
  obtain ⟨K, hK, hLip⟩ := convexOn_lipschitzOnWith_closedBall hψ x₀ (ε + 1) (by positivity)
  obtain ⟨Bρ, hBρ, hρ_le⟩ := global_bound_stdMollifier (d := d) hε
  let F : V → V → ℝ := fun x y => ψ (x - y) * ρ y
  let F' : V → V →L[ℝ] ℝ := fun y => ρ y • (InnerProductSpace.toDual ℝ V) (gradient ψ (x₀ - y))
  let bound : V → ℝ := Set.indicator (closedBall (0 : V) ε) (fun _ => K * Bρ)
  have hbound_nn : ∀ y, 0 ≤ bound y := Set.indicator_nonneg fun _ _ => mul_nonneg hK hBρ
  have h_lip : ∀ y : V, LipschitzOnWith (Real.nnabs (bound y)) (F · y) (ball x₀ 1) := by
    intro y
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (hbound_nn y)]
    by_cases hy : y ∈ closedBall (0 : V) ε
    · have hyn : ‖y‖ ≤ ε := mem_closedBall_zero_iff.mp hy
      have hmem : ∀ x ∈ ball x₀ 1, x - y ∈ closedBall x₀ (ε + 1) := by
        intro x hx
        rw [mem_closedBall_iff_norm]
        calc
          ‖(x - y) - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 1 + ε := add_le_add (mem_ball_iff_norm.mp hx).le hyn
          _ = ε + 1 := add_comm _ _
      have hψ_lip := hLip.dist_le_mul (x₁ - y) (hmem x₁ hx₁) (x₂ - y) (hmem x₂ hx₂)
      rw [Real.coe_nnabs, abs_of_nonneg hK, Real.dist_eq, dist_eq_norm] at hψ_lip
      rw [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, ← dist_eq_norm] at hψ_lip
      have hρ_nn : 0 ≤ ρ y := stdMollifier_nonneg hε y
      have hρ_bd : ρ y ≤ Bρ := by rw [← Real.norm_of_nonneg hρ_nn]; exact hρ_le y
      simp only [bound, Set.indicator_of_mem hy]
      calc
        dist (F x₁ y) (F x₂ y) = |ψ (x₁ - y) - ψ (x₂ - y)| * ρ y := by
          simp only [F, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hρ_nn]
        _ ≤ (K * dist x₁ x₂) * Bρ := mul_le_mul hψ_lip hρ_bd hρ_nn (mul_nonneg hK dist_nonneg)
        _ = K * Bρ * dist x₁ x₂ := by ring
    · rw [mem_closedBall_zero_iff, not_le] at hy
      have hz0 : ρ y = 0 := stdMollifier_eq_zero_of_norm_ge hε hy.le
      simp [F, hz0]
      exact mul_nonneg (hbound_nn y) dist_nonneg
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x =>
      (((continuous_of_convexOn_univ hψ).comp (continuous_const.sub continuous_id)).mul
        (stdMollifier_contDiff (d := d) ε).continuous).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := integrable_mollifyConvex_integrand hψ hε x₀
  have hF'_meas : AEStronglyMeasurable F' volume :=
    ((stdMollifier_contDiff (d := d) ε).continuous.measurable.smul
      ((InnerProductSpace.toDual ℝ V).continuous.measurable.comp
        ((measurable_gradient (d := d)).comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hae_diff : ∀ᵐ y ∂(volume : Measure V), DifferentiableAt ℝ ψ (x₀ - y) :=
    (measurePreserving_sub_left_euclidean x₀).quasiMeasurePreserving.ae
      (ae_differentiableAt_of_convexOn_univ hψ)
  have h_diff : ∀ᵐ y ∂(volume : Measure V), HasFDerivAt (F · y) (F' y) x₀ := by
    refine hae_diff.mono fun y hy => ?_
    have h1 : HasFDerivAt (fun x : V => x - y) (ContinuousLinearMap.id ℝ V) x₀ :=
      (hasFDerivAt_id x₀).sub_const y
    have h2 : HasFDerivAt ψ ((InnerProductSpace.toDual ℝ V) (gradient ψ (x₀ - y))) (x₀ - y) :=
      hy.hasGradientAt.hasFDerivAt
    have hcomp := (h2.comp x₀ h1).mul_const (ρ y)
    have hderiv_eq : (ρ y • ((InnerProductSpace.toDual ℝ V) (gradient ψ (x₀ - y)) ∘SL
        ContinuousLinearMap.id ℝ V)) = F' y := by
      ext v
      simp [F']
    rw [← hderiv_eq]
    exact hcomp
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (ball_mem_nhds x₀ one_pos) hF_meas hF_int hF'_meas
    (Eventually.of_forall h_lip) hbound_int h_diff
  have hint_eq : (∫ y : V, F' y) = (InnerProductSpace.toDual ℝ V) (mollifyGradient ψ ε x₀) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hF'_int v]
    simp only [F', smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    have hg_int : Integrable (fun y : V => ρ y • gradient ψ (x₀ - y)) volume := by
      have hid : (fun y : V => ρ y • gradient ψ (x₀ - y)) =
          fun y => (InnerProductSpace.toDual ℝ V).symm (F' y) := by
        funext y; simp only [F', map_smul, LinearIsometryEquiv.symm_apply_apply]
      rw [hid]
      exact (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap.integrable_comp hF'_int
    have hcomm := (InnerProductSpace.toDual ℝ V v).integral_comp_comm hg_int
    have hid_in : (fun y : V => ρ y * ⟪gradient ψ (x₀ - y), v⟫) =
        fun y => (InnerProductSpace.toDual ℝ V v) (ρ y • gradient ψ (x₀ - y)) := by
      funext y
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_comm v]
    rw [hid_in, hcomm, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, ← hint_eq]
  exact hderiv

theorem mollifyGradient_eq_integral_sub {ψ : V → ℝ} (ε : ℝ) (x : V) :
    mollifyGradient ψ ε x = ∫ z : V, stdMollifier d ε (x - z) • gradient ψ z := by
  calc
    mollifyGradient ψ ε x = ∫ y : V, stdMollifier d ε (x - (x - y)) • gradient ψ (x - y) := by
        simp only [mollifyGradient]; congr 1; funext y; rw [sub_sub_cancel]
    _ = ∫ z : V, stdMollifier d ε (x - z) • gradient ψ z :=
        integral_sub_left_euclidean x (fun z => stdMollifier d ε (x - z) • gradient ψ z)

private lemma integrable_mollifyGrad_fderiv_integrand {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x : V) :
    Integrable (fun z : V => (fderiv ℝ (stdMollifier d ε) (x - z)).smulRight (gradient ψ z))
      (volume : Measure V) := by
  let ρ := stdMollifier d ε
  obtain ⟨K, hK, hgrad_bd⟩ := convex_gradient_bound_on_ball hψ x (ε + 1) (by positivity)
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) hε
  have hf_meas : Measurable (fun z => fderiv ℝ ρ (x - z)) :=
    (((stdMollifier_contDiff (d := d) ε).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).measurable
  have hm : Measurable (fun z : V => (fderiv ℝ ρ (x - z)).smulRight (gradient ψ z)) :=
    (ContinuousLinearMap.smulRightL ℝ V V).continuous₂.measurable.comp
      (hf_meas.prodMk (measurable_gradient (d := d)))
  have hbd_int : Integrable (Set.indicator (closedBall x (ε + 1)) (fun _ => M * K)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hbd_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ closedBall x (ε + 1)
  · simp only [Set.indicator_of_mem hz, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hM _) (hgrad_bd z hz) (norm_nonneg _) hM_nn
  · have hz_norm : ε + 1 < ‖z - x‖ := by rwa [mem_closedBall_iff_norm, not_le] at hz
    have hnorm : ε < ‖x - z‖ := by rw [norm_sub_rev]; linarith
    simp [fderiv_stdMollifier_eq_zero_of_lt hε hnorm, Set.indicator_of_notMem hz]

theorem hasFDerivAt_mollifyGradient {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x₀ : V) :
    HasFDerivAt (mollifyGradient ψ ε)
      (∫ z : V, (fderiv ℝ (stdMollifier d ε) (x₀ - z)).smulRight (gradient ψ z)) x₀ := by
  let ρ := stdMollifier d ε
  let F : V → V → V := fun x z => ρ (x - z) • gradient ψ z
  let F' : V → V →L[ℝ] V := fun z => (fderiv ℝ ρ (x₀ - z)).smulRight (gradient ψ z)
  obtain ⟨K, hK, hgrad_bd⟩ := convex_gradient_bound_on_ball hψ x₀ (ε + 1) (by positivity)
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) hε
  obtain ⟨Bρ, hBρ, hρ_le⟩ := global_bound_stdMollifier (d := d) hε
  let bound : V → ℝ := Set.indicator (closedBall x₀ (ε + 1)) (fun _ => M * K)
  have hbound_nn : ∀ z, 0 ≤ bound z := Set.indicator_nonneg fun _ _ => mul_nonneg hM_nn hK
  have h_lip : ∀ z : V, LipschitzOnWith (Real.nnabs (bound z)) (F · z) (ball x₀ 1) := by
    intro z
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (hbound_nn z)]
    by_cases hz : z ∈ closedBall x₀ (ε + 1)
    · have hmv : ∀ x ∈ univ, HasFDerivWithinAt (F · z)
          ((fderiv ℝ ρ (x - z)).smulRight (gradient ψ z)) univ x := by
        intro x _
        have hd : DifferentiableAt ℝ ρ (x - z) :=
          ((stdMollifier_contDiff (d := d) ε).differentiable (by simp)) (x - z)
        exact ((hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).smul_const
          (gradient ψ z)).hasFDerivWithinAt
      have hnb : ∀ x ∈ univ, ‖(fderiv ℝ ρ (x - z)).smulRight (gradient ψ z)‖ ≤ M * K := by
        intro x _
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hM _) (hgrad_bd z hz) (norm_nonneg _) hM_nn
      have hlip_z := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hmv hnb (mem_univ x₂) (mem_univ x₁)
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [bound]
      rw [Set.indicator_of_mem hz]
      exact hlip_z
    · have hz_norm : ε + 1 < ‖z - x₀‖ := by rwa [mem_closedBall_iff_norm, not_le] at hz
      have hvan : ∀ x ∈ ball x₀ 1, F x z = 0 := by
        intro x hx
        have htri : ‖z - x₀‖ - ‖x - x₀‖ ≤ ‖x - z‖ := by
          have : ‖z - x₀‖ - ‖x - x₀‖ ≤ ‖(z - x₀) - (x - x₀)‖ := norm_sub_norm_le _ _
          rw [show (z - x₀) - (x - x₀) = -(x - z) by abel, norm_neg] at this
          exact this
        have hx1 : ‖x - x₀‖ < 1 := mem_ball_iff_norm.mp hx
        dsimp [F, ρ]
        rw [stdMollifier_eq_zero_of_norm_ge hε (by linarith), zero_smul]
      rw [hvan x₁ hx₁, hvan x₂ hx₂, dist_self]
      exact mul_nonneg (hbound_nn z) dist_nonneg
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x =>
      (((stdMollifier_contDiff (d := d) ε).continuous.comp (continuous_const.sub continuous_id)).measurable.smul
        (measurable_gradient (d := d))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hbd0 : Integrable (Set.indicator (closedBall x₀ (ε + 1)) (fun _ => Bρ * K)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hbd0.mono' (hF_meas.self_of_nhds) (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall x₀ (ε + 1)
    · simp only [F, norm_smul, Set.indicator_of_mem hz]
      exact mul_le_mul (hρ_le _) (hgrad_bd z hz) (norm_nonneg _) hBρ
    · have hz_norm : ε + 1 < ‖z - x₀‖ := by rwa [mem_closedBall_iff_norm, not_le] at hz
      have hnorm : ε ≤ ‖x₀ - z‖ := by rw [norm_sub_rev]; linarith
      have hz_eq : F x₀ z = 0 := by
        dsimp [F, ρ]; rw [stdMollifier_eq_zero_of_norm_ge hε hnorm, zero_smul]
      rw [hz_eq, norm_zero, Set.indicator_of_notMem hz]
  have hF'_int := integrable_mollifyGrad_fderiv_integrand hψ hε x₀
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_diff : ∀ᵐ z ∂(volume : Measure V), HasFDerivAt (F · z) (F' z) x₀ := by
    refine Eventually.of_forall fun z => ?_
    have hd : DifferentiableAt ℝ ρ (x₀ - z) :=
      ((stdMollifier_contDiff (d := d) ε).differentiable (by simp)) (x₀ - z)
    exact (hd.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const z)).smul_const (gradient ψ z)
  obtain ⟨_, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (ball_mem_nhds x₀ one_pos) hF_meas hF_int hF'_int.aestronglyMeasurable
    (Eventually.of_forall h_lip) hbound_int h_diff
  have hfun_eq : (fun x : V => ∫ z : V, F x z) = mollifyGradient ψ ε := by
    funext x; exact (mollifyGradient_eq_integral_sub (ψ := ψ) ε x).symm
  rw [hfun_eq] at hderiv
  exact hderiv

theorem contDiff_one_mollifyGradient {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (mollifyGradient ψ ε) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_mollifyGradient hψ hε x).differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  let ρ := stdMollifier d ε
  obtain ⟨K, hK, hgrad_bd⟩ := convex_gradient_bound_on_ball hψ x₀ (ε + 1) (by positivity)
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) hε
  let G : V → V → (V →L[ℝ] V) := fun x z => (fderiv ℝ ρ (x - z)).smulRight (gradient ψ z)
  let bound : V → ℝ := Set.indicator (closedBall x₀ (ε + 1)) (fun _ => M * K)
  have hcontOn : ContinuousOn (fun x : V => ∫ z : V, G x z) (ball x₀ 1) := by
    refine continuousOn_of_dominated (bound := bound) ?_ ?_ ?_ ?_
    · intro x _
      exact (integrable_mollifyGrad_fderiv_integrand hψ hε x).aestronglyMeasurable
    · intro x hx
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ closedBall x₀ (ε + 1)
      · simp only [G, bound, ρ, Set.indicator_of_mem hz, ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hM _) (hgrad_bd z hz) (norm_nonneg _) hM_nn
      · have hz_norm : ε + 1 < ‖z - x₀‖ := by rwa [mem_closedBall_iff_norm, not_le] at hz
        have hnorm : ε < ‖x - z‖ := by
          have htri : ‖z - x₀‖ - ‖x - x₀‖ ≤ ‖x - z‖ := by
            have : ‖z - x₀‖ - ‖x - x₀‖ ≤ ‖(z - x₀) - (x - x₀)‖ := norm_sub_norm_le _ _
            rw [show (z - x₀) - (x - x₀) = -(x - z) by abel, norm_neg] at this
            exact this
          linarith [mem_ball_iff_norm.mp hx]
        dsimp only [G, bound, ρ]
        rw [fderiv_stdMollifier_eq_zero_of_lt hε hnorm, ContinuousLinearMap.zero_smulRight, norm_zero,
          Set.indicator_of_notMem hz]
    · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    · refine Eventually.of_forall fun z => ?_
      have hc : Continuous (fun x : V => G x z) :=
        ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
          (((stdMollifier_contDiff (d := d) ε).continuous_fderiv (by simp)).comp
            (continuous_id.sub continuous_const))).clm_apply continuous_const
      exact hc.continuousOn
  have heq : fderiv ℝ (mollifyGradient ψ ε) = fun x : V => ∫ z : V, G x z := by
    funext x; exact (hasFDerivAt_mollifyGradient hψ hε x).fderiv
  rw [heq]
  exact hcontOn.continuousAt (ball_mem_nhds x₀ one_pos)

theorem posSemidef_toMatrixEuclidean_fderiv_mollifyGradient {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x : V) :
    (toMatrixEuclidean (fderiv ℝ (mollifyGradient ψ ε) x)).PosSemidef := by
  let L := fderiv ℝ (mollifyGradient ψ ε) x
  have hderiv : HasFDerivAt (mollifyGradient ψ ε) L x :=
    (hasFDerivAt_mollifyGradient hψ hε x).differentiableAt.hasFDerivAt
  have hsymm : ∀ u v : V, ⟪L u, v⟫ = ⟪u, L v⟫ :=
    schwarz_symmetry_of_hasGradientAt (hasGradientAt_mollifyConvex hψ hε) hderiv
  have hnn : ∀ v : V, 0 ≤ ⟪v, L v⟫ := by
    intro v
    have hconv := convexOn_mollifyConvex hψ hε
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf : HasFDerivAt (mollifyGradient ψ ε) L (x + (0 : ℝ) • v) := by
      simpa [L] using hderiv
    have hdir : HasDerivAt (fun t : ℝ => mollifyGradient ψ ε (x + t • v)) (L v) 0 := by
      change HasDerivAt (mollifyGradient ψ ε ∘ fun t : ℝ => x + t • v) (L v) 0
      exact hf.comp_hasDerivAt 0 hl
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (mollifyGradient ψ ε (x + t • v) - mollifyGradient ψ ε x))
        (𝓝[>] (0 : ℝ)) (𝓝 (L v)) := by
      convert hdir.tendsto_slope_zero_right using 1
      ext t; simp [zero_smul, add_zero]
    have hge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ⟪v, t⁻¹ • (mollifyGradient ψ ε (x + t • v) - mollifyGradient ψ ε x)⟫ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have h1 := affine_le_of_convexOn_of_hasGradientAt hconv
        (hasGradientAt_mollifyConvex hψ hε x) (x + t • v)
      have h2 := affine_le_of_convexOn_of_hasGradientAt hconv
        (hasGradientAt_mollifyConvex hψ hε (x + t • v)) x
      rw [add_sub_cancel_left] at h1
      rw [show x - (x + t • v) = -(t • v) by abel, inner_neg_right] at h2
      have hpos_inner : 0 ≤ ⟪t • v, mollifyGradient ψ ε (x + t • v) - mollifyGradient ψ ε x⟫ := by
        rw [real_inner_comm, inner_sub_left]; linarith
      rw [inner_smul_left, conj_trivial] at hpos_inner
      rw [inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr htpos.le) (nonneg_of_mul_nonneg_right hpos_inner htpos)
    exact ge_of_tendsto (tendsto_const_nhds.inner hslope) hge
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, toMatrixEuclidean_apply]
    rw [real_inner_comm]
    exact hsymm (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)
  · intro c
    let v : V := (WithLp.equiv 2 (Fin d → ℝ)).symm c
    have hvc : (v : Fin d → ℝ) = c := rfl
    rw [star_trivial, ← hvc, dotProduct_mulVec_toMatrixEuclidean]
    exact hnn v

private lemma integrable_fderiv_stdMollifier_smul_grad {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x v : V) :
    Integrable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) •
        (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x))) (volume : Measure V) := by
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) one_pos
  obtain ⟨K, _, hgrad⟩ := convex_gradient_bound_on_ball hψ x (ε + 1) (by positivity)
  have hm : Measurable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) •
      (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x))) :=
    (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.smul
      ((((measurable_gradient (d := d)).comp (measurable_const.sub (measurable_id.const_smul ε))).sub
        measurable_const).const_smul ε⁻¹)
  let B : ℝ := (M * ‖v‖) * (ε⁻¹ * (K + ‖gradient ψ x‖))
  have hB : Integrable (Set.indicator (closedBall (0 : V) 1) (fun _ => B)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hB.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ closedBall (0 : V) 1
  · have hun : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hxu : x - ε • u ∈ closedBall x (ε + 1) := by
      rw [mem_closedBall_iff_norm, show x - ε • u - x = -(ε • u) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      nlinarith
    have hdiff_bd : ‖ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x)‖ ≤ ε⁻¹ * (K + ‖gradient ψ x‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hgrad _ hxu) le_rfl))
        (inv_nonneg.mpr hε.le)
    have hf_bd : ‖fderiv ℝ (stdMollifier d 1) u v‖ ≤ M * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _))
    rw [Set.indicator_of_mem hu, norm_smul]
    exact mul_le_mul hf_bd hdiff_bd (norm_nonneg _) (by positivity)
  · have hu_norm : 1 < ‖u‖ := by rwa [mem_closedBall_zero_iff, not_le] at hu
    simp [fderiv_stdMollifier_eq_zero_of_lt one_pos hu_norm, Set.indicator_of_notMem hu]

private lemma fderiv_mollifyGradient_apply_eq {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {ε : ℝ} (hε : 0 < ε) (x v : V) :
    fderiv ℝ (mollifyGradient ψ ε) x v =
      ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) •
        (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x)) := by
  have hderiv := hasFDerivAt_mollifyGradient hψ hε x
  have hF'_int := integrable_mollifyGrad_fderiv_integrand hψ hε x
  obtain ⟨K, _, hgrad_bd⟩ := convex_gradient_bound_on_ball hψ x (ε + 1) (by positivity)
  obtain ⟨M₁, _, hM₁⟩ := global_fderiv_bound_stdMollifier (d := d) one_pos
  rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hF'_int v]
  have hshift : ∫ z : V, (fderiv ℝ (stdMollifier d ε) (x - z) v) • gradient ψ z =
      ∫ y : V, (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y) := by
    have hid : (fun y : V => (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y)) =
        fun y => (fderiv ℝ (stdMollifier d ε) (x - (x - y)) v) • gradient ψ (x - y) := by
      funext y; simp [sub_sub_cancel]
    rw [hid]
    exact (integral_sub_left_euclidean x
      (fun z => (fderiv ℝ (stdMollifier d ε) (x - z) v) • gradient ψ z)).symm
  have hscale : ∫ y : V, (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y) =
      ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ (x - ε • u)) := by
    have hs := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure V))
      (fun y => (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y)) ε (hR := hε.le)
    rw [finrank_euclideanSpace_fin] at hs
    have hs' : ∫ y : V, (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y) =
        ε ^ d • ∫ u : V, (fderiv ℝ (stdMollifier d ε) (ε • u) v) • gradient ψ (x - ε • u) := by
      have hmul := congrArg (fun z : V => ε ^ d • z) hs
      simpa [smul_smul, mul_inv_cancel₀ (pow_pos hε d).ne'] using hmul.symm
    rw [hs', ← integral_smul]
    congr 1; funext u
    rw [fderiv_stdMollifier_scale hε u v, smul_smul, smul_smul]
    congr 1
    calc
      ε ^ d * (ε⁻¹ ^ d * ε⁻¹ * fderiv ℝ (stdMollifier d 1) u v)
        = (ε ^ d * (ε ^ d)⁻¹) * (fderiv ℝ (stdMollifier d 1) u v * ε⁻¹) := by rw [inv_pow]; ring
      _ = fderiv ℝ (stdMollifier d 1) u v * ε⁻¹ := by rw [mul_inv_cancel₀ (pow_pos hε d).ne', one_mul]
  have hconst_zero : ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ x) = 0 := by
    rw [integral_smul_const, integral_fderiv_stdMollifier_eq_zero (d := d) v, zero_smul]
  have hint_pos : Integrable (fun u : V =>
      (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ (x - ε • u))) volume := by
    have hm : Measurable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ (x - ε • u))) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.smul
        (((measurable_gradient (d := d)).comp (measurable_const.sub (measurable_id.const_smul ε))).const_smul ε⁻¹)
    have hbd_int : Integrable (Set.indicator (closedBall (0 : V) 1) (fun _ => (M₁ * ‖v‖) * (ε⁻¹ * K))) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hbd_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ closedBall (0 : V) 1
    · have hun : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hxu : x - ε • u ∈ closedBall x (ε + 1) := by
        rw [mem_closedBall_iff_norm, show x - ε • u - x = -(ε • u) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hε.le]
        nlinarith
      simp only [Set.indicator_of_mem hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM₁ u) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (hgrad_bd _ hxu) (inv_nonneg.mpr hε.le))
        (by positivity) (by positivity)
    · have hu_norm : 1 < ‖u‖ := by simpa [mem_closedBall_zero_iff] using hu
      simp [fderiv_stdMollifier_eq_zero_of_lt one_pos hu_norm, Set.indicator_of_notMem hu]
  have hint_const : Integrable (fun u : V =>
      (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ x)) volume := by
    have hc : Continuous (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ x)) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_const).smul
        continuous_const
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) ?_)
    intro u hu
    rw [Function.mem_support] at hu
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hu (by simp [fderiv_stdMollifier_eq_zero_of_lt one_pos hlt])
  have hsub := integral_sub hint_pos hint_const
  simp_rw [← smul_sub] at hsub
  calc
    ∫ z : V, (fderiv ℝ (stdMollifier d ε) (x - z) v) • gradient ψ z
      = ∫ y : V, (fderiv ℝ (stdMollifier d ε) y v) • gradient ψ (x - y) := hshift
    _ = ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • (ε⁻¹ • gradient ψ (x - ε • u)) := hscale
    _ = ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) •
          (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x)) := by
        rw [hsub, hconst_zero, sub_zero]

private lemma linearMap_integral_stdMollifier_smul (H : V →L[ℝ] V) (v : V) :
    Integrable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • H (-u)) (volume : Measure V) ∧
      H v = ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • H (-u) := by
  have hint_H : Integrable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • H (-u)) volume := by
    have hc : Continuous (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • H (-u)) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_const).smul
        (H.continuous.comp continuous_neg)
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) ?_)
    intro u hu
    rw [Function.mem_support] at hu
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hu (by simp [fderiv_stdMollifier_eq_zero_of_lt one_pos hlt])
  have hsm : Integrable (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • u) volume := by
    have hc : Continuous (fun u : V => (fderiv ℝ (stdMollifier d 1) u v) • u) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_const).smul
        continuous_id
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) ?_)
    intro u hu
    rw [Function.mem_support] at hu
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hu (by simp [fderiv_stdMollifier_eq_zero_of_lt one_pos hlt])
  refine ⟨hint_H, ?_⟩
  have hint_H_comm := H.integral_comp_comm
    (show Integrable (fun u : V => -((fderiv ℝ (stdMollifier d 1) u v) • u)) volume from hsm.neg)
  have hid : (∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • H (-u)) =
      H (∫ u : V, -((fderiv ℝ (stdMollifier d 1) u v) • u)) := by
    rw [← hint_H_comm]
    congr 1; funext u
    simp [H.map_smul, H.map_neg, smul_neg]
  rw [hid, integral_neg, integral_fderiv_stdMollifier_smul (d := d) v, neg_neg]

private lemma ae_differentiableAt_shift_smul {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (x : V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ u ∂(volume : Measure V), DifferentiableAt ℝ ψ (x - ε • u) := by
  have h1 : ∀ᵐ y ∂(volume : Measure V), DifferentiableAt ℝ ψ (x - y) :=
    (measurePreserving_sub_left_euclidean x).quasiMeasurePreserving.ae
      (ae_differentiableAt_of_convexOn_univ hψ)
  exact (quasiMeasurePreserving_smul_euclidean hε.ne').ae h1

theorem tendsto_fderiv_mollifyGradient {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : x ∈ alexandrovSet ψ) :
    Tendsto (fun ε : ℝ => fderiv ℝ (mollifyGradient ψ ε) x) (𝓝[>] (0 : ℝ))
      (𝓝 (alexandrovHessian ψ x)) := by
  let H := alexandrovHessian ψ x
  obtain ⟨M₁, _, hM₁⟩ := global_fderiv_bound_stdMollifier (d := d) one_pos
  let V₁ : ℝ := ((volume : Measure V) (closedBall (0 : V) 1)).toReal
  let C₁ : ℝ := M₁ * V₁ + 1
  have hC₁ : 0 < C₁ := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have ho := Asymptotics.isLittleO_iff.mp
    (hasFDerivWithinAt_iff_isLittleO.mp (hasFDerivWithinAt_gradient_alexandrov hψ hx))
    (by positivity : 0 < δ / (2 * C₁))
  change {z : V | ‖gradient ψ z - gradient ψ x - H (z - x)‖ ≤ (δ / (2 * C₁)) * ‖z - x‖} ∈
    𝓝[{z | DifferentiableAt ℝ ψ z}] x at ho
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp ho
  refine ⟨min η 1, lt_min hη one_pos, fun {ε} hε_pos hε_lt => ?_⟩
  have hε_pos' : 0 < ε := hε_pos
  have hε_η : ε < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos'] at hε_lt
    exact hε_lt.trans_le (min_le_left _ _)
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (show (0 : ℝ) ≤ δ / 2 by positivity) fun v => ?_).trans_lt
    (by linarith)
  obtain ⟨hInt_H, hH_rep⟩ := linearMap_integral_stdMollifier_smul (d := d) H v
  have hsub_rep : (fderiv ℝ (mollifyGradient ψ ε) x - H) v =
      ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) •
        (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u)) := by
    rw [sub_apply, fderiv_mollifyGradient_apply_eq hψ hε_pos' x v, hH_rep]
    have hsub := integral_sub (integrable_fderiv_stdMollifier_smul_grad hψ hε_pos' x v) hInt_H
    simpa [smul_sub] using hsub.symm
  let Bnd : V → ℝ := Set.indicator (closedBall (0 : V) 1) (fun _ => (M₁ * (δ / (2 * C₁))) * ‖v‖)
  have hae_norm : ∀ᵐ u ∂(volume : Measure V),
      ‖(fderiv ℝ (stdMollifier d 1) u v) •
          (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u))‖ ≤ Bnd u := by
    filter_upwards [ae_differentiableAt_shift_smul hψ x hε_pos'] with u huD
    by_cases hu : u ∈ closedBall (0 : V) 1
    · have hun : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hx_mem : x - ε • u ∈ ball x η ∩ {z | DifferentiableAt ℝ ψ z} := by
        refine ⟨mem_ball_iff_norm.mpr ?_, huD⟩
        rw [show (x - ε • u) - x = -(ε • u) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hε_pos'.le]
        nlinarith
      have hb := hball hx_mem
      have hdiff_H : ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u) =
          ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x - H ((x - ε • u) - x)) := by
        rw [show (x - ε • u) - x = -(ε • u) by abel, H.map_neg, H.map_neg, H.map_smul]
        simp only [smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ hε_pos'.ne', one_smul]
      have hnorm_rhs : ‖ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u)‖ ≤ δ / (2 * C₁) := by
        rw [hdiff_H, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos'.le)]
        calc
          ε⁻¹ * ‖gradient ψ (x - ε • u) - gradient ψ x - H ((x - ε • u) - x)‖
            ≤ ε⁻¹ * ((δ / (2 * C₁)) * ‖(x - ε • u) - x‖) := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = ε⁻¹ * ((δ / (2 * C₁)) * (ε * ‖u‖)) := by
              rw [show (x - ε • u) - x = -(ε • u) by abel, norm_neg, norm_smul,
                Real.norm_of_nonneg hε_pos'.le]
          _ = (δ / (2 * C₁)) * ‖u‖ := by field_simp
          _ ≤ (δ / (2 * C₁)) * 1 := mul_le_mul_of_nonneg_left hun (by positivity)
          _ = δ / (2 * C₁) := mul_one _
      have hf_bd : ‖fderiv ℝ (stdMollifier d 1) u v‖ ≤ M₁ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM₁ u) (norm_nonneg _))
      simp only [Bnd, Set.indicator_of_mem hu, norm_smul]
      exact (mul_le_mul hf_bd hnorm_rhs (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · have hu_norm : 1 < ‖u‖ := by rwa [mem_closedBall_zero_iff, not_le] at hu
      simp [Bnd, fderiv_stdMollifier_eq_zero_of_lt one_pos hu_norm, Set.indicator_of_notMem hu]
  have hBnd_int : Integrable Bnd volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdiff_int : Integrable (fun u : V => ‖(fderiv ℝ (stdMollifier d 1) u v) •
      (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u))‖) volume := by
    refine (((integrable_fderiv_stdMollifier_smul_grad hψ hε_pos' x v).sub hInt_H).congr ?_).norm
    exact Eventually.of_forall fun u => by simp [smul_sub]
  calc
    ‖(fderiv ℝ (mollifyGradient ψ ε) x - H) v‖
      = ‖∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) •
          (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u))‖ := by rw [hsub_rep]
    _ ≤ ∫ u : V, ‖(fderiv ℝ (stdMollifier d 1) u v) •
          (ε⁻¹ • (gradient ψ (x - ε • u) - gradient ψ x) - H (-u))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : V, Bnd u :=
        integral_mono_ae hdiff_int hBnd_int hae_norm
    _ = ((M₁ * (δ / (2 * C₁))) * ‖v‖) * V₁ := by
        simp [Bnd, integral_indicator measurableSet_closedBall, Measure.real, V₁, mul_comm]
    _ = ((M₁ * V₁) / C₁) * (δ / 2) * ‖v‖ := by field_simp
    _ ≤ 1 * (δ / 2) * ‖v‖ := by
        gcongr
        rw [div_le_one hC₁]
        dsimp [C₁]; linarith
    _ = (δ / 2) * ‖v‖ := by ring

theorem tendsto_toMatrixEuclidean_fderiv_mollifyGradient {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : x ∈ alexandrovSet ψ) :
    Tendsto (fun ε : ℝ => toMatrixEuclidean (fderiv ℝ (mollifyGradient ψ ε) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (alexandrovMatrix ψ x)) := by
  let L : (V →L[ℝ] V) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := toMatrixEuclidean
      map_add' := fun A B => by ext i j; simp [toMatrixEuclidean]
      map_smul' := fun c A => by ext i j; simp [toMatrixEuclidean] }
  have hcont : Continuous toMatrixEuclidean := L.continuous_of_finiteDimensional
  change Tendsto (toMatrixEuclidean ∘ fun ε => fderiv ℝ (mollifyGradient ψ ε) x)
    (𝓝[>] (0 : ℝ)) (𝓝 (toMatrixEuclidean (alexandrovHessian ψ x)))
  exact (hcont.tendsto (alexandrovHessian ψ x)).comp (tendsto_fderiv_mollifyGradient hψ hx)

theorem tendsto_setIntegral_norm_mollifyGradient_sub {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {K : Set V} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ => ∫ x in K, ‖mollifyGradient ψ ε x - gradient ψ x‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_ball (0 : V)
  let R' := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right _ _
  have hK_ball : K ⊆ ball (0 : V) R' := hR_sub.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨M, _, hgrad_bd⟩ := convex_gradient_bound_on_ball hψ (0 : V) (R' + 1) (by positivity)
  let g_trunc : V → V := Set.indicator (closedBall (0 : V) (R' + 1)) (gradient ψ)
  have hg_int : Integrable g_trunc volume := by
    have hm : Measurable g_trunc :=
      (measurable_gradient (d := d)).indicator measurableSet_closedBall
    have hbd_int : Integrable (Set.indicator (closedBall (0 : V) (R' + 1)) (fun _ => M)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hbd_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : V) (R' + 1)
    · simpa [g_trunc, Set.indicator_of_mem hz] using hgrad_bd z hz
    · simp [g_trunc, Set.indicator_of_notMem hz]
  let conv : ℝ → V → V := fun ε => (stdMollifier d ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g_trunc
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have htr := Metric.tendsto_nhds.mp (tendsto_integral_norm_sub_translate_zero (d := d) hg_int)
    (δ / 2) (half_pos hδ)
  change {y : V | dist (∫ x : V, ‖g_trunc (x - y) - g_trunc x‖) 0 < δ / 2} ∈ 𝓝 (0 : V) at htr
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp htr
  refine ⟨min η 1, lt_min hη one_pos, fun {ε} hε_pos hε_lt => ?_⟩
  have hε : 0 < ε := hε_pos
  have hε_η : ε < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_lt
    exact hε_lt.trans_le (min_le_left _ _)
  have hconv_int : Integrable (conv ε) volume :=
    (integrable_stdMollifier (d := d) hε).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg_int
  have heq_on : Set.EqOn (fun x => ‖mollifyGradient ψ ε x - gradient ψ x‖)
      (fun x => ‖conv ε x - g_trunc x‖) K := by
    intro x hxK
    dsimp only
    have hx_norm : ‖x‖ < R' := mem_ball_zero_iff.mp (hK_ball hxK)
    have hgx : gradient ψ x = g_trunc x := by
      have hx_cb : x ∈ closedBall (0 : V) (R' + 1) :=
        mem_closedBall_zero_iff.mpr (by linarith)
      simp [g_trunc, Set.indicator_of_mem hx_cb]
    have hmx : mollifyGradient ψ ε x = conv ε x := by
      have hsub : mollifyGradient ψ ε x = ∫ y : V, stdMollifier d ε y • g_trunc (x - y) := by
        simp only [mollifyGradient]
        congr 1; funext y
        by_cases hy : ‖y‖ < ε
        · have hε_1 : ε < 1 := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_lt
            exact hε_lt.trans_le (min_le_right _ _)
          have hxy_cb : x - y ∈ closedBall (0 : V) (R' + 1) := by
            rw [mem_closedBall_zero_iff]
            calc
              ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ R' + 1 := by linarith
          simp [g_trunc, Set.indicator_of_mem hxy_cb]
        · push Not at hy
          simp [stdMollifier_eq_zero_of_norm_ge hε hy]
      rw [hsub]
      simp [conv, convolution_lsmul]
    rw [hmx, hgx]
  have hset_le : ∫ x in K, ‖mollifyGradient ψ ε x - gradient ψ x‖ ≤
      ∫ x : V, ‖conv ε x - g_trunc x‖ := by
    rw [setIntegral_congr_fun hK.measurableSet heq_on]
    exact setIntegral_le_integral (hconv_int.sub hg_int).norm (Eventually.of_forall fun x => norm_nonneg _)
  have herr_le : ∫ x : V, ‖conv ε x - g_trunc x‖ ≤ δ / 2 := by
    have hconv_bound := integral_norm_convolution_sub_le (d := d)
      (integrable_stdMollifier (d := d) hε) hg_int (integral_stdMollifier_eq_one hε)
    have hrhs_int : Integrable (fun y : V => stdMollifier d ε y * (δ / 2)) volume :=
      (integrable_stdMollifier (d := d) hε).mul_const _
    have hmono_int : ∫ y : V, ‖stdMollifier d ε y‖ * (∫ x : V, ‖g_trunc (x - y) - g_trunc x‖) ≤
        ∫ y : V, stdMollifier d ε y * (δ / 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) hrhs_int
        (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (stdMollifier_nonneg hε y)]
      by_cases hy : ‖y‖ < ε
      · have hy_eta : y ∈ ball (0 : V) η := mem_ball_zero_iff.mpr (hy.trans hε_η)
        have hlt : ∫ x : V, ‖g_trunc (x - y) - g_trunc x‖ < δ / 2 := by
          have h0 : 0 ≤ ∫ x : V, ‖g_trunc (x - y) - g_trunc x‖ :=
            integral_nonneg fun _ => norm_nonneg _
          simpa [Real.dist_eq, sub_zero, abs_of_nonneg h0] using hη_ball hy_eta
        exact mul_le_mul_of_nonneg_left hlt.le (stdMollifier_nonneg hε y)
      · push Not at hy
        simp [stdMollifier_eq_zero_of_norm_ge hε hy]
    calc
      ∫ x : V, ‖conv ε x - g_trunc x‖
        ≤ ∫ y : V, ‖stdMollifier d ε y‖ * (∫ x : V, ‖g_trunc (x - y) - g_trunc x‖) := hconv_bound
      _ ≤ ∫ y : V, stdMollifier d ε y * (δ / 2) := hmono_int
      _ = δ / 2 := by rw [integral_mul_const, integral_stdMollifier_eq_one hε, one_mul]
  have hnonneg : 0 ≤ ∫ x in K, ‖mollifyGradient ψ ε x - gradient ψ x‖ :=
    setIntegral_nonneg hK.measurableSet fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end

end SpaceTimeHWI.Analysis

end