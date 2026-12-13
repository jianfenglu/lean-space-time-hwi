/-
Canonical smooth radial mollifier on EuclideanSpace ℝ (Fin d), global bounds, and divergence identities.
-/
module

public import SpaceTimeHWI.Analysis.EnergyCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical radial mollifier and derivative integral identities

1. `measurePreserving_neg_euclidean` and `measurePreserving_sub_left_euclidean`.
2. `stdBump d` and normalized `stdMollifier d ε` built from `exists_smooth_energy_cutoff_profile`.
3. Uniform global bounds (`global_bound_stdMollifier`, `global_fderiv_bound_stdMollifier`) and scaling.
4. Translation-invariance derivative identities on `stdMollifier d 1`:
   - `integral_fderiv_stdMollifier_eq_zero`: `∫ u, fderiv ℝ (stdMollifier d 1) u v = 0`
   - `integral_fderiv_stdMollifier_smul`: `∫ u, (fderiv ℝ (stdMollifier d 1) u v) • u = -v`
-/

public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal ContDiff

namespace SpaceTimeHWI.Analysis

section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

theorem measurePreserving_neg_euclidean :
    MeasurePreserving (fun y : V => -y) (volume : Measure V) volume := by
  refine ⟨measurable_neg, ?_⟩
  have h1 : (fun y : V => (-1 : ℝ) • y) = fun y => -y := by
    funext y; simp
  have hmap := Measure.map_addHaar_smul (volume : Measure V) (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [h1] at hmap
  have hfac : |((-1 : ℝ) ^ Module.finrank ℝ V)⁻¹| = 1 := by
    rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one]
  simpa [hfac] using hmap

theorem measurePreserving_sub_left_euclidean (x : V) :
    MeasurePreserving (fun y : V => x - y) (volume : Measure V) volume := by
  have hsub : (fun y : V => x - y) = (fun y => x + y) ∘ (fun y => -y) := by
    funext y; simp [sub_eq_add_neg]
  rw [hsub]
  exact (measurePreserving_add_left (volume : Measure V) x).comp measurePreserving_neg_euclidean

theorem integral_sub_left_euclidean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x : V) (g : V → G) :
    ∫ y : V, g (x - y) = ∫ z : V, g z :=
  (measurePreserving_sub_left_euclidean x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding g

theorem quasiMeasurePreserving_smul_euclidean {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun y : V => c • y) (volume : Measure V) volume := by
  refine ⟨(measurable_const_smul c).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure V) hc]
  exact Measure.AbsolutelyContinuous.mk fun _ _ h => Measure.smul_absolutelyContinuous h

private noncomputable def stdCutoffProfile : ℝ → ℝ :=
  Classical.choose exists_smooth_energy_cutoff_profile

private lemma stdCutoffProfile_spec :
    ∃ C : ℝ, 0 ≤ C ∧ ContDiff ℝ ∞ stdCutoffProfile ∧ Antitone stdCutoffProfile ∧
      (∀ s, 0 ≤ stdCutoffProfile s ∧ stdCutoffProfile s ≤ 1) ∧
      (∀ s, s ≤ 1 → stdCutoffProfile s = 1) ∧ (∀ s, 2 ≤ s → stdCutoffProfile s = 0) ∧
      (∀ s, s < 1 ∨ 2 < s → deriv stdCutoffProfile s = 0) ∧
      (∀ s, |deriv stdCutoffProfile s| ≤ C) :=
  Classical.choose_spec exists_smooth_energy_cutoff_profile

/-- Canonical smooth radial bump supported in `ball 0 1` and equal to `1` on `closedBall 0 (1 / 2)`. -/
noncomputable def stdBump (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdCutoffProfile (4 * ⟪u, u⟫)

theorem stdBump_contDiff : ContDiff ℝ ∞ (stdBump d) := by
  have ⟨_, _, hχ, _, _, _, _, _, _⟩ := stdCutoffProfile_spec
  exact hχ.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

theorem stdBump_nonneg (u : V) : 0 ≤ stdBump d u :=
  (stdCutoffProfile_spec.choose_spec.2.2.2.1 (4 * ⟪u, u⟫)).1

theorem stdBump_le_one (u : V) : stdBump d u ≤ 1 :=
  (stdCutoffProfile_spec.choose_spec.2.2.2.1 (4 * ⟪u, u⟫)).2

theorem stdBump_eq_one_of_norm_le {u : V} (hu : ‖u‖ ≤ 1 / 2) : stdBump d u = 1 := by
  apply stdCutoffProfile_spec.choose_spec.2.2.2.2.1
  rw [real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u]

theorem stdBump_eq_zero_of_one_le_norm {u : V} (hu : 1 ≤ ‖u‖) : stdBump d u = 0 := by
  apply stdCutoffProfile_spec.choose_spec.2.2.2.2.2.1
  rw [real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u]

theorem integrable_stdBump : Integrable (stdBump d) (volume : Measure V) := by
  refine (stdBump_contDiff (d := d)).continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) ?_
  intro u hu
  rw [Function.mem_support] at hu
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hu (stdBump_eq_zero_of_one_le_norm hlt.le)

theorem integral_stdBump_pos : 0 < ∫ u : V, stdBump d u := by
  have hcb_pos : 0 < (volume : Measure V) (closedBall (0 : V) (1 / 2)) :=
    Metric.measure_closedBall_pos volume 0 (by positivity)
  have hcb_lt : (volume : Measure V) (closedBall (0 : V) (1 / 2)) < ⊤ :=
    measure_closedBall_lt_top
  have hvol_pos : 0 < ((volume : Measure V) (closedBall (0 : V) (1 / 2))).toReal :=
    ENNReal.toReal_pos hcb_pos.ne' hcb_lt.ne
  have hmono : ((volume : Measure V) (closedBall (0 : V) (1 / 2))).toReal ≤
      ∫ u in closedBall (0 : V) (1 / 2), stdBump d u := by
    have hconst : ((volume : Measure V) (closedBall (0 : V) (1 / 2))).toReal =
        ∫ _ in closedBall (0 : V) (1 / 2), (1 : ℝ) := by
      simp [Measure.real]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := hcb_lt.ne))
      (integrable_stdBump (d := d)).integrableOn measurableSet_closedBall fun u hu => ?_
    rw [mem_closedBall_zero_iff] at hu
    rw [stdBump_eq_one_of_norm_le hu]
  have hle : ∫ u in closedBall (0 : V) (1 / 2), stdBump d u ≤ ∫ u : V, stdBump d u :=
    setIntegral_le_integral (integrable_stdBump (d := d))
      (Eventually.of_forall (stdBump_nonneg (d := d)))
  linarith

/-- Normalized smooth mollifier supported on `ball 0 ε`. -/
noncomputable def stdMollifier (d : ℕ) (ε : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε ^ d * ∫ u : EuclideanSpace ℝ (Fin d), stdBump d u)⁻¹ * stdBump d (ε⁻¹ • y)

theorem stdMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (y : V) : 0 ≤ stdMollifier d ε y := by
  have hpos := integral_stdBump_pos (d := d)
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (stdBump_nonneg _)

theorem stdMollifier_contDiff (ε : ℝ) : ContDiff ℝ ∞ (stdMollifier d ε) :=
  contDiff_const.mul ((stdBump_contDiff (d := d)).comp (contDiff_id.const_smul ε⁻¹))

theorem stdMollifier_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {y : V} (hy : ε ≤ ‖y‖) :
    stdMollifier d ε y = 0 := by
  have hnorm : 1 ≤ ‖ε⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc
      1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hε.le)
  simp [stdMollifier, stdBump_eq_zero_of_one_le_norm hnorm]

theorem integrable_stdMollifier {ε : ℝ} (hε : 0 < ε) :
    Integrable (stdMollifier d ε) (volume : Measure V) := by
  refine (stdMollifier_contDiff (d := d) ε).continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ε) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hy (stdMollifier_eq_zero_of_norm_ge hε hlt.le)

theorem integral_stdMollifier_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ y : V, stdMollifier d ε y = 1 := by
  have hscale : ∫ y : V, stdBump d (ε⁻¹ • y) = ε ^ d * ∫ u : V, stdBump d u := by
    rw [Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure V)) (stdBump d) hε.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hpos : 0 < ε ^ d * ∫ u : V, stdBump d u :=
    mul_pos (pow_pos hε d) (integral_stdBump_pos (d := d))
  simp only [stdMollifier, integral_const_mul, hscale]
  exact inv_mul_cancel₀ hpos.ne'

theorem stdMollifier_scale {ε : ℝ} (hε : 0 < ε) (u : V) :
    stdMollifier d ε (ε • u) = ε⁻¹ ^ d * stdMollifier d 1 u := by
  have hpos := (integral_stdBump_pos (d := d)).ne'
  simp only [stdMollifier, one_pow, one_mul, inv_one, one_smul,
    smul_smul, inv_mul_cancel₀ hε.ne', mul_inv_rev, inv_pow]
  ring

theorem fderiv_stdMollifier_scale {ε : ℝ} (hε : 0 < ε) (u v : V) :
    fderiv ℝ (stdMollifier d ε) (ε • u) v = ε⁻¹ ^ d * ε⁻¹ * fderiv ℝ (stdMollifier d 1) u v := by
  let f : V → ℝ := fun x => ε⁻¹ ^ d * stdMollifier d 1 (ε⁻¹ • x)
  have hf_eq : stdMollifier d ε = f := by
    funext x
    have : x = ε • (ε⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    conv_lhs => rw [this]
    rw [stdMollifier_scale hε (ε⁻¹ • x)]
  have hdiff1 : DifferentiableAt ℝ (stdMollifier d 1) u :=
    ((stdMollifier_contDiff (d := d) 1).differentiable (by simp)) u
  have hs : HasFDerivAt (fun x : V => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ V) (ε • u) :=
    (hasFDerivAt_id (ε • u)).const_smul ε⁻¹
  have h2 : HasFDerivAt (stdMollifier d 1) (fderiv ℝ (stdMollifier d 1) u) (ε⁻¹ • (ε • u)) := by
    rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    exact hdiff1.hasFDerivAt
  have hchain : HasFDerivAt f
      (ε⁻¹ ^ d • ((fderiv ℝ (stdMollifier d 1) u).comp (ε⁻¹ • ContinuousLinearMap.id ℝ V)))
      (ε • u) := (h2.comp (ε • u) hs).const_mul (ε⁻¹ ^ d)
  rw [hf_eq, hchain.fderiv]
  simp [smul_eq_mul, mul_assoc]

theorem fderiv_stdMollifier_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) {y : V} (hy : ε < ‖y‖) :
    fderiv ℝ (stdMollifier d ε) y = 0 := by
  have hev : stdMollifier d ε =ᶠ[𝓝 y] (0 : V → ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact stdMollifier_eq_zero_of_norm_ge hε hz.le
  rw [hev.fderiv_eq]
  simp

theorem global_bound_stdMollifier {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : V, ‖stdMollifier d ε y‖ ≤ B := by
  let ρ := stdMollifier d ε
  have hcont : Continuous ρ := (stdMollifier_contDiff (d := d) ε).continuous
  obtain ⟨ymax, _, hymax⟩ := (isCompact_closedBall (0 : V) ε).exists_isMaxOn
    ⟨0, mem_closedBall_self hε.le⟩ hcont.continuousOn
  refine ⟨ρ ymax, stdMollifier_nonneg hε ymax, fun y => ?_⟩
  rw [Real.norm_of_nonneg (stdMollifier_nonneg hε y)]
  by_cases hy : ‖y‖ ≤ ε
  · exact hymax (mem_closedBall_zero_iff.mpr hy)
  · push Not at hy
    rw [stdMollifier_eq_zero_of_norm_ge hε hy.le]
    exact stdMollifier_nonneg hε ymax

theorem global_fderiv_bound_stdMollifier {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : V, ‖fderiv ℝ (stdMollifier d ε) y‖ ≤ M := by
  let ρ := stdMollifier d ε
  have hcont : Continuous (fun y : V => ‖fderiv ℝ ρ y‖) :=
    ((stdMollifier_contDiff (d := d) ε).continuous_fderiv (by simp)).norm
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : V) ε).exists_isMaxOn
    ⟨(0 : V), mem_closedBall_self hε.le⟩ hcont.continuousOn
  refine ⟨‖fderiv ℝ ρ y₀‖ + 1, by positivity, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ ε
  · exact (hy₀ (mem_closedBall_zero_iff.mpr hy)).trans (by linarith)
  · push Not at hy
    rw [fderiv_stdMollifier_eq_zero_of_lt hε hy, norm_zero]
    positivity

theorem integral_fderiv_stdMollifier_eq_zero (v : V) :
    ∫ u : V, fderiv ℝ (stdMollifier d 1) u v = 0 := by
  let ρ := stdMollifier d 1
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) one_pos
  let F : V → V → ℝ := fun x u => ρ (u + x)
  let F' : V → V →L[ℝ] ℝ := fun u => fderiv ℝ ρ u
  let bound : V → ℝ := Set.indicator (closedBall (0 : V) 2) (fun _ => M)
  have hbound_nn : ∀ u, 0 ≤ bound u := Set.indicator_nonneg fun _ _ => hM_nn
  have h_lip : ∀ u : V, LipschitzOnWith (Real.nnabs (bound u)) (F · u) (ball (0 : V) 1) := by
    intro u
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (hbound_nn u)]
    by_cases hu : u ∈ closedBall (0 : V) 2
    · have hmv : ∀ x ∈ univ, HasFDerivWithinAt (F · u) (fderiv ℝ ρ (u + x)) univ x := by
        intro x _
        have hd : DifferentiableAt ℝ ρ (u + x) :=
          ((stdMollifier_contDiff (d := d) 1).differentiable (by simp)) (u + x)
        exact (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add u)).hasFDerivWithinAt
      have hnb : ∀ x ∈ univ, ‖fderiv ℝ ρ (u + x)‖ ≤ M := fun x _ => hM (u + x)
      have hlip_u := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hmv hnb (mem_univ x₂) (mem_univ x₁)
      rw [Real.dist_eq, dist_eq_norm]
      dsimp only [bound]
      rw [Set.indicator_of_mem hu]
      simpa [F] using hlip_u
    · rw [mem_closedBall_zero_iff, not_le] at hu
      have hz1 : F x₁ u = 0 := by
        apply stdMollifier_eq_zero_of_norm_ge one_pos
        have htri : ‖u‖ - ‖x₁‖ ≤ ‖u + x₁‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le u (-x₁)
        have hx1n : ‖x₁‖ < 1 := mem_ball_zero_iff.mp hx₁
        linarith
      have hz2 : F x₂ u = 0 := by
        apply stdMollifier_eq_zero_of_norm_ge one_pos
        have htri : ‖u‖ - ‖x₂‖ ≤ ‖u + x₂‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le u (-x₂)
        have hx2n : ‖x₂‖ < 1 := mem_ball_zero_iff.mp hx₂
        linarith
      rw [hz1, hz2, dist_self]
      exact mul_nonneg (hbound_nn u) dist_nonneg
  have hF_meas : ∀ᶠ x in 𝓝 (0 : V), AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x =>
      ((stdMollifier_contDiff (d := d) 1).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    simpa [F] using integrable_stdMollifier (d := d) one_pos
  have hF'_meas : AEStronglyMeasurable F' volume :=
    ((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_diff : ∀ᵐ u ∂(volume : Measure V), HasFDerivAt (F · u) (F' u) 0 := by
    refine Eventually.of_forall fun u => ?_
    have hd : DifferentiableAt ℝ ρ u :=
      ((stdMollifier_contDiff (d := d) 1).differentiable (by simp)) u
    have h1 : HasFDerivAt (fun x : V => u + x) (ContinuousLinearMap.id ℝ V) 0 :=
      (hasFDerivAt_id (0 : V)).const_add u
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ (u + 0)) (u + 0) := by
      rw [add_zero]; exact hd.hasFDerivAt
    have heq : ((fderiv ℝ ρ (u + 0)).comp (ContinuousLinearMap.id ℝ V)) = F' u := by
      simp [F']
    rw [← heq]
    exact h2.comp (0 : V) h1
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (ball_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas
    (Eventually.of_forall h_lip) hbound_int h_diff
  have hconst : (fun x : V => ∫ u : V, F x u) = fun _ => (1 : ℝ) := by
    funext x
    calc
      ∫ u : V, ρ (u + x) = ∫ u : V, ρ u := integral_add_right_eq_self ρ x
      _ = 1 := integral_stdMollifier_eq_one one_pos
  rw [hconst] at hderiv
  have h0 : ∫ u : V, F' u = 0 := hderiv.unique (hasFDerivAt_const (1 : ℝ) (0 : V))
  rw [← ContinuousLinearMap.integral_apply hF'_int v, h0]
  rfl

theorem integral_fderiv_stdMollifier_smul (v : V) :
    ∫ u : V, (fderiv ℝ (stdMollifier d 1) u v) • u = -v := by
  let ρ := stdMollifier d 1
  obtain ⟨M, hM_nn, hM⟩ := global_fderiv_bound_stdMollifier (d := d) one_pos
  let G : V → V → V := fun x u => ρ (u + x) • u
  let G' : V → V →L[ℝ] V := fun u => (fderiv ℝ ρ u).smulRight u
  let bound : V → ℝ := Set.indicator (closedBall (0 : V) 2) (fun _ => 2 * M)
  have hbound_nn : ∀ u, 0 ≤ bound u := Set.indicator_nonneg fun _ _ => mul_nonneg two_pos.le hM_nn
  have h_lip : ∀ u : V, LipschitzOnWith (Real.nnabs (bound u)) (G · u) (ball (0 : V) 1) := by
    intro u
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (hbound_nn u)]
    by_cases hu : u ∈ closedBall (0 : V) 2
    · have hunorm : ‖u‖ ≤ 2 := mem_closedBall_zero_iff.mp hu
      have hmv : ∀ x ∈ univ, HasFDerivWithinAt (G · u) ((fderiv ℝ ρ (u + x)).smulRight u) univ x := by
        intro x _
        have hd : DifferentiableAt ℝ ρ (u + x) :=
          ((stdMollifier_contDiff (d := d) 1).differentiable (by simp)) (u + x)
        exact ((hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add u)).smul_const u).hasFDerivWithinAt
      have hnb : ∀ x ∈ univ, ‖(fderiv ℝ ρ (u + x)).smulRight u‖ ≤ 2 * M := by
        intro x _
        calc
          ‖(fderiv ℝ ρ (u + x)).smulRight u‖ = ‖fderiv ℝ ρ (u + x)‖ * ‖u‖ :=
            ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ M * 2 := mul_le_mul (hM _) hunorm (norm_nonneg _) hM_nn
          _ = 2 * M := by ring
      have hlip_u := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hmv hnb (mem_univ x₂) (mem_univ x₁)
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [bound]
      rw [Set.indicator_of_mem hu]
      exact hlip_u
    · rw [mem_closedBall_zero_iff, not_le] at hu
      have hz1 : G x₁ u = 0 := by
        have hx1n : ‖x₁‖ < 1 := mem_ball_zero_iff.mp hx₁
        have htri : ‖u‖ - ‖x₁‖ ≤ ‖u + x₁‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le u (-x₁)
        dsimp [G, ρ]
        rw [stdMollifier_eq_zero_of_norm_ge (ε := 1) one_pos (by linarith), zero_smul]
      have hz2 : G x₂ u = 0 := by
        have hx2n : ‖x₂‖ < 1 := mem_ball_zero_iff.mp hx₂
        have htri : ‖u‖ - ‖x₂‖ ≤ ‖u + x₂‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le u (-x₂)
        dsimp [G, ρ]
        rw [stdMollifier_eq_zero_of_norm_ge (ε := 1) one_pos (by linarith), zero_smul]
      rw [hz1, hz2, dist_self]
      exact mul_nonneg (hbound_nn u) dist_nonneg
  have hG_meas : ∀ᶠ x in 𝓝 (0 : V), AEStronglyMeasurable (G x) volume :=
    Eventually.of_forall fun x =>
      (((stdMollifier_contDiff (d := d) 1).continuous.comp (continuous_id.add continuous_const)).smul
        continuous_id).aestronglyMeasurable
  have hG_int : Integrable (G 0) volume := by
    have hcompact : HasCompactSupport (G 0) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) ?_
      intro u hu
      rw [Function.mem_support] at hu
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      push Not at hlt
      refine hu ?_
      change stdMollifier d 1 (u + 0) • u = 0
      rw [add_zero, stdMollifier_eq_zero_of_norm_ge (ε := 1) one_pos hlt.le, zero_smul]
    exact (((stdMollifier_contDiff (d := d) 1).continuous.comp (continuous_id.add continuous_const)).smul
      continuous_id).integrable_of_hasCompactSupport hcompact
  have hG'_meas : AEStronglyMeasurable G' volume := by
    have hc : Continuous G' :=
      ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
        ((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp))).clm_apply continuous_id
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_diff : ∀ᵐ u ∂(volume : Measure V), HasFDerivAt (G · u) (G' u) 0 := by
    refine Eventually.of_forall fun u => ?_
    have hd : DifferentiableAt ℝ ρ u :=
      ((stdMollifier_contDiff (d := d) 1).differentiable (by simp)) u
    have h1 : HasFDerivAt (fun x : V => u + x) (ContinuousLinearMap.id ℝ V) 0 :=
      (hasFDerivAt_id (0 : V)).const_add u
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ (u + 0)) (u + 0) := by
      rw [add_zero]; exact hd.hasFDerivAt
    have heq : ((fderiv ℝ ρ (u + 0)).comp (ContinuousLinearMap.id ℝ V)).smulRight u = G' u := by
      simp [G']
    rw [← heq]
    exact (h2.comp (0 : V) h1).smul_const u
  obtain ⟨hG'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (ball_mem_nhds 0 one_pos) hG_meas hG_int hG'_meas
    (Eventually.of_forall h_lip) hbound_int h_diff
  let c : V := ∫ z : V, ρ z • z
  have hint_id : (fun x : V => ∫ u : V, G x u) = fun x => c - x := by
    funext x
    have hc_int : Integrable (fun z : V => ρ z • z) volume := by
      simpa [G] using hG_int
    have hx_int : Integrable (fun z : V => ρ z • x) volume :=
      (integrable_stdMollifier (d := d) one_pos).smul_const x
    have hrewrite : (fun u : V => ρ (u + x) • u) = fun u => ρ (u + x) • ((u + x) - x) := by
      funext u; rw [add_sub_cancel_right]
    calc
      ∫ u : V, G x u = ∫ u : V, ρ (u + x) • ((u + x) - x) := by
          simp only [G]; rw [hrewrite]
      _ = ∫ z : V, ρ z • (z - x) := integral_add_right_eq_self (fun z => ρ z • (z - x)) x
      _ = ∫ z : V, (ρ z • z - ρ z • x) := by
          congr 1; funext z; rw [smul_sub]
      _ = c - ∫ z : V, ρ z • x := integral_sub hc_int hx_int
      _ = c - (∫ z : V, ρ z) • x := by rw [integral_smul_const]
      _ = c - x := by rw [integral_stdMollifier_eq_one one_pos, one_smul]
  rw [hint_id] at hderiv
  have hneg_id : HasFDerivAt (fun x : V => c - x) (-ContinuousLinearMap.id ℝ V) 0 := by
    simpa using (hasFDerivAt_id (0 : V)).const_sub c
  have h0 : ∫ u : V, G' u = -ContinuousLinearMap.id ℝ V := hderiv.unique hneg_id
  change ∫ u : V, (G' u) v = -v
  rw [← ContinuousLinearMap.integral_apply hG'_int v, h0]
  rfl

end

end SpaceTimeHWI.Analysis

end