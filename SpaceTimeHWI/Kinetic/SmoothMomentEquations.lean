/-
Classical PDE moment equations and regularity for smooth compact perturbations (Lemma 4.2).
-/
module

public import SpaceTimeHWI.Analysis.Semiconvex
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import SpaceTimeHWI.Probability.ConditionalGaussian
public import SpaceTimeHWI.Probability.Gibbs
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import SpaceTimeHWI.Transport.ConvexStressIBP
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth perturbation moment equations (`eq:moment-equations`)

Under the hypotheses of Lemma 4.2 (`arXiv:2611.04831v2`, lines 858–916), this file
derives:

1. Linear gradient growth and quadratic potential bounds from `‖∇²U‖_∞ ≤ M_U`.
2. `ContDiff ℝ ∞` smoothness and under-the-integral `fderiv` differentiation for
   velocity integrals with uniform compact velocity support.
3. Higher Gaussian moments and coordinate Gaussian covariance `∫ v_i v_k dφ = δ_{ik}`.
4. Pointwise classical divergence `classicalDivPhase J = 0` from `HasWeakDivergenceZero`.
5. Smoothness, compact support, conditional Gaussian moment identification, the
   spatial weak continuity equation, the pointwise momentum / material acceleration
   identity, and the global trace/divergence bounds needed by `convex_displacement_stress_ibp_le`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open scoped ENNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Matrix BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

section PotentialBounds

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A uniform bound on the second Fréchet derivative of `U` implies linear growth of `gradient U`. -/
theorem norm_gradient_le_of_hessian_bdd {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {M_U : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U) :
    0 ≤ M_U ∧ ∀ x : V, ‖gradient U x‖ ≤ ‖gradient U 0‖ + M_U * ‖x‖ := by
  have hM_nn : 0 ≤ M_U := (norm_nonneg (fderiv ℝ (fderiv ℝ U) 0)).trans (hM_U 0)
  refine ⟨hM_nn, fun x => ?_⟩
  have hfU : ContDiff ℝ 1 (fderiv ℝ U) := ((contDiff_infty_iff_fderiv.mp hU).2).of_le (by simp)
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hfU.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    (fun y _ => hM_U y) (mem_univ (0 : V)) (mem_univ x)
  have hgrad_norm : ∀ y : V, ‖gradient U y‖ = ‖fderiv ℝ U y‖ := by
    intro y
    change ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ U y)‖ = ‖fderiv ℝ U y‖
    exact LinearIsometryEquiv.norm_map _ _
  have hsub : ‖gradient U x‖ - ‖gradient U 0‖ ≤ ‖gradient U x - gradient U 0‖ :=
    norm_sub_norm_le _ _
  have hsub_fd : ‖gradient U x - gradient U 0‖ = ‖fderiv ℝ U x - fderiv ℝ U 0‖ := by
    change ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ U x) -
      (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ U 0)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [sub_zero] at hlip
  linarith

/-- A uniform bound on the second Fréchet derivative of `U` implies `|U x| ≤ C * (1 + ‖x‖²)`. -/
theorem abs_potential_le_of_hessian_bdd {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {M_U : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U) :
    ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ x : V, |U x| ≤ C_U * (1 + ‖x‖ ^ 2) := by
  have hM_nn : 0 ≤ M_U := (norm_nonneg (fderiv ℝ (fderiv ℝ U) 0)).trans (hM_U 0)
  have hK_low : ∀ x v : V, (-M_U) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v := by
    intro x v
    have h1 : ‖fderiv ℝ (fderiv ℝ U) x v v‖ ≤ M_U * ‖v‖ ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ U) x v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ U) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ U) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_U * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM_U x) (norm_nonneg _))
              (norm_nonneg _)
        _ = M_U * ‖v‖ ^ 2 := by ring
    have hneg := neg_le_of_neg_le ((abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).1)
    linarith [hneg]
  have hK_neg : ∀ x v : V, (-M_U) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (-U)) x v v := by
    intro x v
    have hU_diff : Differentiable ℝ U := hU.differentiable (by simp)
    have hfd_eq : fderiv ℝ (-U) = -fderiv ℝ U := by
      ext y w
      change (fderiv ℝ (-U) y) w = -(fderiv ℝ U y w)
      rw [(hU_diff y).hasFDerivAt.neg.fderiv, neg_apply]
    have hfd2_eq : fderiv ℝ (fderiv ℝ (-U)) x = -fderiv ℝ (fderiv ℝ U) x := by
      rw [hfd_eq]
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ U) x :=
        ((contDiff_infty_iff_fderiv.mp hU).2.differentiable (by simp)) x
      exact hfd_diff.hasFDerivAt.neg.fderiv
    rw [hfd2_eq, neg_apply, neg_apply]
    have h1 : ‖fderiv ℝ (fderiv ℝ U) x v v‖ ≤ M_U * ‖v‖ ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ U) x v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ U) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ U) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_U * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM_U x) (norm_nonneg _))
              (norm_nonneg _)
        _ = M_U * ‖v‖ ^ 2 := by ring
    linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).2]
  have hlow := quadratic_lower_bound_of_hessian_lower_bound (hU.of_le (by simp)) hK_low 0
  have hup := quadratic_lower_bound_of_hessian_lower_bound (hU.neg.of_le (by simp)) hK_neg 0
  let C_U : ℝ := |U 0| + ‖fderiv ℝ U 0‖ + M_U / 2 + 1
  have hC_nn : 0 ≤ C_U := by dsimp [C_U]; positivity
  refine ⟨C_U, hC_nn, fun x => ?_⟩
  have hl := hlow x
  have hu := hup x
  simp only [sub_zero] at hl hu
  change -U 0 + (fderiv ℝ (-U) 0) x + -M_U / 2 * ‖x‖ ^ 2 ≤ -U x at hu
  have hfd_neg : fderiv ℝ (-U) 0 x = -fderiv ℝ U 0 x := by
    rw [(hU.differentiable (by simp) 0).hasFDerivAt.neg.fderiv, neg_apply]
  rw [hfd_neg] at hu
  have hlin : |fderiv ℝ U 0 x| ≤ ‖fderiv ℝ U 0‖ * ‖x‖ := by
    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ U 0) x
  have hlin1 := (abs_le.mp hlin).1
  have hlin2 := (abs_le.mp hlin).2
  have hU01 := (abs_le.mp (le_rfl : |U 0| ≤ |U 0|)).1
  have hU02 := (abs_le.mp (le_rfl : |U 0| ≤ |U 0|)).2
  have hnorm : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  rw [abs_le]
  constructor
  · have hstep : -(|U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + M_U / 2 * ‖x‖ ^ 2) ≤ U x := by linarith
    have hbd : |U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + M_U / 2 * ‖x‖ ^ 2 ≤ C_U * (1 + ‖x‖ ^ 2) := by
      dsimp [C_U]
      nlinarith [abs_nonneg (U 0), norm_nonneg (fderiv ℝ U 0), sq_nonneg ‖x‖]
    linarith
  · have hstep : U x ≤ |U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + M_U / 2 * ‖x‖ ^ 2 := by linarith
    have hbd : |U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + M_U / 2 * ‖x‖ ^ 2 ≤ C_U * (1 + ‖x‖ ^ 2) := by
      dsimp [C_U]
      nlinarith [abs_nonneg (U 0), norm_nonneg (fderiv ℝ U 0), sq_nonneg ‖x‖]
    linarith

end PotentialBounds

section ParametricCompactVel

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

omit [FiniteDimensional ℝ E] in
/-- Parametric `HasFDerivAt` under a finite measure on `V` for smooth integrands vanishing
outside a fixed velocity ball `closedBall 0 R`. -/
theorem hasFDerivAt_integral_of_compact_vel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {κ : Measure V} [IsFiniteMeasure κ] {R : ℝ}
    {ψ : E × V → F} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ p : E, ∀ v : V, R < ‖v‖ → ψ (p, v) = 0) (p₀ : E) :
    HasFDerivAt (fun q : E => ∫ v : V, ψ (q, v) ∂κ)
      (∫ v : V, (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V) ∂κ) p₀ := by
  let k : Set V := closedBall (0 : V) R
  have hk_comp : IsCompact k := isCompact_closedBall (0 : V) R
  have hk_meas : MeasurableSet k := measurableSet_closedBall
  have hk_fin : κ k ≠ ⊤ := measure_ne_top κ k
  have hF_eq : ∀ q : E, (∫ v : V, ψ (q, v) ∂κ) = ∫ v in k, ψ (q, v) ∂κ := by
    intro q
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [mem_closedBall_zero_iff, not_le] at hv
    exact hsupp q v hv
  have hF_deriv_eq : ∀ q : E, ∀ v : V,
      fderiv ℝ (fun y : E => ψ (y, v)) q =
        (fderiv ℝ ψ (q, v)).comp (ContinuousLinearMap.inl ℝ E V) := by
    intro q v
    have hinl : HasFDerivAt (fun y : E => (y, v)) (ContinuousLinearMap.inl ℝ E V) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) v q)
    have hcomp : HasFDerivAt (fun y : E => ψ (y, v))
        ((fderiv ℝ ψ (q, v)).comp (ContinuousLinearMap.inl ℝ E V)) q :=
      (hψ.differentiable (by simp) (q, v)).hasFDerivAt.comp q hinl
    exact hcomp.fderiv
  have hF1 : ContinuousOn (fun p : E × V => ψ (p.1, p.2)) (univ ×ˢ k) :=
    hψ.continuous.continuousOn
  have hF2 : ∀ v ∈ k, DifferentiableOn ℝ (fun q : E => ψ (q, v)) univ := fun v _ =>
    (hψ.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const v))
      |>.differentiableOn
  have hF3 : ContinuousOn (fun p : E × V => fderiv ℝ (fun q : E => ψ (q, p.2)) p.1) (univ ×ˢ k) := by
    have heq : (fun p : E × V => fderiv ℝ (fun q : E => ψ (q, p.2)) p.1) =
        fun p => (fderiv ℝ ψ p).comp (ContinuousLinearMap.inl ℝ E V) := by
      funext p
      exact hF_deriv_eq p.1 p.2
    rw [heq]
    have hfd_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
    exact ((ContinuousLinearMap.compL ℝ E (E × V) F).continuous.comp hfd_cont |>.clm_apply
      continuous_const).continuousOn
  have hres := hasFDerivAt_integral_of_continuousOn_fderiv (μ := κ) (F := fun q v => ψ (q, v))
    (x₀ := p₀) univ_mem hk_comp hk_meas hk_fin Subset.rfl hF1 hF2 hF3
  have h_out : ∀ q : E, ∀ v ∉ k, (fderiv ℝ ψ (q, v)).comp (ContinuousLinearMap.inl ℝ E V) = 0 := by
    intro q v hv
    rw [← hF_deriv_eq q v]
    have hzero : (fun y : E => ψ (y, v)) = 0 := funext fun y =>
      hsupp y v (by simpa [k, mem_closedBall_zero_iff, not_le] using hv)
    rw [hzero]
    simp
  have hD_eq : (∫ v in k, fderiv ℝ (fun q => ψ (q, v)) p₀ ∂κ) =
      ∫ v : V, (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V) ∂κ := by
    rw [setIntegral_congr_fun hk_meas fun v _ => hF_deriv_eq p₀ v]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => h_out p₀ v hv
  simp_rw [← hF_eq, hD_eq] at hres
  exact hres

omit [FiniteDimensional ℝ E] in
/-- Derivative evaluation formula under a finite measure on `V`. -/
theorem fderiv_integral_of_compact_vel_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {κ : Measure V} [IsFiniteMeasure κ] {R : ℝ}
    {ψ : E × V → F} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ p : E, ∀ v : V, R < ‖v‖ → ψ (p, v) = 0) (p₀ u : E) :
    fderiv ℝ (fun q : E => ∫ v : V, ψ (q, v) ∂κ) p₀ u =
      ∫ v : V, fderiv ℝ ψ (p₀, v) (u, 0) ∂κ := by
  have hfd := hasFDerivAt_integral_of_compact_vel (κ := κ) hψ hsupp p₀
  rw [hfd.fderiv]
  have hint : Integrable (fun v : V => (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V)) κ := by
    have hcont : Continuous (fun v : V => (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V)) :=
      ((ContinuousLinearMap.compL ℝ E (E × V) F).continuous.comp
        ((hψ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))).clm_apply
        continuous_const
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image hcont.norm.continuousOn
    refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ closedBall (0 : V) R
    · exact (hC ⟨v, hv, rfl⟩).trans (le_max_left _ _)
    · have hzero : (fun y : E => ψ (y, v)) = 0 := funext fun y =>
        hsupp y v (by simpa [mem_closedBall_zero_iff, not_le] using hv)
      have hfd_v : (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V) = 0 := by
        have hinl : HasFDerivAt (fun y : E => (y, v)) (ContinuousLinearMap.inl ℝ E V) p₀ :=
          (hasFDerivAt_id (𝕜 := ℝ) p₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) v p₀)
        have hcomp : HasFDerivAt (fun y : E => ψ (y, v))
            ((fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V)) p₀ :=
          (hψ.differentiable (by simp) (p₀, v)).hasFDerivAt.comp p₀ hinl
        have h1 : fderiv ℝ (fun y : E => ψ (y, v)) p₀ =
            (fderiv ℝ ψ (p₀, v)).comp (ContinuousLinearMap.inl ℝ E V) := hcomp.fderiv
        rw [← h1, hzero]
        simp
      rw [hfd_v, norm_zero]
      exact le_max_right _ _
  rw [ContinuousLinearMap.integral_apply hint u]
  rfl

private theorem contDiff_n_integral_of_compact_vel (n : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {κ : Measure V} [IsFiniteMeasure κ] {R : ℝ}
      {ψ : E × V → F}, ContDiff ℝ ∞ ψ → (∀ p : E, ∀ v : V, R < ‖v‖ → ψ (p, v) = 0) →
      ContDiff ℝ n (fun q : E => ∫ v : V, ψ (q, v) ∂κ) := by
  induction n with
  | zero =>
      intro F _ _ _ κ _ R ψ hψ hsupp
      rw [Nat.cast_zero, contDiff_zero]
      rw [continuous_iff_continuousAt]
      intro p₀
      have hball : closedBall p₀ 1 ∈ 𝓝 p₀ := closedBall_mem_nhds p₀ one_pos
      have hcomp_prod : IsCompact (closedBall p₀ 1 ×ˢ closedBall (0 : V) R) :=
        (isCompact_closedBall p₀ 1).prod (isCompact_closedBall (0 : V) R)
      obtain ⟨C, hC⟩ := hcomp_prod.bddAbove_image hψ.continuous.norm.continuousOn
      refine continuousAt_of_dominated (bound := fun _ => max C 0) ?_ ?_ (integrable_const _) ?_
      · refine Filter.eventually_of_mem hball fun q _ =>
          (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Filter.eventually_of_mem hball fun q hq => Eventually.of_forall fun v => ?_
        by_cases hv : v ∈ closedBall (0 : V) R
        · exact (hC ⟨(q, v), ⟨hq, hv⟩, rfl⟩).trans (le_max_left _ _)
        · rw [mem_closedBall_zero_iff, not_le] at hv
          rw [hsupp q v hv, norm_zero]
          exact le_max_right _ _
      · exact Eventually.of_forall fun v =>
          (hψ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  | succ n ih =>
      intro F _ _ _ κ _ R ψ hψ hsupp
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      have hdiff : Differentiable ℝ (fun q : E => ∫ v : V, ψ (q, v) ∂κ) := fun p₀ =>
        (hasFDerivAt_integral_of_compact_vel hψ hsupp p₀).differentiableAt
      refine ⟨hdiff, fun h => by simp at h, fun u => ?_⟩
      let ψ' : E × V → F := fun p => fderiv ℝ ψ p (u, 0)
      have hψ' : ContDiff ℝ ∞ ψ' :=
        ((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const
      have hsupp' : ∀ p : E, ∀ v : V, R < ‖v‖ → ψ' (p, v) = 0 := by
        intro p v hv
        have hzero : (fun y : E => ψ (y, v)) = 0 := funext fun y => hsupp y v hv
        have hinl : HasFDerivAt (fun y : E => (y, v)) (ContinuousLinearMap.inl ℝ E V) p :=
          (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) v p)
        have hcomp : HasFDerivAt (fun y : E => ψ (y, v))
            ((fderiv ℝ ψ (p, v)).comp (ContinuousLinearMap.inl ℝ E V)) p :=
          (hψ.differentiable (by simp) (p, v)).hasFDerivAt.comp p hinl
        have h1 : fderiv ℝ (fun y : E => ψ (y, v)) p u = ψ' (p, v) := by
          change fderiv ℝ (fun y : E => ψ (y, v)) p u = fderiv ℝ ψ (p, v) (u, 0)
          rw [hcomp.fderiv]
          rfl
        rw [← h1, hzero]
        simp
      have heq : (fun p₀ : E => fderiv ℝ (fun q : E => ∫ v : V, ψ (q, v) ∂κ) p₀ u) =
          fun p₀ => ∫ v : V, ψ' (p₀, v) ∂κ :=
        funext fun p₀ => fderiv_integral_of_compact_vel_apply hψ hsupp p₀ u
      rw [heq]
      exact ih hψ' hsupp'

/-- Smoothness (`ContDiff ℝ ∞`) of parametric integrals with uniform compact velocity support. -/
theorem contDiff_integral_of_compact_vel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {κ : Measure V} [IsFiniteMeasure κ] {R : ℝ}
    {ψ : E × V → F} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ p : E, ∀ v : V, R < ‖v‖ → ψ (p, v) = 0) :
    ContDiff ℝ ∞ (fun q : E => ∫ v : V, ψ (q, v) ∂κ) :=
  contDiff_infty.mpr fun n => contDiff_n_integral_of_compact_vel n hψ hsupp

end ParametricCompactVel

section GaussianAndWeakDiv

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Any polynomial norm power multiplied by `stdGaussianPDFReal` is Lebesgue integrable on `V`. -/
theorem integrable_pow_norm_mul_stdGaussianPDFReal (k : ℕ) :
    Integrable (fun v : V => ‖v‖ ^ k * stdGaussianPDFReal v) volume := by
  have hexp_int : Integrable (fun v : V => Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
    refine h.re.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [zero_mul, add_zero, RCLike.re_to_complex,
      show (-(1 / 4 : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) = ((-(1 / 4 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_ofReal_re]
  let m : ℕ := k + 1
  let c : ℝ := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹
  let C : ℝ := c * (4 : ℝ) ^ m * (m.factorial : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hcont : Continuous (fun v : V => ‖v‖ ^ k * stdGaussianPDFReal v) :=
    (continuous_norm.pow k).mul contDiff_stdGaussianPDFReal.continuous
  refine (hexp_int.const_mul (max C c)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hnn : 0 ≤ ‖v‖ ^ k * stdGaussianPDFReal v :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (stdGaussianPDFReal_nonneg v)
  rw [Real.norm_of_nonneg hnn]
  have hpoly : ‖v‖ ^ (2 * m) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by
    have hexp_tay := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) (by positivity) m
    have hpow : ((1 / 4 : ℝ) * ‖v‖ ^ 2) ^ m = ‖v‖ ^ (2 * m) / (4 : ℝ) ^ m := by
      rw [mul_pow, div_pow, one_pow, ← pow_mul, mul_comm 2 m]
      ring
    rw [hpow] at hexp_tay
    have hpos_m : 0 < (4 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
    calc ‖v‖ ^ (2 * m)
        = (‖v‖ ^ (2 * m) / (4 : ℝ) ^ m / (m.factorial : ℝ)) * ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
            field_simp
      _ ≤ Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * ((4 : ℝ) ^ m * (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_tay (by positivity)
      _ = (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by ring
  by_cases hv1 : ‖v‖ ≤ 1
  · have h1 : ‖v‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hv1
    have h2 : stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    have h3 : Real.exp (-(‖v‖ ^ 2) / 2) ≤ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖v‖])
    calc ‖v‖ ^ k * stdGaussianPDFReal v
        ≤ 1 * (c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) :=
          mul_le_mul h1 (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hc_nn)
            (stdGaussianPDFReal_nonneg v) zero_le_one
      _ = c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := one_mul _
      _ ≤ max C c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [not_le] at hv1
    have hk_le : ‖v‖ ^ k ≤ ‖v‖ ^ (2 * m) :=
      pow_le_pow_right₀ hv1.le (by dsimp [m]; omega)
    have h2 : stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    have hexp_mul : Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * Real.exp (-(‖v‖ ^ 2) / 2) =
        Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖v‖ ^ k * stdGaussianPDFReal v
        ≤ ‖v‖ ^ (2 * m) * (c * Real.exp (-(‖v‖ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_right hk_le (stdGaussianPDFReal_nonneg v)
      _ ≤ ((4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2)) *
            (c * Real.exp (-(‖v‖ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_right hpoly (stdGaussianPDFReal_nonneg v)
      _ = C * (Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * Real.exp (-(‖v‖ ^ 2) / 2)) := by
          dsimp [C]; ring
      _ = C * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by rw [hexp_mul]
      _ ≤ max C c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Exact coordinate covariance matrix of the standard Gaussian on `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_coord_mul_stdGaussian (i j : Fin d) :
    ∫ v : V, v i * v j ∂(stdGaussian V) = if i = j then 1 else 0 := by
  let e : V := EuclideanSpace.single j (1 : ℝ)
  have hv_e : ∀ v : V, ⟪v, e⟫ = v j := fun v => by
    dsimp [e]
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have h1 : Integrable (fun v : V => fderiv ℝ (fun w : V => w i) v e * stdGaussianPDFReal v) volume := by
    have hconst : (fun v : V => fderiv ℝ (fun w : V => w i) v e * stdGaussianPDFReal v) =
        fun v => (if i = j then (1 : ℝ) else 0) * stdGaussianPDFReal v := by
      funext v
      have hfd : fderiv ℝ (fun w : V => w i) v = (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
      rw [hfd]
      simp [e, PiLp.single_apply]
    rw [hconst]
    exact integrable_stdGaussianPDFReal.const_mul _
  have h2 : Integrable (fun v : V => v i * fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v e) volume := by
    have heq : (fun v : V => v i * fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v e) =
        fun v => -(v i * v j * stdGaussianPDFReal v) := by
      funext v
      rw [fderiv_stdGaussianPDFReal_apply, hv_e]
      ring
    rw [heq]
    refine ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
          contDiff_stdGaussianPDFReal.continuous).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)).neg
    have hvi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    have hvj : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
    change ‖v i * v j * stdGaussianPDFReal v‖ ≤ ‖v‖ ^ 2 * stdGaussianPDFReal v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
    exact mul_le_mul_of_nonneg_right
      (by calc |v i| * |v j| ≤ ‖v‖ * ‖v‖ := mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
        _ = ‖v‖ ^ 2 := (sq _).symm)
      (stdGaussianPDFReal_nonneg v)
  have h3 : Integrable (fun v : V => v i * stdGaussianPDFReal v) volume := by
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).mono'
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        contDiff_stdGaussianPDFReal.continuous).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have hvi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v), pow_one]
    exact mul_le_mul_of_nonneg_right hvi (stdGaussianPDFReal_nonneg v)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun _ _ => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt)
    (fun v _ => contDiff_stdGaussianPDFReal.differentiable (by simp) v)
  have hLHS : (∫ v : V, v i * fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v e) =
      - ∫ v : V, v i * v j ∂(stdGaussian V) := by
    rw [← setIntegral_univ (f := fun v : V => v i * v j) (μ := stdGaussian V),
      setIntegral_stdGaussian_eq MeasurableSet.univ (fun v : V => v i * v j)]
    simp only [Measure.restrict_univ, smul_eq_mul]
    rw [← integral_neg]
    congr 1
    funext v
    rw [fderiv_stdGaussianPDFReal_apply, hv_e]
    ring
  have hRHS : (∫ v : V, fderiv ℝ (fun w : V => w i) v e * stdGaussianPDFReal v) =
      if i = j then 1 else 0 := by
    have hconst : (fun v : V => fderiv ℝ (fun w : V => w i) v e * stdGaussianPDFReal v) =
        fun v => (if i = j then (1 : ℝ) else 0) * stdGaussianPDFReal v := by
      funext v
      have hfd : fderiv ℝ (fun w : V => w i) v = (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
      rw [hfd]
      simp [e, PiLp.single_apply]
    rw [hconst, integral_const_mul]
    have hmass : ∫ v : V, stdGaussianPDFReal v = 1 := by
      have h := setIntegral_stdGaussian_eq (ι := Fin d) MeasurableSet.univ (fun _ : V => (1 : ℝ))
      simpa [probReal_univ] using h.symm
    rw [hmass, mul_one]
  linarith

private lemma euclidean_eq_sum_single (y : V) :
    (∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ)) = y := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Classical phase-space divergence of a differentiable current `J : Z → Z`. -/
@[expose] noncomputable def classicalDivPhase (J : Z → Z) (p : Z) : ℝ :=
  fderiv ℝ (fun q : Z => (J q).1) p (1, (0, 0)) +
    ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) +
    ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ)))

attribute [local instance] phaseVolume_isAddHaarMeasure

private instance pMeasurableAdd : MeasurableAdd P where
  measurable_const_add _ := (continuous_const.add continuous_id).measurable
  measurable_add_const _ := (continuous_id.add continuous_const).measurable

private instance zVolume_isAddHaarMeasure : (volume : Measure Z).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure P)

private lemma fderiv_comp_inl_apply {c : Z → ℝ} (_hc : Differentiable ℝ c) (p : Z) (y : Z) :
    fderiv ℝ c p y =
      y.1 * fderiv ℝ c p (1, (0, 0)) +
      ∑ i : Fin d, y.2.1 i * fderiv ℝ c p (0, (EuclideanSpace.single i (1 : ℝ), 0)) +
      ∑ i : Fin d, y.2.2 i * fderiv ℝ c p (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
  have hy : y = y.1 • ((1 : ℝ), ((0 : V), (0 : V))) +
      (∑ i : Fin d, y.2.1 i • ((0 : ℝ), (EuclideanSpace.single i (1 : ℝ), (0 : V)))) +
      (∑ i : Fin d, y.2.2 i • ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ)))) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero,
        Prod.fst_sum, Finset.sum_const_zero, add_zero]
    · apply Prod.ext
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_zero,
          Prod.snd_sum, Prod.fst_sum, Finset.sum_const_zero, add_zero, zero_add,
          euclidean_eq_sum_single y.2.1]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, Prod.snd_sum, Finset.sum_const_zero,
          zero_add, euclidean_eq_sum_single y.2.2]
  conv_lhs => rw [hy]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

private lemma integrable_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- A `C¹` current with zero weak divergence on an open set `Ω` has zero classical phase divergence
at every point of `Ω`. -/
theorem classicalDivPhase_eq_zero_of_hasWeakDivergenceZero {Ω : Opens Z} {J : Z → Z}
    (hJ : ContDiff ℝ 1 J) (hdiv : HasWeakDivergenceZero Ω volume J) :
    ∀ p ∈ Ω, classicalDivPhase J p = 0 := by
  have hdiv_cont : Continuous (classicalDivPhase J) := by
    have hJ1 : ContDiff ℝ 1 (fun q : Z => (J q).1) := contDiff_fst.comp hJ
    refine (((hJ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).add ?_).add ?_
    · refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hc : ContDiff ℝ 1 (fun q : Z => (J q).2.1 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp hJ))
      exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hc : ContDiff ℝ 1 (fun q : Z => (J q).2.2 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp hJ))
      exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h_pair : ∀ (φ : Z → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ p : Z, φ p * classicalDivPhase J p = 0 := by
    intro φ hφ hsupp hsub
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hsupp, hsub⟩
    have hweak := hdiv.2 ψ
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hJ1 : ContDiff ℝ 1 (fun q : Z => (J q).1) := contDiff_fst.comp hJ
    have hJx : ∀ i : Fin d, ContDiff ℝ 1 (fun q : Z => (J q).2.1 i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp hJ))
    have hJv : ∀ i : Fin d, ContDiff ℝ 1 (fun q : Z => (J q).2.2 i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp hJ))
    have hibp_comp : ∀ (c : Z → ℝ) (e : Z), ContDiff ℝ 1 c →
        Integrable (fun p : Z => c p * fderiv ℝ φ p e) volume ∧
        Integrable (fun p : Z => φ p * fderiv ℝ c p e) volume ∧
        (∫ p : Z, c p * fderiv ℝ φ p e) = - ∫ p : Z, fderiv ℝ c p e * φ p := by
      intro c e hc
      have hcf : Integrable (fun p : Z => c p * fderiv ℝ φ p e) volume :=
        (hc.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          ((hsupp.fderiv_apply ℝ e).mul_left)
      have hfc : Integrable (fun p : Z => fderiv ℝ c p e * φ p) volume :=
        (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
          hsupp.mul_left
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hfc hcf
        ((hc.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left)
        (fun p _ => hc.differentiable one_ne_zero p) (fun p _ => hφ_diff p)
      exact ⟨hcf, hfc.congr (Eventually.of_forall fun p => mul_comm _ _), hibp⟩
    have h1 := hibp_comp _ (1, (0, 0)) hJ1
    have h2 : ∀ i : Fin d, _ := fun i =>
      hibp_comp _ (0, (EuclideanSpace.single i (1 : ℝ), 0)) (hJx i)
    have h3 : ∀ i : Fin d, _ := fun i =>
      hibp_comp _ (0, (0, EuclideanSpace.single i (1 : ℝ))) (hJv i)
    have hweak_full : ∫ p : Z, fderiv ℝ φ p (J p) = 0 := by
      have hout : ∀ p ∉ (Ω : Set Z), fderiv ℝ φ p (J p) = 0 := by
        intro p hp
        have hev : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hp (hsub hm)
        simp [hev.fderiv_eq]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      exact hweak
    have hexpand : (fun p : Z => fderiv ℝ φ p (J p)) = fun p =>
        (J p).1 * fderiv ℝ φ p (1, (0, 0)) +
        ∑ i : Fin d, (J p).2.1 i * fderiv ℝ φ p (0, (EuclideanSpace.single i (1 : ℝ), 0)) +
        ∑ i : Fin d, (J p).2.2 i * fderiv ℝ φ p (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
      funext p
      exact fderiv_comp_inl_apply hφ_diff p (J p)
    have hint_s2 : Integrable (fun p : Z => ∑ i : Fin d,
        (J p).2.1 i * fderiv ℝ φ p (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
      integrable_finsetSum Finset.univ fun i _ => (h2 i).1
    have hint_s3 : Integrable (fun p : Z => ∑ i : Fin d,
        (J p).2.2 i * fderiv ℝ φ p (0, (0, EuclideanSpace.single i (1 : ℝ)))) volume :=
      integrable_finsetSum Finset.univ fun i _ => (h3 i).1
    have hint_s12 : Integrable (fun p : Z =>
        (J p).1 * fderiv ℝ φ p (1, (0, 0)) +
        ∑ i : Fin d, (J p).2.1 i * fderiv ℝ φ p (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
      h1.1.add hint_s2
    have hint_d2 : Integrable (fun p : Z => ∑ i : Fin d,
        fderiv ℝ (fun q => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) volume :=
      integrable_finsetSum Finset.univ fun i _ => (h2 i).2.1.congr (Eventually.of_forall fun p => mul_comm _ _)
    have hint_d3 : Integrable (fun p : Z => ∑ i : Fin d,
        fderiv ℝ (fun q => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p) volume :=
      integrable_finsetSum Finset.univ fun i _ => (h3 i).2.1.congr (Eventually.of_forall fun p => mul_comm _ _)
    have hfd1 : Integrable (fun p : Z => fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p) volume :=
      h1.2.1.congr (Eventually.of_forall fun p => mul_comm _ _)
    have hint_d12 : Integrable (fun p : Z =>
        fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p +
        ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.1 i) p
          (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) volume :=
      hfd1.add hint_d2
    rw [hexpand] at hweak_full
    rw [integral_add hint_s12 hint_s3] at hweak_full
    rw [integral_add h1.1 hint_s2] at hweak_full
    rw [integral_finsetSum Finset.univ (fun i _ => (h2 i).1),
      integral_finsetSum Finset.univ (fun i _ => (h3 i).1), h1.2.2] at hweak_full
    simp_rw [fun i => (h2 i).2.2, fun i => (h3 i).2.2] at hweak_full
    have hsum_pos : (∫ p : Z, φ p * classicalDivPhase J p) =
        (∫ p : Z, fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p) +
        (∑ i : Fin d, ∫ p : Z, fderiv ℝ (fun q => (J q).2.1 i) p
          (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) +
        (∑ i : Fin d, ∫ p : Z, fderiv ℝ (fun q => (J q).2.2 i) p
          (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p) := by
      have hexp2 : (fun p : Z => φ p * classicalDivPhase J p) = fun p =>
          fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p +
          (∑ i : Fin d, fderiv ℝ (fun q => (J q).2.1 i) p
            (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) +
          (∑ i : Fin d, fderiv ℝ (fun q => (J q).2.2 i) p
            (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p) := by
        funext p
        dsimp [classicalDivPhase]
        simp only [mul_add, Finset.mul_sum]
        simp_rw [mul_comm (φ p)]
      rw [hexp2, integral_add hint_d12 hint_d3, integral_add hfd1 hint_d2,
        integral_finsetSum Finset.univ (fun i _ => (h2 i).2.1.congr (Eventually.of_forall fun p => mul_comm _ _)),
        integral_finsetSum Finset.univ (fun i _ => (h3 i).2.1.congr (Eventually.of_forall fun p => mul_comm _ _))]
    rw [← neg_eq_zero, hsum_pos]
    simpa only [neg_add, ← Finset.sum_neg_distrib] using hweak_full
  have hae : ∀ᵐ p ∂(volume : Measure Z), p ∈ (Ω : Set Z) → classicalDivPhase J p = 0 :=
    Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Continuous.locallyIntegrable hdiv_cont).locallyIntegrableOn ↑Ω)
      fun φ hφ hc hs => by simpa [smul_eq_mul] using h_pair φ hφ hc hs
  intro p hp
  by_contra hne
  let U : Set Z := (Ω : Set Z) ∩ {q : Z | classicalDivPhase J q ≠ 0}
  have hU_open : IsOpen U := Ω.isOpen.inter (isClosed_eq hdiv_cont continuous_const).isOpen_compl
  have hU_pos : 0 < (volume : Measure Z) U := hU_open.measure_pos volume ⟨p, hp, hne⟩
  have hU_null : (volume : Measure Z) U = 0 := by
    refine measure_mono_null (fun q hq => ?_) (ae_iff.mp hae)
    exact fun h => hq.2 (h hq.1)
  exact hU_pos.ne' hU_null

end GaussianAndWeakDiv

section SmoothPerturbationMoments

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Spatial marginal density relative to `μ_X` for a perturbation `g = δ + f`. -/
@[expose] noncomputable def smoothPerturbMarginal (δ : ℝ) (f : Z → ℝ) (t : ℝ) (x : V) : ℝ :=
  δ + ∫ v : V, f (t, (x, v)) ∂(stdGaussian V)

/-- Spatial velocity current `j(t, x) = ∫ f(t, x, v) v dφ(v)` (the `δ` term integrates to `0`). -/
@[expose] noncomputable def smoothPerturbCurrent (f : Z → ℝ) (t : ℝ) (x : V) : V :=
  ∫ v : V, f (t, (x, v)) • v ∂(stdGaussian V)

/-- Conditional mean velocity `m(t, x) = j(t, x) / q(t, x)`. -/
@[expose] noncomputable def smoothPerturbVel (δ : ℝ) (f : Z → ℝ) (p : ℝ × V) : V :=
  (smoothPerturbMarginal δ f p.1 p.2)⁻¹ • smoothPerturbCurrent f p.1 p.2

/-- Conditional velocity covariance matrix `Σ_g(t, x)` for `g = δ + f`. -/
@[expose] noncomputable def smoothPerturbCov (δ : ℝ) (f : Z → ℝ) (p : ℝ × V) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i k =>
    (smoothPerturbMarginal δ f p.1 p.2)⁻¹ *
      (δ * (if i = k then 1 else 0) +
        ∫ v : V, (v i * v k) * f (p.1, (p.2, v)) ∂(stdGaussian V)) -
    smoothPerturbVel δ f p i * smoothPerturbVel δ f p k

/-- Physical spatial Lebesgue density `q(t, x) * (exp(-U x) / Z_x)`. -/
@[expose] noncomputable def smoothPerturbSpatialDensity (U : V → ℝ) (δ : ℝ) (f : Z → ℝ)
    (p : ℝ × V) : ℝ :=
  smoothPerturbMarginal δ f p.1 p.2 * (Real.exp (-U p.2) / ∫ y : V, Real.exp (-U y))

/-- Momentum stress tensor `tilde_ρ(t, x) • Σ_g(t, x)`. -/
@[expose] noncomputable def smoothPerturbStress (U : V → ℝ) (δ : ℝ) (f : Z → ℝ)
    (p : ℝ × V) : Matrix (Fin d) (Fin d) ℝ :=
  smoothPerturbSpatialDensity U δ f p • smoothPerturbCov δ f p

/-- Conditional average of the control field `(q(t, x))⁻¹ • ∫ W(t, x, v) dφ(v)`. -/
@[expose] noncomputable def smoothPerturbAvgControl (δ : ℝ) (f : Z → ℝ) (W : Z → V)
    (p : ℝ × V) : V :=
  (smoothPerturbMarginal δ f p.1 p.2)⁻¹ • ∫ v : V, W (p.1, (p.2, v)) ∂(stdGaussian V)

/-- Literal conditional velocity probability law `((δ + f)/q) φ`. -/
@[expose] noncomputable def smoothPerturbCondVelLaw (δ : ℝ) (f : Z → ℝ) (t : ℝ) (x : V) :
    Measure V :=
  (stdGaussian V).withDensity (fun v =>
    ENNReal.ofReal ((δ + f (t, (x, v))) / smoothPerturbMarginal δ f t x))

private lemma f_compact_vel_eq_zero {f : Z → ℝ} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0)
    (p : ℝ × V) (v : V) (hv : R < ‖v‖) : f (p.1, (p.2, v)) = 0 := by
  apply hsupp
  rw [mem_closedBall_zero_iff, not_le]
  exact hv.trans_le (le_max_right ‖p.2‖ ‖v‖)

private lemma vec_compact_vel_eq_zero {F : Z → V} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → F p = 0)
    (p : ℝ × V) (v : V) (hv : R < ‖v‖) : F (p.1, (p.2, v)) = 0 := by
  apply hsupp
  rw [mem_closedBall_zero_iff, not_le]
  exact hv.trans_le (le_max_right ‖p.2‖ ‖v‖)

theorem smoothPerturb_contDiff {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbMarginal δ f p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbCurrent f p.1 p.2) ∧
    ContDiff ℝ ∞ (smoothPerturbVel δ f) ∧
    ContDiff ℝ ∞ (smoothPerturbSpatialDensity U δ f) ∧
    (∀ i k : Fin d, ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbCov δ f p i k)) ∧
    (∀ i k : Fin d, ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbStress U δ f p i k)) ∧
    ContDiff ℝ ∞ (smoothPerturbAvgControl δ f W) := by
  have hq_cd : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbMarginal δ f p.1 p.2) := by
    refine contDiff_const.add (contDiff_integral_of_compact_vel (κ := stdGaussian V)
      (R := R) (ψ := fun q : (ℝ × V) × V => f (q.1.1, (q.1.2, q.2))) ?_ ?_)
    · exact hf.comp (contDiff_fst.comp contDiff_fst |>.prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    · intro p v hv
      exact (hsupp (p.1, (p.2, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).1
  have hj_cd : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbCurrent f p.1 p.2) := by
    refine contDiff_integral_of_compact_vel (κ := stdGaussian V)
      (R := R) (ψ := fun q : (ℝ × V) × V => f (q.1.1, (q.1.2, q.2)) • q.2) ?_ ?_
    · exact (hf.comp (contDiff_fst.comp contDiff_fst |>.prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).smul contDiff_snd
    · intro p v hv
      have h0 := (hsupp (p.1, (p.2, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).1
      simp [h0]
  have hq_ge : ∀ p : ℝ × V, δ ≤ smoothPerturbMarginal δ f p.1 p.2 := fun p =>
    le_add_of_nonneg_right (integral_nonneg fun v => hf0 _)
  have hq_ne : ∀ p : ℝ × V, smoothPerturbMarginal δ f p.1 p.2 ≠ 0 := fun p =>
    (lt_of_lt_of_le hδ (hq_ge p)).ne'
  have hq_inv : ContDiff ℝ ∞ (fun p : ℝ × V => (smoothPerturbMarginal δ f p.1 p.2)⁻¹) :=
    hq_cd.inv hq_ne
  have hm_cd : ContDiff ℝ ∞ (smoothPerturbVel δ f) := hq_inv.smul hj_cd
  have hu_cd : ContDiff ℝ ∞ (fun x : V => Real.exp (-U x) / ∫ y : V, Real.exp (-U y)) :=
    (hU.neg.exp).div_const _
  have htrho_cd : ContDiff ℝ ∞ (smoothPerturbSpatialDensity U δ f) :=
    hq_cd.mul (hu_cd.comp contDiff_snd)
  have hcov_cd : ∀ i k : Fin d, ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbCov δ f p i k) := by
    intro i k
    have hmom2 : ContDiff ℝ ∞ (fun p : ℝ × V => ∫ v : V, (v i * v k) * f (p.1, (p.2, v)) ∂(stdGaussian V)) := by
      refine contDiff_integral_of_compact_vel (κ := stdGaussian V)
        (R := R) (ψ := fun q : (ℝ × V) × V => (q.2 i * q.2 k) * f (q.1.1, (q.1.2, q.2))) ?_ ?_
      · refine (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd)).mul ?_
        exact hf.comp (contDiff_fst.comp contDiff_fst |>.prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
      · intro p v hv
        have h0 := (hsupp (p.1, (p.2, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).1
        simp [h0]
    have hm_i : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbVel δ f p i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hm_cd
    have hm_k : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbVel δ f p k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hm_cd
    exact (hq_inv.mul (contDiff_const.add hmom2)).sub (hm_i.mul hm_k)
  have hstress_cd : ∀ i k : Fin d, ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbStress U δ f p i k) :=
    fun i k => htrho_cd.mul (hcov_cd i k)
  have havgW_cd : ContDiff ℝ ∞ (smoothPerturbAvgControl δ f W) := by
    refine hq_inv.smul (contDiff_integral_of_compact_vel (κ := stdGaussian V)
      (R := R) (ψ := fun q : (ℝ × V) × V => W (q.1.1, (q.1.2, q.2))) ?_ ?_)
    · exact hW.comp (contDiff_fst.comp contDiff_fst |>.prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    · intro p v hv
      exact (hsupp (p.1, (p.2, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).2
  exact ⟨hq_cd, hj_cd, hm_cd, htrho_cd, hcov_cd, hstress_cd, havgW_cd⟩

theorem smoothPerturb_support_and_bounds {T : ℝ} (_hT : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0) :
    (∀ t x, δ ≤ smoothPerturbMarginal δ f t x) ∧
    (∃ M_f : ℝ, 0 ≤ M_f ∧ (∀ t ∈ Icc 0 T, ∀ z : P, f (t, z) ≤ M_f) ∧
      (∀ t ∈ Icc 0 T, ∀ x : V, smoothPerturbMarginal δ f t x ≤ δ + M_f)) ∧
    (∀ t : ℝ, ∀ x : V, R < ‖x‖ →
      smoothPerturbMarginal δ f t x = δ ∧
      smoothPerturbCurrent f t x = 0 ∧
      smoothPerturbVel δ f (t, x) = 0 ∧
      smoothPerturbCov δ f (t, x) = 1 ∧
      smoothPerturbAvgControl δ f W (t, x) = 0) := by
  have hq_ge : ∀ t x, δ ≤ smoothPerturbMarginal δ f t x := fun t x =>
    le_add_of_nonneg_right (integral_nonneg fun v => hf0 _)
  have hcomp_prod : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : P) R)
  obtain ⟨M_f, hM_f⟩ := hcomp_prod.bddAbove_image hf.continuous.norm.continuousOn
  let M : ℝ := max M_f 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_le : ∀ t ∈ Icc 0 T, ∀ z : P, f (t, z) ≤ M := by
    intro t ht z
    by_cases hz : z ∈ closedBall (0 : P) R
    · have h1 := (le_abs_self (f (t, z))).trans
        (by simpa [Real.norm_eq_abs] using hM_f ⟨(t, z), ⟨ht, hz⟩, rfl⟩)
      exact h1.trans (le_max_left _ _)
    · rw [(hsupp (t, z) hz).1]
      exact hM_nn
  have hq_le : ∀ t ∈ Icc 0 T, ∀ x : V, smoothPerturbMarginal δ f t x ≤ δ + M := by
    intro t ht x
    have hint : (∫ v : V, f (t, (x, v)) ∂(stdGaussian V)) ≤ ∫ _ : V, M ∂(stdGaussian V) := by
      refine integral_mono ?_ (integrable_const M) (fun v => hf_le t ht (x, v))
      have hcont : Continuous (fun v : V => f (t, (x, v))) :=
        hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact (integrable_const M).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hf0 _)]; exact hf_le t ht (x, v))
    have hconst : (∫ _ : V, M ∂(stdGaussian V)) = M := by simp
    dsimp [smoothPerturbMarginal]
    linarith [hint, hconst]
  refine ⟨hq_ge, ⟨M, hM_nn, hf_le, hq_le⟩, fun t x hx => ?_⟩
  have hfx0 : ∀ v : V, f (t, (x, v)) = 0 := fun v =>
    (hsupp (t, (x, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hx.trans_le (le_max_left _ _))).1
  have hWx0 : ∀ v : V, W (t, (x, v)) = 0 := fun v =>
    (hsupp (t, (x, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hx.trans_le (le_max_left _ _))).2
  have hq0 : smoothPerturbMarginal δ f t x = δ := by simp [smoothPerturbMarginal, hfx0]
  have hj0 : smoothPerturbCurrent f t x = 0 := by simp [smoothPerturbCurrent, hfx0]
  have hm0 : smoothPerturbVel δ f (t, x) = 0 := by simp [smoothPerturbVel, hj0]
  have hcov1 : smoothPerturbCov δ f (t, x) = 1 := by
    ext i k
    simp [smoothPerturbCov, hq0, hfx0, hm0, Matrix.one_apply]
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
  have hW0 : smoothPerturbAvgControl δ f W (t, x) = 0 := by simp [smoothPerturbAvgControl, hWx0]
  exact ⟨hq0, hj0, hm0, hcov1, hW0⟩

theorem smoothPerturb_condVelLaw_props {T : ℝ} {δ : ℝ} (hδ : 0 < δ)
    {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : V) :
    let η := smoothPerturbCondVelLaw δ f t x
    let m := smoothPerturbVel δ f (t, x)
    let Sigma_g := smoothPerturbCov δ f (t, x)
    IsProbabilityMeasure η ∧
    Integrable (fun v : V => ‖v‖ ^ 2) η ∧
    klDiv η (stdGaussian V) ≠ ⊤ ∧
    (∫ v : V, v ∂η) = m ∧
    (∀ i k : Fin d, ∫ v : V, (v i - m i) * (v k - m k) ∂η = Sigma_g i k) ∧
    Sigma_g.PosSemidef := by
  intro η m Sigma_g
  obtain ⟨hq_ge, ⟨M_f, hM_nn, hf_le, _⟩, _⟩ :=
    smoothPerturb_support_and_bounds (le_trans ht.1 ht.2) hδ hf hf0 hsupp
  let q_tx := smoothPerturbMarginal δ f t x
  let h : V → ℝ := fun v => (δ + f (t, (x, v))) / q_tx
  have hq_pos : 0 < q_tx := lt_of_lt_of_le hδ (hq_ge t x)
  have hh_meas : Measurable h :=
    (continuous_const.add (hf.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).div_const q_tx |>.measurable
  have hh_nn : ∀ v, 0 ≤ h v := fun v => div_nonneg (add_nonneg hδ.le (hf0 _)) hq_pos.le
  let C_q : ℝ := (δ + M_f) / δ
  have hCq_ge : 1 ≤ C_q := by
    rw [le_div_iff₀ hδ, one_mul]
    linarith
  have hh_bd : ∀ v, h v ≤ C_q := fun v => by
    have hnum : δ + f (t, (x, v)) ≤ δ + M_f := by linarith [hf_le t ht (x, v)]
    exact (div_le_div_of_nonneg_right hnum hq_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ (hq_ge t x))
  have hf_int : Integrable (fun v : V => f (t, (x, v))) (stdGaussian V) := by
    have hcont : Continuous (fun v : V => f (t, (x, v))) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (integrable_const M_f).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hf0 _)]; exact hf_le t ht (x, v))
  have hh_mass : ∫ v : V, h v ∂(stdGaussian V) = 1 := by
    dsimp [h]
    rw [integral_div, integral_add (integrable_const δ) hf_int]
    have h1 : (∫ _ : V, δ ∂(stdGaussian V)) = δ := by simp
    rw [h1]
    exact div_self hq_pos.ne'
  have hη_prob : IsProbabilityMeasure η :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hh_nn) hh_mass
  have hv2_std : Integrable (fun v : V => ‖v‖ ^ 2) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).congr
      (Eventually.of_forall fun v => ?_)
    simp [smul_eq_mul, mul_comm]
  have hv2_η : Integrable (fun v : V => ‖v‖ ^ 2) η := by
    apply (integrable_withDensity_iff_integrable_smul₀' hh_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)).mpr
    refine (hv2_std.const_mul C_q).mono'
      ((hh_meas.ennreal_ofReal.ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
        (continuous_norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn v), Real.norm_of_nonneg (mul_nonneg (hh_nn v) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hh_bd v) (sq_nonneg _)
  have hkl_ne : klDiv η (stdGaussian V) ≠ ⊤ := by
    dsimp only [η, smoothPerturbCondVelLaw]
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hh_meas.aemeasurable (Eventually.of_forall hh_nn) hh_mass]
    have hkl_bd : ∀ v, ENNReal.ofReal (klFun (h v)) ≤ ENNReal.ofReal (C_q ^ 2 + 1) := by
      intro v
      refine ENNReal.ofReal_le_ofReal ?_
      rw [klFun_apply]
      rcases le_or_gt (h v) 1 with hv1 | hv1
      · rcases eq_or_lt_of_le (hh_nn v) with hv0 | hvpos
        · rw [← hv0]; norm_num; positivity
        · have := mul_nonpos_of_nonneg_of_nonpos (hh_nn v) (Real.log_nonpos (hh_nn v) hv1)
          linarith [hh_nn v, sq_nonneg C_q]
      · have hlog : Real.log (h v) ≤ h v := (Real.log_le_sub_one_of_pos (zero_lt_one.trans hv1)).trans (by linarith)
        have hm : h v * Real.log (h v) ≤ C_q ^ 2 := by
          calc h v * Real.log (h v) ≤ h v * h v := mul_le_mul_of_nonneg_left hlog (hh_nn v)
            _ = h v ^ 2 := (sq _).symm
            _ ≤ C_q ^ 2 := pow_le_pow_left₀ (hh_nn v) (hh_bd v) 2
        linarith [hh_nn v]
    have hle : (∫⁻ v : V, ENNReal.ofReal (klFun (h v)) ∂(stdGaussian V)) ≤
        ENNReal.ofReal (C_q ^ 2 + 1) := by
      calc (∫⁻ v : V, ENNReal.ofReal (klFun (h v)) ∂(stdGaussian V))
          ≤ ∫⁻ _ : V, ENNReal.ofReal (C_q ^ 2 + 1) ∂(stdGaussian V) := lintegral_mono hkl_bd
        _ = ENNReal.ofReal (C_q ^ 2 + 1) := by simp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hv1_std : Integrable (fun v : V => v) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).mono'
      (measurable_stdGaussianPDFReal.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (stdGaussianPDFReal_nonneg v), pow_one, mul_comm]
  have hv_int_η : Integrable (fun v : V => v) η := by
    apply (integrable_withDensity_iff_integrable_smul₀' hh_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)).mpr
    refine (hv1_std.norm.const_mul C_q).mono'
      ((hh_meas.ennreal_ofReal.ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
        continuous_id.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [ENNReal.toReal_ofReal (hh_nn v), norm_smul, Real.norm_of_nonneg (hh_nn v)]
    exact mul_le_mul_of_nonneg_right (hh_bd v) (norm_nonneg v)
  have hmean : (∫ v : V, v ∂η) = m := by
    dsimp only [η, smoothPerturbCondVelLaw]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hh_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun v : V => (ENNReal.ofReal (h v)).toReal • v) =
        fun v => q_tx⁻¹ • (δ • v + f (t, (x, v)) • v) := by
      funext v
      rw [ENNReal.toReal_ofReal (hh_nn v)]
      dsimp [h]
      rw [div_eq_inv_mul, mul_smul, add_smul]
    have hf_vel_int : Integrable (fun v : V => f (t, (x, v)) • v) (stdGaussian V) := by
      have hv1_norm : Integrable (fun v : V => ‖v‖) (stdGaussian V) := hv1_std.norm
      have hcont : Continuous (fun v : V => f (t, (x, v)) • v) :=
        (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).smul continuous_id
      refine (hv1_norm.const_mul M_f).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hf0 _)]
      exact mul_le_mul_of_nonneg_right (hf_le t ht (x, v)) (norm_nonneg _)
    have hδv : Integrable (fun v : V => δ • v) (stdGaussian V) := hv1_std.smul δ
    rw [heq, integral_smul]
    change q_tx⁻¹ • ∫ v : V, (δ • v + f (t, (x, v)) • v) ∂(stdGaussian V) = m
    rw [integral_add hδv hf_vel_int, integral_smul, integral_id_stdGaussian, smul_zero, zero_add]
    rfl
  have hcov_eq : ∀ i k : Fin d, ∫ v : V, (v i - m i) * (v k - m k) ∂η = Sigma_g i k := by
    intro i k
    have hvi_int : Integrable (fun v : V => v i) η :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hv_int_η
    have hvk_int : Integrable (fun v : V => v k) η :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hv_int_η
    have hvik_int : Integrable (fun v : V => v i * v k) η := by
      refine hv2_η.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |v i| * |v k| ≤ ‖v‖ * ‖v‖ :=
            mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖v‖ ^ 2 := (sq _).symm
    have hexp : (fun v : V => (v i - m i) * (v k - m k)) =
        fun v => v i * v k - m i * v k - m k * v i + m i * m k := by
      funext v; ring
    have hmi_eq : (∫ v : V, v i ∂η) = m i := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hv_int_η
      simpa [hmean] using this
    have hmk_eq : (∫ v : V, v k ∂η) = m k := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hv_int_η
      simpa [hmean] using this
    have hitg1 : Integrable (fun v : V => v i * v k - m i * v k) η :=
      hvik_int.sub (hvk_int.const_mul (m i))
    have hitg2 : Integrable (fun v : V => v i * v k - m i * v k - m k * v i) η :=
      hitg1.sub (hvi_int.const_mul (m k))
    rw [hexp, integral_add hitg2 (integrable_const _), integral_sub hitg1 (hvi_int.const_mul (m k)),
      integral_sub hvik_int (hvk_int.const_mul (m i)), integral_const_mul, integral_const_mul,
      hmi_eq, hmk_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsec : ∫ v : V, v i * v k ∂η = q_tx⁻¹ *
        (δ * (if i = k then 1 else 0) + ∫ v : V, (v i * v k) * f (t, (x, v)) ∂(stdGaussian V)) := by
      dsimp only [η, smoothPerturbCondVelLaw]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hh_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun v : V => (ENNReal.ofReal (h v)).toReal • (v i * v k)) =
          fun v => q_tx⁻¹ * (δ * (v i * v k) + (v i * v k) * f (t, (x, v))) := by
        funext v
        rw [ENNReal.toReal_ofReal (hh_nn v), smul_eq_mul]
        dsimp [h]
        ring
      have hstd_ik : Integrable (fun v : V => v i * v k) (stdGaussian V) := by
        rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
        refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).mono'
          (measurable_stdGaussianPDFReal.aestronglyMeasurable.smul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
              (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).aestronglyMeasurable)
          (Eventually.of_forall fun v => ?_)
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v), abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v k)
            (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
          (stdGaussianPDFReal_nonneg v)
      have hf_ik : Integrable (fun v : V => (v i * v k) * f (t, (x, v))) (stdGaussian V) := by
        refine (hstd_ik.norm.const_mul M_f).mono' ?_ (Eventually.of_forall fun v => ?_)
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
            (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mul
            (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _)]
          exact (mul_le_mul_of_nonneg_left (hf_le t ht (x, v)) (abs_nonneg _)).trans_eq (mul_comm _ _)
      rw [heq, integral_const_mul, integral_add (hstd_ik.const_mul δ) hf_ik, integral_const_mul,
        integral_coord_mul_stdGaussian]
    rw [hsec]
    dsimp [Sigma_g, smoothPerturbCov]
    ring
  have hcov_psd : Sigma_g.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ξ => ?_⟩
    · ext i k
      simp only [Matrix.conjTranspose_apply, star_trivial, ← hcov_eq k i, ← hcov_eq i k]
      congr 1; funext v; ring
    · have hquad : ξ ⬝ᵥ Sigma_g *ᵥ ξ = ∑ i : Fin d, ∑ k : Fin d, ξ i * Sigma_g i k * ξ k := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      have hterm : ∀ i k : Fin d, ξ i * Sigma_g i k * ξ k =
          ∫ v : V, (ξ i * (v i - m i)) * (ξ k * (v k - m k)) ∂η := by
        intro i k
        rw [show ξ i * Sigma_g i k * ξ k = (ξ i * ξ k) * Sigma_g i k by ring,
          ← hcov_eq i k, ← integral_const_mul]
        congr 1; funext v; ring
      have hint_ik : ∀ i k : Fin d, Integrable (fun v : V => (ξ i * (v i - m i)) * (ξ k * (v k - m k))) η := by
        intro i k
        have hvi_int : Integrable (fun v : V => v i - m i) η :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hv_int_η).sub (integrable_const _)
        have hvk_int : Integrable (fun v : V => v k - m k) η :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hv_int_η).sub (integrable_const _)
        have hvik : Integrable (fun v : V => (v i - m i) * (v k - m k)) η := by
          have hexp : (fun v : V => (v i - m i) * (v k - m k)) =
              fun v => v i * v k - m i * v k - m k * v i + m i * m k := funext fun v => by ring
          have hvik0 : Integrable (fun v : V => v i * v k) η := by
            refine hv2_η.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
              (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).aestronglyMeasurable
              (Eventually.of_forall fun v => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v k)
              (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
          rw [hexp]
          exact (((hvik0.sub (((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hv_int_η).const_mul _)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hv_int_η).const_mul _)).add
            (integrable_const _))
        exact (hvik.const_mul (ξ i * ξ k)).congr (Eventually.of_forall fun v => by ring)
      rw [star_trivial, hquad]
      simp_rw [hterm]
      simp_rw [← integral_finsetSum Finset.univ fun k _ => hint_ik _ k]
      rw [← integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun k _ => hint_ik i k]
      refine integral_nonneg fun v => ?_
      have hsq : (∑ i : Fin d, ∑ k : Fin d, (ξ i * (v i - m i)) * (ξ k * (v k - m k))) =
          (∑ i : Fin d, ξ i * (v i - m i)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq]
      exact sq_nonneg _
  exact ⟨hη_prob, hv2_η, hkl_ne, hmean, hcov_eq, hcov_psd⟩

private lemma fderiv_gibbs_spatial_density {U : V → ℝ} (hU : ContDiff ℝ ∞ U) (x w : V) :
    fderiv ℝ (fun y : V => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)) x w =
      -(Real.exp (-U x) / ∫ z : V, Real.exp (-U z)) * ⟪gradient U x, w⟫ := by
  have hneg : HasFDerivAt (fun y : V => -U y) (-fderiv ℝ U x) x :=
    (hU.differentiable (by simp) x).hasFDerivAt.neg
  have hd := hneg.exp.mul_const (∫ z : V, Real.exp (-U z))⁻¹
  have heq : (fun y : V => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)) =
      fun y => Real.exp (-U y) * (∫ z : V, Real.exp (-U z))⁻¹ := rfl
  rw [heq, hd.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, inner_gradient_left]
  ring

theorem smoothPerturb_spatialCurve_exists {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    ∃ μ_spatial : C(Icc 0 T, ProbabilityMeasure V),
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
        (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) ∧
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
        volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x)))) ∧
      (∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤) ∧
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V)) := by
  let μX := gibbsMeasure volume U hZ
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, ⟨M_f, hM_nn, _, hq_le⟩, _⟩ := smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
  have hprob_each : ∀ t : Icc 0 T,
      IsProbabilityMeasure (μX.withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) := by
    intro t
    have hg_meas : Measurable (fun z : P => δ + f (t.1, z)) :=
      (continuous_const.add (hf.continuous.comp (continuous_const.prodMk continuous_id))).measurable
    have hg_nn : ∀ z : P, 0 ≤ δ + f (t.1, z) := fun z => add_nonneg hδ.le (hf0 _)
    have hm := density_marginal_properties hg_meas hg_nn (hmass t.1 t.2)
    have hq_eq : (fun x : V => ∫ v : V, δ + f (t.1, (x, v)) ∂(stdGaussian V)) =
        fun x => smoothPerturbMarginal δ f t.1 x := by
      funext x
      have hf_x_int : Integrable (fun v : V => f (t.1, (x, v))) (stdGaussian V) := by
        obtain ⟨_, ⟨M₁, _, hf1, _⟩, _⟩ := smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
        have hcont : Continuous (fun v : V => f (t.1, (x, v))) :=
          hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        exact (integrable_const M₁).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hf0 _)]; exact hf1 t.1 t.2 (x, v))
      rw [integral_add (integrable_const δ) hf_x_int]
      simp [smoothPerturbMarginal]
    refine isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).le) ?_
    simpa only [hq_eq] using hm.2.2.1
  let μ_fun : Icc 0 T → ProbabilityMeasure V := fun t =>
    ⟨μX.withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)), hprob_each t⟩
  have hcont : Continuous μ_fun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    change Tendsto μ_fun (𝓝 t₀) (𝓝 (μ_fun t₀))
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hint_eq : ∀ t : Icc 0 T,
        (∫ x : V, φ x ∂(μ_fun t : Measure V)) =
          ∫ x : V, smoothPerturbMarginal δ f t.1 x * φ x ∂μX := by
      intro t
      have hqm : Measurable (fun x : V => smoothPerturbMarginal δ f t.1 x) :=
        (hcd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      change ∫ x : V, φ x ∂(μX.withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hqm.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (lt_of_lt_of_le hδ (hq_ge t.1 x)).le, smul_eq_mul]
    simp_rw [hint_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (δ + M_f) * ‖φ‖) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun t => ?_
      have hqm : Continuous (fun x : V => smoothPerturbMarginal δ f t.1 x) :=
        hcd.1.continuous.comp (continuous_const.prodMk continuous_id)
      exact (hqm.mul φ.continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lt_of_lt_of_le hδ (hq_ge t.1 x)).le]
      exact mul_le_mul (hq_le t.1 t.2 x) (φ.norm_coe_le_norm x) (abs_nonneg _) (by positivity)
    · refine Eventually.of_forall fun x => ?_
      have hcont_t : Continuous (fun t : Icc 0 T => smoothPerturbMarginal δ f t.1 x * φ x) :=
        ((hcd.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)).mul continuous_const)
      exact hcont_t.tendsto t₀
  let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) := ⟨μ_fun, hcont⟩
  have hvol_eq : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x))) := by
    intro t
    have hqm : Measurable (fun x : V => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)) :=
      (hcd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    have hum : Measurable (fun x : V => ENNReal.ofReal (Real.exp (-U x) / ∫ y : V, Real.exp (-U y))) :=
      ((Real.continuous_exp.comp hU.continuous.neg).div_const _).measurable.ennreal_ofReal
    change (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)) = _
    rw [gibbsMeasure, ← withDensity_mul _ hum hqm]
    refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply, smoothPerturbSpatialDensity]
    rw [← ENNReal.ofReal_mul (gibbs_density_pos hZ x).le, mul_comm]
  have h2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤ := by
    intro t
    have hqm : Measurable (fun x : V => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)) :=
      (hcd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    change (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μX.withDensity
      (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul₀ hqm.aemeasurable
      (measurable_eNorm.pow_const _).aemeasurable]
    have hbd : (∫⁻ x : V, ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x) * ‖x‖ₑ ^ (2 : ℝ) ∂μX) ≤
        ENNReal.ofReal (δ + M_f) * ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX := by
      rw [← lintegral_const_mul _ (measurable_eNorm.pow_const _)]
      exact lintegral_mono fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal (hq_le t.1 t.2 x)) le_rfl
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμX2)
  have hac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V) := by
    intro t
    rw [hvol_eq t]
    refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
    have htrho_m : Measurable (fun x : V => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x))) :=
      ((hcd.2.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable).ennreal_ofReal
    refine withDensity_absolutelyContinuous' htrho_m.aemeasurable (Eventually.of_forall fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (mul_pos (lt_of_lt_of_le hδ (hq_ge t.1 x)) (gibbs_density_pos hZ x))).ne'
  exact ⟨μ_spatial, fun _ => rfl, hvol_eq, h2, hac⟩

theorem smoothPerturb_trace_and_divMat_bounds {T : ℝ} {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {M_U : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∃ C_tr : ℝ, 0 ≤ C_tr ∧ ∀ x : V,
      0 ≤ (smoothPerturbCov δ f (t, x)).trace ∧ (smoothPerturbCov δ f (t, x)).trace ≤ C_tr) ∧
    (∃ C_div : ℝ, 0 ≤ C_div ∧ ∀ x : V,
      ‖divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x‖ ≤
        C_div * smoothPerturbSpatialDensity U δ f (t, x) * (1 + ‖x‖)) := by
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, _, h_out⟩ := smoothPerturb_support_and_bounds (le_trans ht.1 ht.2) hδ hf hf0 hsupp
  let K : Set V := closedBall (0 : V) R
  have hK_comp : IsCompact K := isCompact_closedBall (0 : V) R
  have htr_cont : Continuous (fun x : V => (smoothPerturbCov δ f (t, x)).trace) := by
    change Continuous (fun x : V => ∑ i : Fin d, smoothPerturbCov δ f (t, x) i i)
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (hcd.2.2.2.2.1 i i).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C₀, hC₀⟩ := hK_comp.bddAbove_image htr_cont.continuousOn
  let C_tr : ℝ := max (d : ℝ) (max C₀ 0)
  have hC_tr_nn : 0 ≤ C_tr := le_trans (by positivity) (le_max_left _ _)
  have htr_bd : ∀ x : V, 0 ≤ (smoothPerturbCov δ f (t, x)).trace ∧
      (smoothPerturbCov δ f (t, x)).trace ≤ C_tr := by
    intro x
    have hpsd := (smoothPerturb_condVelLaw_props hδ hf hf0 hsupp ht x).2.2.2.2.2
    have hnn : 0 ≤ (smoothPerturbCov δ f (t, x)).trace := by
      change 0 ≤ ∑ i : Fin d, smoothPerturbCov δ f (t, x) i i
      exact Finset.sum_nonneg fun i _ => hpsd.diag_nonneg
    refine ⟨hnn, ?_⟩
    by_cases hx : x ∈ K
    · exact (hC₀ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [mem_closedBall_zero_iff, not_le] at hx
      rw [(h_out t x hx).2.2.2.1, Matrix.trace_one, Fintype.card_fin]
      exact le_max_left _ _
  let u : V → ℝ := fun x => Real.exp (-U x) / ∫ y : V, Real.exp (-U y)
  have hu_pos : ∀ x : V, 0 < u x := fun x => gibbs_density_pos hZ x
  have htrho_pos : ∀ x : V, 0 < smoothPerturbSpatialDensity U δ f (t, x) := fun x =>
    mul_pos (lt_of_lt_of_le hδ (hq_ge t x)) (hu_pos x)
  have hM_cd : ∀ i k : Fin d, ContDiff ℝ 1 (fun y : V => smoothPerturbStress U δ f (t, y) i k) :=
    fun i k => ((hcd.2.2.2.2.2.1 i k).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hdiv_cont : Continuous (divMat (fun y : V => smoothPerturbStress U δ f (t, y))) := by
    change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i =>
      ∑ j : Fin d, fderiv ℝ (fun y : V => smoothPerturbStress U δ f (t, y) i j) x
        (EuclideanSpace.single j (1 : ℝ)))
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((hM_cd i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hratio_cont : Continuous (fun x : V =>
      ‖divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x‖ /
        smoothPerturbSpatialDensity U δ f (t, x)) :=
    hdiv_cont.norm.div (hcd.2.2.2.1.continuous.comp (continuous_const.prodMk continuous_id))
      fun x => (htrho_pos x).ne'
  obtain ⟨C₁, hC₁⟩ := hK_comp.bddAbove_image hratio_cont.continuousOn
  obtain ⟨hM_nn, hgrad_bd⟩ := norm_gradient_le_of_hessian_bdd hU hM_U
  let C_grad : ℝ := ‖gradient U 0‖ + M_U
  let C_div : ℝ := max C_grad (max C₁ 0)
  have hC_div_nn : 0 ≤ C_div := le_trans (by positivity) (le_max_left _ _)
  refine ⟨⟨C_tr, hC_tr_nn, htr_bd⟩, ⟨C_div, hC_div_nn, fun x => ?_⟩⟩
  by_cases hx : x ∈ K
  · have hr_le : ‖divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x‖ /
        smoothPerturbSpatialDensity U δ f (t, x) ≤ C_div :=
      (hC₁ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h1 : ‖divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x‖ ≤
        C_div * smoothPerturbSpatialDensity U δ f (t, x) :=
      (div_le_iff₀ (htrho_pos x)).mp hr_le
    calc ‖divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x‖
        ≤ C_div * smoothPerturbSpatialDensity U δ f (t, x) := h1
      _ ≤ (C_div * smoothPerturbSpatialDensity U δ f (t, x)) * (1 + ‖x‖) :=
          le_mul_of_one_le_right (mul_nonneg hC_div_nn (htrho_pos x).le)
            (by linarith [norm_nonneg x])
  · rw [mem_closedBall_zero_iff, not_le] at hx
    have hnb : ∀ y ∈ ball x (‖x‖ - R), R < ‖y‖ := by
      intro y hy
      rw [mem_ball, dist_comm, dist_eq_norm] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa [add_sub_cancel] using norm_add_le y (x - y)
      linarith
    have hev : ∀ i k : Fin d,
        (fun y : V => smoothPerturbStress U δ f (t, y) i k) =ᶠ[𝓝 x]
          fun y => (δ * u y) * (1 : Matrix (Fin d) (Fin d) ℝ) i k := by
      intro i k
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hx))] with y hy
      have hy_out := h_out t y (hnb y hy)
      simp [smoothPerturbStress, smoothPerturbSpatialDensity, u, hy_out.1, hy_out.2.2.2.1]
    have hdiv_eq : divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x =
        -(smoothPerturbSpatialDensity U δ f (t, x)) • gradient U x := by
      ext i
      change (∑ k : Fin d, fderiv ℝ (fun y : V => smoothPerturbStress U δ f (t, y) i k) x
          (EuclideanSpace.single k (1 : ℝ))) =
        (-smoothPerturbSpatialDensity U δ f (t, x)) * gradient U x i
      have hfd_each : ∀ k : Fin d,
          fderiv ℝ (fun y : V => smoothPerturbStress U δ f (t, y) i k) x
            (EuclideanSpace.single k (1 : ℝ)) =
            if i = k then -(δ * u x) * gradient U x i else 0 := by
        intro k
        rw [(hev i k).fderiv_eq]
        by_cases hik : i = k
        · subst hik
          simp only [Matrix.one_apply, ↓reduceIte, mul_one]
          have hu_cd : DifferentiableAt ℝ u x :=
            (hU.neg.exp.div_const _).differentiable (by simp) x
          have hmul : fderiv ℝ (fun y : V => δ * u y) x = δ • fderiv ℝ u x :=
            (hu_cd.hasFDerivAt.const_mul δ).fderiv
          rw [hmul, smul_apply, smul_eq_mul,
            fderiv_gibbs_spatial_density hU x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.inner_single_right, conj_trivial, one_mul]
          ring
        · simp only [Matrix.one_apply, hik, ↓reduceIte, mul_zero]
          simp
      simp only [hfd_each, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      dsimp [smoothPerturbSpatialDensity, u]
      rw [(h_out t x hx).1]
    rw [hdiv_eq, norm_smul, norm_neg, Real.norm_of_nonneg (htrho_pos x).le]
    have hnx := hgrad_bd x
    have hgrad_le : ‖gradient U x‖ ≤ C_div * (1 + ‖x‖) := by
      have h1 : ‖gradient U 0‖ + M_U * ‖x‖ ≤ C_grad * (1 + ‖x‖) := by
        dsimp [C_grad]
        nlinarith [norm_nonneg (gradient U 0), norm_nonneg x]
      exact hnx.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    calc smoothPerturbSpatialDensity U δ f (t, x) * ‖gradient U x‖
        ≤ smoothPerturbSpatialDensity U δ f (t, x) * (C_div * (1 + ‖x‖)) :=
          mul_le_mul_of_nonneg_left hgrad_le (htrho_pos x).le
      _ = C_div * smoothPerturbSpatialDensity U δ f (t, x) * (1 + ‖x‖) := by ring

private lemma smoothPerturb_velDiv_integrals {T : ℝ} {U : V → ℝ} (_hU : ContDiff ℝ ∞ U)
    (_hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : V) :
    let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
    let P_vel : V → V := fun v =>
      -((u x * stdGaussianPDFReal v * (δ + f (t, (x, v)))) • gradient U x) +
        (u x * stdGaussianPDFReal v) • W (t, (x, v))
    (∀ i : Fin d, (∫ v : V, fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) = 0) ∧
    (∀ k : Fin d,
      (∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) =
        smoothPerturbSpatialDensity U δ f (t, x) * gradient U x k -
          u x * ∫ v : V, W (t, (x, v)) k ∂(stdGaussian V)) ∧
    (∀ i : Fin d,
      Integrable (fun v : V => fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) volume) ∧
    (∀ k i : Fin d,
      Integrable (fun v : V => v k * fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) volume) := by
  intro u P_vel
  let H : Fin d → V → ℝ := fun i v =>
    -(u x * (δ + f (t, (x, v))) * gradient U x i) + u x * W (t, (x, v)) i
  have hH_cd : ∀ i : Fin d, ContDiff ℝ ∞ (H i) := by
    intro i
    refine (((contDiff_const.mul (contDiff_const.add (hf.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))).mul
      contDiff_const).neg).add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (hW.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))))
  have hP_eq : ∀ i : Fin d, ∀ v : V, P_vel v i = stdGaussianPDFReal v * H i v := by
    intro i v
    simp [P_vel, H]
    ring
  have hH_out : ∀ i : Fin d, ∀ v : V, R < ‖v‖ → H i v = -(u x * δ * gradient U x i) := by
    intro i v hv
    have hmem : (x, v) ∉ closedBall (0 : P) R := by
      rw [mem_closedBall_zero_iff, not_le]
      exact hv.trans_le (le_max_right _ _)
    have h0 := hsupp (t, (x, v)) hmem
    simp [H, h0.1, h0.2]
  have hH_bd : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      (∀ v : V, |H i v| ≤ C) ∧
      (∀ v : V, |fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| ≤ C) := by
    intro i
    let K_v : Set V := closedBall (0 : V) R
    have hKc : IsCompact K_v := isCompact_closedBall 0 R
    obtain ⟨C1, hC1⟩ := hKc.bddAbove_image ((hH_cd i).continuous.norm.continuousOn)
    obtain ⟨C2, hC2⟩ := hKc.bddAbove_image
      ((((hH_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn)
    let C := max (|-(u x * δ * gradient U x i)|) (max (max C1 0) (max C2 0))
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
    refine ⟨C, hC0, fun v => ?_, fun v => ?_⟩
    · by_cases hv : v ∈ K_v
      · have h_bd : |H i v| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 ⟨v, hv, rfl⟩
        exact h_bd.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · rw [mem_closedBall_zero_iff, not_le] at hv
        rw [hH_out i v hv]
        exact le_max_left _ _
    · by_cases hv : v ∈ K_v
      · have h_bd : |fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| ≤ C2 := by
          simpa [Real.norm_eq_abs] using hC2 ⟨v, hv, rfl⟩
        exact h_bd.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · rw [mem_closedBall_zero_iff, not_le] at hv
        have hev : H i =ᶠ[𝓝 v] fun _ => -(u x * δ * gradient U x i) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hv))] with w hw
          rw [mem_ball, dist_comm, dist_eq_norm] at hw
          have htri : ‖v‖ ≤ ‖w‖ + ‖v - w‖ := by simpa [add_sub_cancel] using norm_add_le w (v - w)
          exact hH_out i w (by linarith)
        rw [hev.fderiv_eq]
        simp [hC0]
  have hP_int : ∀ i : Fin d,
      Integrable (fun v : V => P_vel v i) volume ∧
      Integrable (fun v : V => fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) volume ∧
      ∀ k : Fin d,
        Integrable (fun v : V => v k * P_vel v i) volume ∧
        Integrable (fun v : V => v k * fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) volume := by
    intro i
    obtain ⟨C, hC0, hC_H, hC_dH⟩ := hH_bd i
    have hP_cont : Continuous (fun v : V => P_vel v i) := by
      rw [show (fun v : V => P_vel v i) = fun v => stdGaussianPDFReal v * H i v from funext (hP_eq i)]
      exact contDiff_stdGaussianPDFReal.continuous.mul (hH_cd i).continuous
    have hP_i : Integrable (fun v : V => P_vel v i) volume := by
      refine ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 0).const_mul C).mono'
        hP_cont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [hP_eq i v, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v),
        pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (hC_H v) (stdGaussianPDFReal_nonneg v) |>.trans_eq (mul_comm _ _)
    have hfd_eq : ∀ v : V,
        fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ)) =
          stdGaussianPDFReal v * (-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))) := by
      intro v
      have hd := (contDiff_stdGaussianPDFReal.differentiable (by simp) v).hasFDerivAt.mul
        ((hH_cd i).differentiable (by simp) v).hasFDerivAt
      have hev := congrArg (fun A : V →L[ℝ] ℝ => A (EuclideanSpace.single i (1 : ℝ))) hd.fderiv
      change fderiv ℝ (fun w : V => stdGaussianPDFReal w * H i w) v (EuclideanSpace.single i (1 : ℝ)) = _ at hev
      rw [show (fun w : V => P_vel w i) = fun w => stdGaussianPDFReal w * H i w from funext (hP_eq i), hev]
      simp only [add_apply, smul_apply, smul_eq_mul,
        fderiv_stdGaussianPDFReal_apply, EuclideanSpace.inner_single_right, conj_trivial]
      ring
    have hdP_cont : Continuous (fun v : V =>
        fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) := by
      rw [show (fun v => fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) =
          fun v => stdGaussianPDFReal v * (-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ)))
          from funext hfd_eq]
      exact contDiff_stdGaussianPDFReal.continuous.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.neg.mul (hH_cd i).continuous).add
          (((hH_cd i).continuous_fderiv (by simp)).clm_apply continuous_const))
    have hdP_i : Integrable (fun v : V =>
        fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) volume := by
      have hdom := ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).add
        (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 0)).const_mul C
      refine hdom.mono' hdP_cont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [hfd_eq v, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
      have h1 : |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| ≤ C * (‖v‖ ^ 1 + ‖v‖ ^ 0) := by
        calc |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))|
            ≤ |-v i * H i v| + |fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| := abs_add_le _ _
          _ ≤ ‖v‖ * C + C := by
              rw [abs_mul, abs_neg]
              exact add_le_add (mul_le_mul (PiLp.norm_apply_le v i) (hC_H v) (abs_nonneg _) (norm_nonneg _))
                (hC_dH v)
          _ = C * (‖v‖ ^ 1 + ‖v‖ ^ 0) := by simp; ring
      calc stdGaussianPDFReal v * |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))|
          ≤ stdGaussianPDFReal v * (C * (‖v‖ ^ 1 + ‖v‖ ^ 0)) :=
            mul_le_mul_of_nonneg_left h1 (stdGaussianPDFReal_nonneg v)
        _ = C * (‖v‖ ^ 1 * stdGaussianPDFReal v + ‖v‖ ^ 0 * stdGaussianPDFReal v) := by ring
    refine ⟨hP_i, hdP_i, fun k => ⟨?_, ?_⟩⟩
    · refine ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).const_mul C).mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul hP_cont).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, hP_eq i v, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
      calc |v k| * (stdGaussianPDFReal v * |H i v|)
          ≤ ‖v‖ * (stdGaussianPDFReal v * C) :=
            mul_le_mul (PiLp.norm_apply_le v k) (mul_le_mul_of_nonneg_left (hC_H v) (stdGaussianPDFReal_nonneg v))
              (mul_nonneg (stdGaussianPDFReal_nonneg v) (abs_nonneg _)) (norm_nonneg _)
        _ = C * (‖v‖ ^ 1 * stdGaussianPDFReal v) := by ring
    · have hdom := ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).add
        (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1)).const_mul C
      refine hdom.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul hdP_cont).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, hfd_eq v, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
      have h1 : |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| ≤ C * (‖v‖ + 1) := by
        calc |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))|
            ≤ |-v i * H i v| + |fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))| := abs_add_le _ _
          _ ≤ ‖v‖ * C + C := by
              rw [abs_mul, abs_neg]
              exact add_le_add (mul_le_mul (PiLp.norm_apply_le v i) (hC_H v) (abs_nonneg _) (norm_nonneg _))
                (hC_dH v)
          _ = C * (‖v‖ + 1) := by ring
      calc |v k| * (stdGaussianPDFReal v * |-v i * H i v + fderiv ℝ (H i) v (EuclideanSpace.single i (1 : ℝ))|)
          ≤ ‖v‖ * (stdGaussianPDFReal v * (C * (‖v‖ + 1))) :=
            mul_le_mul (PiLp.norm_apply_le v k) (mul_le_mul_of_nonneg_left h1 (stdGaussianPDFReal_nonneg v))
              (mul_nonneg (stdGaussianPDFReal_nonneg v) (abs_nonneg _)) (norm_nonneg _)
        _ = C * (‖v‖ ^ 2 * stdGaussianPDFReal v + ‖v‖ ^ 1 * stdGaussianPDFReal v) := by ring
  have hP_diff : ∀ i : Fin d, Differentiable ℝ (fun w => P_vel w i) := fun i v => by
    rw [show (fun w => P_vel w i) = fun w => stdGaussianPDFReal w * H i w from funext (hP_eq i)]
    exact (contDiff_stdGaussianPDFReal.differentiable (by simp) v).mul
      ((hH_cd i).differentiable (by simp) v)
  refine ⟨fun i => ?_, fun k => ?_, fun i => (hP_int i).2.1, fun k i => ((hP_int i).2.2 k).2⟩
  · have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : V => (1 : ℝ)) (g := fun w => P_vel w i) (v := EuclideanSpace.single i (1 : ℝ))
      (by simp) (by simpa only [one_mul] using (hP_int i).2.1)
      (by simpa only [one_mul] using (hP_int i).1)
      (fun _ _ => differentiableAt_const _) (fun v _ => hP_diff i v)
    simp only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] at hibp
    exact hibp
  · have hibp_each : ∀ i : Fin d,
        (∫ v : V, v k * fderiv ℝ (fun w => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) =
          - ∫ v : V, (if k = i then (1 : ℝ) else 0) * P_vel v i := by
      intro i
      have hfd_w : ∀ v : V, fderiv ℝ (fun w : V => w k) v (EuclideanSpace.single i (1 : ℝ)) =
          if k = i then (1 : ℝ) else 0 := fun v => by
        have hfd : fderiv ℝ (fun w : V => w k) v = EuclideanSpace.proj (𝕜 := ℝ) k :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
        rw [hfd]
        simp [EuclideanSpace.single, PiLp.single_apply]
      have h1 : Integrable (fun v : V => fderiv ℝ (fun w : V => w k) v
          (EuclideanSpace.single i (1 : ℝ)) * P_vel v i) volume := by
        simp_rw [hfd_w]
        exact (hP_int i).1.const_mul _
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := fun w : V => w k) (g := fun w => P_vel w i) (v := EuclideanSpace.single i (1 : ℝ))
        h1 ((hP_int i).2.2 k).2 ((hP_int i).2.2 k).1
        (fun _ _ => (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt)
        (fun v _ => hP_diff i v)
      simpa only [hfd_w] using hibp
    simp_rw [hibp_each, Finset.sum_neg_distrib]
    have hsum_k : (∑ i : Fin d, ∫ v : V, (if k = i then (1 : ℝ) else 0) * P_vel v i) =
        ∫ v : V, P_vel v k := by
      have hite : ∀ i : Fin d, (∫ v : V, (if k = i then (1 : ℝ) else 0) * P_vel v i) =
          if k = i then ∫ v : V, P_vel v i else 0 := by
        intro i
        by_cases hki : k = i <;> simp [hki]
      simp_rw [hite]
      simp
    rw [hsum_k]
    have hP_split : (fun v : V => P_vel v k) = fun v =>
        -(u x * gradient U x k * (δ * stdGaussianPDFReal v + stdGaussianPDFReal v * f (t, (x, v)))) +
        u x * (stdGaussianPDFReal v * W (t, (x, v)) k) := by
      funext v
      rw [hP_eq k v]
      dsimp [H]
      ring
    have hstd_W : Integrable (fun v : V => stdGaussianPDFReal v * W (t, (x, v)) k) volume := by
      have hW_v : ∃ C_W : ℝ, ∀ v : V, |W (t, (x, v)) k| ≤ C_W := by
        obtain ⟨C_W, hC_W⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
            (hW.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm.continuousOn)
        refine ⟨max C_W 0, fun v => ?_⟩
        by_cases hv : v ∈ closedBall (0 : V) R
        · have h_bd : |W (t, (x, v)) k| ≤ C_W := by simpa [Real.norm_eq_abs] using hC_W ⟨v, hv, rfl⟩
          exact h_bd.trans (le_max_left _ _)
        · rw [mem_closedBall_zero_iff, not_le] at hv
          have h0 := (hsupp (t, (x, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).2
          simp [h0]
      obtain ⟨C_W, hC_W⟩ := hW_v
      refine (integrable_stdGaussianPDFReal.const_mul C_W).mono'
        (contDiff_stdGaussianPDFReal.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          (hW.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
      exact mul_le_mul_of_nonneg_left (hC_W v) (stdGaussianPDFReal_nonneg v) |>.trans_eq (mul_comm _ _)
    have hstd_f : Integrable (fun v : V => stdGaussianPDFReal v * f (t, (x, v))) volume := by
      obtain ⟨_, ⟨M_f, _, hf_le, _⟩, _⟩ :=
        smoothPerturb_support_and_bounds (le_trans ht.1 ht.2) hδ hf hf0 hsupp
      refine (integrable_stdGaussianPDFReal.const_mul M_f).mono'
        (contDiff_stdGaussianPDFReal.continuous.mul
          (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v), abs_of_nonneg (hf0 _)]
      exact mul_le_mul_of_nonneg_left (hf_le t ht (x, v)) (stdGaussianPDFReal_nonneg v) |>.trans_eq (mul_comm _ _)
    have hδ_int : Integrable (fun v : V => δ * stdGaussianPDFReal v) volume :=
      integrable_stdGaussianPDFReal.const_mul δ
    have h_inner_int : Integrable (fun v : V => δ * stdGaussianPDFReal v + stdGaussianPDFReal v * f (t, (x, v))) volume :=
      hδ_int.add hstd_f
    have h_left_int : Integrable (fun v : V => -(u x * gradient U x k * (δ * stdGaussianPDFReal v + stdGaussianPDFReal v * f (t, (x, v))))) volume :=
      (h_inner_int.const_mul _).neg
    have h_right_int : Integrable (fun v : V => u x * (stdGaussianPDFReal v * W (t, (x, v)) k)) volume :=
      hstd_W.const_mul _
    rw [hP_split, integral_add h_left_int h_right_int, integral_neg, integral_const_mul,
      integral_const_mul, integral_add hδ_int hstd_f, integral_const_mul]
    have hmass_std : ∫ v : V, stdGaussianPDFReal v = 1 := by
      have h := setIntegral_stdGaussian_eq (ι := Fin d) MeasurableSet.univ (fun _ : V => (1 : ℝ))
      simpa [probReal_univ] using h.symm
    have hgf_eq : (∫ v : V, stdGaussianPDFReal v * f (t, (x, v))) =
        ∫ v : V, f (t, (x, v)) ∂(stdGaussian V) := by
      rw [← setIntegral_univ (f := fun v : V => f (t, (x, v))) (μ := stdGaussian V),
        setIntegral_stdGaussian_eq MeasurableSet.univ]
      simp [Measure.restrict_univ]
    have hgW_eq : (∫ v : V, stdGaussianPDFReal v * W (t, (x, v)) k) =
        ∫ v : V, W (t, (x, v)) k ∂(stdGaussian V) := by
      rw [← setIntegral_univ (f := fun v : V => W (t, (x, v)) k) (μ := stdGaussian V),
        setIntegral_stdGaussian_eq MeasurableSet.univ]
      simp [Measure.restrict_univ]
    rw [hmass_std, mul_one, hgf_eq, hgW_eq]
    dsimp [smoothPerturbSpatialDensity, smoothPerturbMarginal]
    ring

private lemma smoothPerturb_time_and_space_flux_integrals {T : ℝ} {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (_hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : V) :
    let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
    let ρ : Z → ℝ := fun p => (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
    let tilde_ρ : ℝ × V → ℝ := smoothPerturbSpatialDensity U δ f
    let m : ℝ × V → V := smoothPerturbVel δ f
    ((∫ v : V, fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) = fderiv ℝ tilde_ρ (t, x) (1, 0)) ∧
    (∀ k : Fin d, (∫ v : V, v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0)) ∧
    (∀ i : Fin d, (∫ v : V, fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
      (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x) (0, EuclideanSpace.single i (1 : ℝ))) ∧
    (∀ k : Fin d,
      (∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
      divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x k +
      ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ))) ∧
    Integrable (fun v : V => fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) volume ∧
    (∀ k : Fin d, Integrable (fun v : V => v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) volume) ∧
    (∀ i : Fin d, Integrable (fun v : V => fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
      (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume) ∧
    (∀ k i : Fin d, Integrable (fun v : V => v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
      (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume) := by
  intro u ρ tilde_ρ m
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, _, _⟩ := smoothPerturb_support_and_bounds (le_trans ht.1 ht.2) hδ hf hf0 hsupp
  have htrho_m : ∀ p : ℝ × V, ∀ k : Fin d, tilde_ρ p * m p k = u p.2 * smoothPerturbCurrent f p.1 p.2 k := by
    intro p k
    simp only [tilde_ρ, smoothPerturbSpatialDensity, m, smoothPerturbVel, PiLp.smul_apply, smul_eq_mul]
    have hq0 : smoothPerturbMarginal δ f p.1 p.2 ≠ 0 := (lt_of_lt_of_le hδ (hq_ge p.1 p.2)).ne'
    field_simp
    ring
  have hstress_entry : ∀ p : ℝ × V, ∀ k i : Fin d,
      smoothPerturbStress U δ f p k i + tilde_ρ p * m p k * m p i =
        δ * u p.2 * (if k = i then 1 else 0) +
          u p.2 * ∫ v : V, (v k * v i) * f (p.1, (p.2, v)) ∂(stdGaussian V) := by
    intro p k i
    dsimp [smoothPerturbStress, smoothPerturbSpatialDensity, smoothPerturbCov]
    have hq0 : smoothPerturbMarginal δ f p.1 p.2 ≠ 0 := (lt_of_lt_of_le hδ (hq_ge p.1 p.2)).ne'
    dsimp [tilde_ρ, smoothPerturbSpatialDensity]
    field_simp
    ring
  have hu_cd : ContDiff ℝ ∞ u := (hU.neg.exp).div_const _
  have hL_map : (ℝ × V) × V →L[ℝ] Z :=
    { toFun := fun q => (q.1.1, (q.1.2, q.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) }
  have hL_cd : ContDiff ℝ ∞ (fun q : (ℝ × V) × V => (q.1.1, (q.1.2, q.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hfd_vel_mul : ∀ {φ : V → ℝ} {g : Z → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ g →
      ∀ (d0 : ℝ × V) (v : V),
        fderiv ℝ (fun q : (ℝ × V) × V => φ q.2 * g (q.1.1, (q.1.2, q.2))) ((t, x), v) (d0, 0) =
          φ v * fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0)) := by
    intro φ g hφ hg d0 v
    have h1 : HasFDerivAt (fun q : (ℝ × V) × V => φ q.2)
        ((fderiv ℝ φ v).comp (ContinuousLinearMap.snd ℝ (ℝ × V) V)) ((t, x), v) :=
      ((hφ.differentiable (by simp) v).hasFDerivAt).comp ((t, x), v) hasFDerivAt_snd
    have hL_at := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))).comp ((t, x), v)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, x), v)))).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).comp ((t, x), v)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, x), v)))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, x), v))))
    have h2 := ((hg.differentiable (by simp) (t, (x, v))).hasFDerivAt).comp ((t, x), v) hL_at
    have hev := congrArg (fun A : ((ℝ × V) × V) →L[ℝ] ℝ => A (d0, 0)) (h1.mul h2).fderiv
    change fderiv ℝ (fun q : (ℝ × V) × V => φ q.2 * g (q.1.1, (q.1.2, q.2))) ((t, x), v) (d0, 0) = _ at hev
    simpa [Function.comp_def] using hev
  have hcompact_deriv_int : ∀ {g : Z → ℝ} (hg : ContDiff ℝ ∞ g)
      (hg_out : ∀ p : ℝ × V, ∀ v : V, R < ‖v‖ → g (p.1, (p.2, v)) = 0)
      (d0 : ℝ × V) {m_pow : ℕ} {φ : V → ℝ} (hφ : Continuous φ) (hφ_bd : ∀ v : V, |φ v| ≤ ‖v‖ ^ m_pow),
      (∀ v : V, R < ‖v‖ → fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0)) = 0) ∧
      Integrable (fun v : V => stdGaussianPDFReal v * (φ v * fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0)))) volume := by
    intro g hg hg_out d0 m_pow φ hφ hφ_bd
    have hout : ∀ v : V, R < ‖v‖ → fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0)) = 0 := by
      intro v hv
      have hzero : (fun q : ℝ × V => g (q.1, (q.2, v))) = 0 := funext fun q => hg_out q v hv
      have hcomp := (hg.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp (t, x)
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).prodMk (hasFDerivAt_const v (t, x))))
      have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A d0) hcomp.fderiv
      change fderiv ℝ (fun q : ℝ × V => g (q.1, (q.2, v))) (t, x) d0 =
        fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0)) at hev
      rw [← hev, hzero]
      simp
    have hcont_fd : Continuous (fun v : V => fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0))) :=
      ((hg.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image hcont_fd.norm.continuousOn
    refine ⟨hout, ((integrable_pow_norm_mul_stdGaussianPDFReal (d := d) m_pow).const_mul (max C 0)).mono'
      (contDiff_stdGaussianPDFReal.continuous.mul (hφ.mul hcont_fd)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)⟩
    have hfd_bd : |fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0))| ≤ max C 0 := by
      by_cases hv : v ∈ closedBall (0 : V) R
      · have h_bd : |fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0))| ≤ C := by
          simpa [Real.norm_eq_abs] using hC ⟨v, hv, rfl⟩
        exact h_bd.trans (le_max_left _ _)
      · rw [mem_closedBall_zero_iff, not_le] at hv
        rw [hout v hv, abs_zero]
        exact le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
    calc stdGaussianPDFReal v * (|φ v| * |fderiv ℝ g (t, (x, v)) (d0.1, (d0.2, 0))|)
        ≤ stdGaussianPDFReal v * (‖v‖ ^ m_pow * max C 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hφ_bd v) hfd_bd (abs_nonneg _) (pow_nonneg (norm_nonneg _) _))
            (stdGaussianPDFReal_nonneg v)
      _ = max C 0 * (‖v‖ ^ m_pow * stdGaussianPDFReal v) := by ring
  have hfd_t_ρ : ∀ v : V, fderiv ℝ ρ (t, (x, v)) (1, (0, 0)) =
      stdGaussianPDFReal v * (u x * fderiv ℝ f (t, (x, v)) (1, (0, 0))) := by
    intro v
    have hconst_fn : (fun s : ℝ => ρ (s, (x, v))) = fun s =>
        (stdGaussianPDFReal v * u x) * (δ + f (s, (x, v))) := by
      funext s; dsimp [ρ]; ring
    have hcomp1 := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_const (𝕜 := ℝ) v t))
    have hρ_cd : ContDiff ℝ ∞ ρ :=
      ((hu_cd.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_stdGaussianPDFReal.comp (contDiff_snd.comp contDiff_snd))).mul
        (contDiff_const.add hf)
    have h1 := ((hρ_cd.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp t hcomp1).fderiv
    change fderiv ℝ (fun s : ℝ => ρ (s, (x, v))) t = _ at h1
    have h2 := ((hasFDerivAt_const δ t).add
      ((hf.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp t hcomp1)).const_mul (stdGaussianPDFReal v * u x)
    rw [hconst_fn] at h1
    have heq := congrArg (fun A : ℝ →L[ℝ] ℝ => A (1 : ℝ)) (h1.symm.trans h2.fderiv)
    simpa [mul_assoc] using heq
  have huf_cd : ContDiff ℝ ∞ (fun q : Z => u q.2.1 * f q) :=
    (hu_cd.comp (contDiff_fst.comp contDiff_snd)).mul hf
  have hfd_x_ρ : ∀ i : Fin d, ∀ v : V,
      fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v)) (0, (EuclideanSpace.single i (1 : ℝ), 0)) =
        δ * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) * (stdGaussianPDFReal v * v i) +
          stdGaussianPDFReal v * (v i * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v))
            (0, (EuclideanSpace.single i (1 : ℝ), 0))) := by
    intro i v
    let e := EuclideanSpace.single i (1 : ℝ)
    have hline := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x))
    have hρv_cd : ContDiff ℝ ∞ (fun q : Z => ρ q * q.2.2 i) :=
      (((hu_cd.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_stdGaussianPDFReal.comp (contDiff_snd.comp contDiff_snd))).mul
        (contDiff_const.add hf)).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          (contDiff_snd.comp contDiff_snd))
    have h1 := ((hρv_cd.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp x hline).fderiv
    have hline_uf : fderiv ℝ (fun y : V => u y * f (t, (y, v))) x e =
        fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)) := by
      have hc := ((huf_cd.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp x hline).fderiv
      have hev := congrArg (fun A : V →L[ℝ] ℝ => A e) hc
      change fderiv ℝ (fun y : V => u y * f (t, (y, v))) x e = _ at hev
      simpa using hev
    have hfn_eq : (fun y : V => ρ (t, (y, v)) * v i) = fun y =>
        stdGaussianPDFReal v * v i * (δ * u y + u y * f (t, (y, v))) := by
      funext y; dsimp [ρ]; ring
    have huf_diff : HasFDerivAt (fun y : V => u y * f (t, (y, v)))
        (fderiv ℝ (fun y : V => u y * f (t, (y, v))) x) x :=
      ((hu_cd.differentiable (by simp) x).mul
        (((hf.differentiable (by simp) (t, (x, v))).hasFDerivAt.comp x hline).differentiableAt)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : V => stdGaussianPDFReal v * v i * (δ * u y + u y * f (t, (y, v))))
        ((stdGaussianPDFReal v * v i) •
          (δ • fderiv ℝ u x + fderiv ℝ (fun y : V => u y * f (t, (y, v))) x)) x :=
      (((hu_cd.differentiable (by simp) x).hasFDerivAt.const_mul δ).add huf_diff).const_mul _
    change fderiv ℝ (fun y : V => ρ (t, (y, v)) * v i) x = _ at h1
    rw [hfn_eq] at h1
    have heq := congrArg (fun A : V →L[ℝ] ℝ => A e) (h1.symm.trans h2.fderiv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, smul_apply,
      add_apply, smul_eq_mul] at heq
    rw [heq, hline_uf]
    ring
  have hg_std_int : ∀ (ψ : V → ℝ),
      (∫ v : V, stdGaussianPDFReal v * ψ v) = ∫ v : V, ψ v ∂(stdGaussian V) := by
    intro ψ
    rw [← setIntegral_univ (f := fun v : V => stdGaussianPDFReal v * ψ v) (μ := volume)]
    have hsmul : (fun v : V => stdGaussianPDFReal v * ψ v) = fun v => stdGaussianPDFReal v • ψ v :=
      funext fun v => (smul_eq_mul _ _).symm
    rw [hsmul, ← setIntegral_stdGaussian_eq MeasurableSet.univ ψ, setIntegral_univ]
  have hstd_vi_int : ∀ i : Fin d, Integrable (fun v : V => stdGaussianPDFReal v * v i) volume := by
    intro i
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).mono'
      (contDiff_stdGaussianPDFReal.continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v), pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (stdGaussianPDFReal_nonneg v)
  have hmean_zero : ∀ i : Fin d, ∫ v : V, stdGaussianPDFReal v * v i = 0 := by
    intro i
    let e : V := EuclideanSpace.single i (1 : ℝ)
    have h1 : Integrable (fun v : V => fderiv ℝ (fun _ : V => (1 : ℝ)) v e * stdGaussianPDFReal v) volume := by
      simp
    have hneg_eq : (fun v : V => (1 : ℝ) * fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v e) =
        fun v => -(stdGaussianPDFReal v * v i) := by
      funext v
      rw [one_mul, fderiv_stdGaussianPDFReal_apply, EuclideanSpace.inner_single_right, conj_trivial]
      simp
    have h2 : Integrable (fun v : V => (1 : ℝ) * fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v e) volume := by
      rw [hneg_eq]
      exact (hstd_vi_int i).neg
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2
      (by simpa only [one_mul] using integrable_stdGaussianPDFReal (ι := Fin d))
      (fun _ _ => differentiableAt_const _)
      (fun v _ => contDiff_stdGaussianPDFReal.differentiable (by simp) v)
    rw [hneg_eq] at hibp
    simp only [fderiv_const_apply, zero_apply, zero_mul, integral_zero] at hibp
    have hneg0 : ∫ v : V, -(stdGaussianPDFReal v * v i) = 0 := by
      have := congrArg Neg.neg hibp.symm
      simpa using this
    rw [integral_neg, neg_eq_zero] at hneg0
    exact hneg0
  have hcov_std : ∀ k i : Fin d,
      Integrable (fun v : V => stdGaussianPDFReal v * (v k * v i)) volume ∧
      (∫ v : V, stdGaussianPDFReal v * (v k * v i)) = if k = i then 1 else 0 := by
    intro k i
    refine ⟨?_, ?_⟩
    · refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).mono'
        (contDiff_stdGaussianPDFReal.continuous.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v), abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (PiLp.norm_apply_le v k) (PiLp.norm_apply_le v i)
          (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
        (stdGaussianPDFReal_nonneg v)
    · rw [hg_std_int (fun v : V => v k * v i), integral_coord_mul_stdGaussian k i]
  have hf_out : ∀ p : ℝ × V, ∀ v : V, R < ‖v‖ → f (p.1, (p.2, v)) = 0 := fun p v hv =>
    (hsupp (p.1, (p.2, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).1
  have huf_out : ∀ p : ℝ × V, ∀ v : V, R < ‖v‖ → u p.2 * f (p.1, (p.2, v)) = 0 := fun p v hv => by
    rw [hf_out p v hv, mul_zero]
  have h1 : (∫ v : V, fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) = fderiv ℝ tilde_ρ (t, x) (1, 0) := by
    simp_rw [hfd_t_ρ]
    have hmul_out : (fun v : V => stdGaussianPDFReal v * (u x * fderiv ℝ f (t, (x, v)) (1, (0, 0)))) =
        fun v => u x * (stdGaussianPDFReal v * fderiv ℝ f (t, (x, v)) (1, (0, 0))) := by
      funext v; ring
    rw [hmul_out, integral_const_mul, hg_std_int]
    have hfd_q := fderiv_integral_of_compact_vel_apply (κ := stdGaussian V) (R := R)
      (ψ := fun q : (ℝ × V) × V => f (q.1.1, (q.1.2, q.2)))
      (hf.comp hL_cd) hf_out (t, x) (1, 0)
    have hfd_eq : ∀ v : V, fderiv ℝ (fun q : (ℝ × V) × V => f (q.1.1, (q.1.2, q.2))) ((t, x), v) ((1, 0), 0) =
        fderiv ℝ f (t, (x, v)) (1, (0, 0)) := by
      intro v
      simpa [one_mul] using hfd_vel_mul (φ := fun _ => (1 : ℝ)) contDiff_const hf (1, 0) v
    simp_rw [hfd_eq] at hfd_q
    rw [← hfd_q]
    have hmarg_u : (fun p : ℝ × V => tilde_ρ p) = fun p =>
        u p.2 * (δ + ∫ v : V, f (p.1, (p.2, v)) ∂(stdGaussian V)) := by
      funext p; dsimp [tilde_ρ, smoothPerturbSpatialDensity, smoothPerturbMarginal]; ring
    have hu_comp := ((hu_cd.differentiable (by simp) x).hasFDerivAt).comp (t, x)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := V) (p := (t, x)))
    change HasFDerivAt (fun p : ℝ × V => u p.2)
      ((fderiv ℝ u x).comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, x) at hu_comp
    have hm_int_cd : ContDiff ℝ ∞ (fun p : ℝ × V => ∫ v : V, f (p.1, (p.2, v)) ∂(stdGaussian V)) :=
      contDiff_integral_of_compact_vel (κ := stdGaussian V) (R := R)
        (hf.comp hL_cd) hf_out
    have hq_comp := (hasFDerivAt_const δ (t, x)).add
      (hm_int_cd.differentiable (by simp) (t, x)).hasFDerivAt
    rw [zero_add] at hq_comp
    change HasFDerivAt (fun p : ℝ × V => δ + ∫ v : V, f (p.1, (p.2, v)) ∂(stdGaussian V))
      (fderiv ℝ (fun p : ℝ × V => ∫ v : V, f (p.1, (p.2, v)) ∂(stdGaussian V)) (t, x)) (t, x) at hq_comp
    have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (1, 0)) (hu_comp.mul hq_comp).fderiv
    change fderiv ℝ (fun p : ℝ × V => u p.2 * (δ + ∫ v : V, f (p.1, (p.2, v)) ∂(stdGaussian V))) (t, x) (1, 0) = _ at hev
    rw [← hmarg_u] at hev
    simpa using hev.symm
  have h2 : ∀ k : Fin d, (∫ v : V, v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0) := by
    intro k
    have hmul_out : (fun v : V => v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
        fun v => u x * (stdGaussianPDFReal v * (v k * fderiv ℝ f (t, (x, v)) (1, (0, 0)))) := by
      funext v; rw [hfd_t_ρ]; ring
    rw [hmul_out, integral_const_mul, hg_std_int]
    have hfd_q := fderiv_integral_of_compact_vel_apply (κ := stdGaussian V) (R := R)
      (ψ := fun q : (ℝ × V) × V => q.2 k * f (q.1.1, (q.1.2, q.2)))
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd).mul (hf.comp hL_cd))
      (fun p v hv => by rw [hf_out p v hv, mul_zero]) (t, x) (1, 0)
    have hfd_eq : ∀ v : V,
        fderiv ℝ (fun q : (ℝ × V) × V => q.2 k * f (q.1.1, (q.1.2, q.2))) ((t, x), v) ((1, 0), 0) =
          v k * fderiv ℝ f (t, (x, v)) (1, (0, 0)) := fun v =>
      hfd_vel_mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff) hf (1, 0) v
    simp_rw [hfd_eq] at hfd_q
    rw [← hfd_q]
    have hj_eq : (fun p : ℝ × V => ∫ v : V, v k * f (p.1, (p.2, v)) ∂(stdGaussian V)) =
        fun p => smoothPerturbCurrent f p.1 p.2 k := by
      funext p
      dsimp [smoothPerturbCurrent]
      have hf_int_v : Integrable (fun v : V => f (p.1, (p.2, v)) • v) (stdGaussian V) := by
        have hcont : Continuous (fun v : V => f (p.1, (p.2, v)) • v) :=
          (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).smul continuous_id
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image hcont.norm.continuousOn
        refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ closedBall (0 : V) R
        · have h_bd : ‖f (p.1, (p.2, v)) • v‖ ≤ C := hC ⟨v, hv, rfl⟩
          exact h_bd.trans (le_max_left _ _)
        · rw [mem_closedBall_zero_iff, not_le] at hv
          rw [hf_out p v hv, zero_smul, norm_zero]
          exact le_max_right _ _
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hf_int_v
      change ∫ v : V, (f (p.1, (p.2, v)) • v) k ∂(stdGaussian V) =
        (∫ v : V, f (p.1, (p.2, v)) • v ∂(stdGaussian V)) k at hproj
      rw [← hproj]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [smul_eq_mul, mul_comm]
    rw [hj_eq]
    have htrho_m_fn : (fun p : ℝ × V => tilde_ρ p * m p k) =
        fun p => u p.2 * smoothPerturbCurrent f p.1 p.2 k := funext fun p => htrho_m p k
    have hu_comp := ((hu_cd.differentiable (by simp) x).hasFDerivAt).comp (t, x)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := V) (p := (t, x)))
    change HasFDerivAt (fun p : ℝ × V => u p.2)
      ((fderiv ℝ u x).comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, x) at hu_comp
    have hj_k_cd : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbCurrent f p.1 p.2 k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hcd.2.1
    have hj_comp : HasFDerivAt (fun p : ℝ × V => smoothPerturbCurrent f p.1 p.2 k)
        (fderiv ℝ (fun p : ℝ × V => smoothPerturbCurrent f p.1 p.2 k) (t, x)) (t, x) :=
      (hj_k_cd.differentiable (by simp) (t, x)).hasFDerivAt
    have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (1, 0)) (hu_comp.mul hj_comp).fderiv
    change fderiv ℝ (fun p : ℝ × V => u p.2 * smoothPerturbCurrent f p.1 p.2 k) (t, x) (1, 0) = _ at hev
    rw [← htrho_m_fn] at hev
    simpa using hev.symm
  have h3_int : ∀ i : Fin d,
      Integrable (fun v : V => fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume := by
    intro i
    simp_rw [hfd_x_ρ i]
    have h1' := (hstd_vi_int i).const_mul (δ * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)))
    have h2' := (hcompact_deriv_int huf_cd huf_out (0, EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous (by
        intro v; change |v i| ≤ ‖v‖ ^ 1; rw [pow_one]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)).2
    exact h1'.add h2'
  have h3 : ∀ i : Fin d, (∫ v : V, fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
      (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x) (0, EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    simp_rw [hfd_x_ρ i]
    have h1' := (hstd_vi_int i).const_mul (δ * fderiv ℝ u x e)
    have h2' := (hcompact_deriv_int huf_cd huf_out (0, e)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous (by
        intro v; change |v i| ≤ ‖v‖ ^ 1; rw [pow_one]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)).2
    change Integrable (fun v : V => stdGaussianPDFReal v * (v i *
      fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)))) volume at h2'
    rw [integral_add h1' h2', integral_const_mul, hmean_zero i, mul_zero, zero_add]
    rw [hg_std_int (fun v => v i * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)))]
    have hfd_q := fderiv_integral_of_compact_vel_apply (κ := stdGaussian V) (R := R)
      (ψ := fun q : (ℝ × V) × V => q.2 i * (u q.1.2 * f (q.1.1, (q.1.2, q.2))))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).mul (huf_cd.comp hL_cd))
      (fun p v hv => by dsimp only; rw [huf_out p v hv, mul_zero]) (t, x) (0, e)
    have hfd_eq : ∀ v : V,
        fderiv ℝ (fun q : (ℝ × V) × V => q.2 i * (u q.1.2 * f (q.1.1, (q.1.2, q.2)))) ((t, x), v) ((0, e), 0) =
          v i * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)) := fun v =>
      hfd_vel_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) huf_cd (0, e) v
    simp_rw [hfd_eq] at hfd_q
    rw [← hfd_q]
    have hfn_eq : (fun p : ℝ × V => ∫ v : V, v i * (u p.2 * f (p.1, (p.2, v))) ∂(stdGaussian V)) =
        fun p => tilde_ρ p * m p i := by
      funext p
      rw [htrho_m p i]
      dsimp [smoothPerturbCurrent]
      have hf_int_v : Integrable (fun v : V => f (p.1, (p.2, v)) • v) (stdGaussian V) := by
        have hcont : Continuous (fun v : V => f (p.1, (p.2, v)) • v) :=
          (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).smul continuous_id
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image hcont.norm.continuousOn
        refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ closedBall (0 : V) R
        · have h_bd : ‖f (p.1, (p.2, v)) • v‖ ≤ C := hC ⟨v, hv, rfl⟩
          exact h_bd.trans (le_max_left _ _)
        · rw [mem_closedBall_zero_iff, not_le] at hv
          rw [hf_out p v hv, zero_smul, norm_zero]
          exact le_max_right _ _
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf_int_v
      change ∫ v : V, (f (p.1, (p.2, v)) • v) i ∂(stdGaussian V) =
        (∫ v : V, f (p.1, (p.2, v)) • v ∂(stdGaussian V)) i at hproj
      rw [← hproj, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [smul_eq_mul]; ring
    rw [hfn_eq]
  have h4_int : ∀ k i : Fin d,
      Integrable (fun v : V => v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume := by
    intro k i
    have heq : (fun v : V => v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
        fun v => (δ * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) * (stdGaussianPDFReal v * (v k * v i)) +
          stdGaussianPDFReal v * ((v k * v i) * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v))
            (0, (EuclideanSpace.single i (1 : ℝ), 0))) := by
      funext v; rw [hfd_x_ρ i v]; ring
    rw [heq]
    refine ((hcov_std k i).1.const_mul _).add
      ((hcompact_deriv_int huf_cd huf_out (0, EuclideanSpace.single i (1 : ℝ)) (m_pow := 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
        (fun v => ?_)).2)
    change |v k * v i| ≤ ‖v‖ ^ 2
    rw [abs_mul]
    exact (mul_le_mul (PiLp.norm_apply_le v k) (PiLp.norm_apply_le v i)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
  have h4 : ∀ k : Fin d,
      (∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
      divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x k +
      ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ)) := by
    intro k
    have heach : ∀ i : Fin d,
        (∫ v : V, v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
          (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
          fderiv ℝ (fun y : V => smoothPerturbStress U δ f (t, y) k i) x (EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) (t, x) (0, EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have heq : (fun v : V => v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v)) (0, (e, 0))) =
          fun v => (δ * fderiv ℝ u x e) * (stdGaussianPDFReal v * (v k * v i)) +
            stdGaussianPDFReal v * ((v k * v i) * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0))) := by
        funext v; rw [hfd_x_ρ i v]; ring
      have h2' := (hcompact_deriv_int huf_cd huf_out (0, e)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
        (fun v => by
          change |v k * v i| ≤ ‖v‖ ^ 2
          rw [abs_mul]
          exact (mul_le_mul (PiLp.norm_apply_le v k) (PiLp.norm_apply_le v i)
            (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)).2
      change Integrable (fun v : V => stdGaussianPDFReal v * ((v k * v i) *
        fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)))) volume at h2'
      rw [heq, integral_add ((hcov_std k i).1.const_mul _) h2', integral_const_mul,
        (hcov_std k i).2]
      rw [hg_std_int (fun v => (v k * v i) * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)))]
      have hfd_q := fderiv_integral_of_compact_vel_apply (κ := stdGaussian V) (R := R)
        (ψ := fun q : (ℝ × V) × V => (q.2 k * q.2 i) * (u q.1.2 * f (q.1.1, (q.1.2, q.2))))
        ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd).mul (huf_cd.comp hL_cd))
        (fun p v hv => by dsimp only; rw [huf_out p v hv, mul_zero]) (t, x) (0, e)
      have hfd_eq : ∀ v : V,
          fderiv ℝ (fun q : (ℝ × V) × V => (q.2 k * q.2 i) * (u q.1.2 * f (q.1.1, (q.1.2, q.2))))
            ((t, x), v) ((0, e), 0) =
            (v k * v i) * fderiv ℝ (fun q : Z => u q.2.1 * f q) (t, (x, v)) (0, (e, 0)) := fun v =>
        hfd_vel_mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) huf_cd (0, e) v
      simp_rw [hfd_eq] at hfd_q
      rw [← hfd_q]
      have hfn_uf : (fun p : ℝ × V => ∫ v : V, (v k * v i) * (u p.2 * f (p.1, (p.2, v))) ∂(stdGaussian V)) =
          fun p => u p.2 * ∫ v : V, (v k * v i) * f (p.1, (p.2, v)) ∂(stdGaussian V) := by
        funext p
        rw [← integral_const_mul]
        congr 1; funext v; ring
      rw [hfn_uf]
      have hδ_fd : (δ * fderiv ℝ u x e) * (if k = i then (1 : ℝ) else 0) =
          fderiv ℝ (fun p : ℝ × V => δ * u p.2 * (if k = i then (1 : ℝ) else 0)) (t, x) (0, e) := by
        have hcomp := (((hu_cd.differentiable (by simp) x).hasFDerivAt.comp (t, x)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := V) (p := (t, x)))).const_mul δ).mul_const
          (if k = i then (1 : ℝ) else 0)
        have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (0, e)) hcomp.fderiv
        change fderiv ℝ (fun p : ℝ × V => δ * u p.2 * (if k = i then (1 : ℝ) else 0)) (t, x) (0, e) = _ at hev
        have hsnd : (ContinuousLinearMap.snd ℝ ℝ V) (0, e) = e := rfl
        rw [hev]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, hsnd, smul_eq_mul]
        ring
      rw [hδ_fd]
      have hA_cd : ContDiff ℝ ∞ (fun p : ℝ × V => δ * u p.2 * (if k = i then (1 : ℝ) else 0)) :=
        ((contDiff_const.mul (hu_cd.comp contDiff_snd)).mul contDiff_const)
      have hB_cd : ContDiff ℝ ∞ (fun p : ℝ × V => u p.2 * ∫ v : V, (v k * v i) * f (p.1, (p.2, v)) ∂(stdGaussian V)) :=
        (hu_cd.comp contDiff_snd).mul (contDiff_integral_of_compact_vel (κ := stdGaussian V) (R := R)
          (ψ := fun q : (ℝ × V) × V => (q.2 k * q.2 i) * f (q.1.1, (q.1.2, q.2)))
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.mul
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd |>.mul (hf.comp hL_cd))
          (fun p v hv => by dsimp only; rw [hf_out p v hv, mul_zero]))
      have hAB_fd := (hA_cd.differentiable (by simp) (t, x)).hasFDerivAt.add
        (hB_cd.differentiable (by simp) (t, x)).hasFDerivAt
      have hAB_ev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (0, e)) hAB_fd.fderiv
      rw [add_apply] at hAB_ev
      change fderiv ℝ (fun p : ℝ × V =>
          δ * u p.2 * (if k = i then (1 : ℝ) else 0) +
            u p.2 * ∫ v : V, (v k * v i) * f (p.1, (p.2, v)) ∂(stdGaussian V)) (t, x) (0, e) = _ at hAB_ev
      rw [← hAB_ev]
      have hsum_fn : (fun p : ℝ × V =>
          δ * u p.2 * (if k = i then (1 : ℝ) else 0) +
            u p.2 * ∫ v : V, (v k * v i) * f (p.1, (p.2, v)) ∂(stdGaussian V)) =
          fun p => smoothPerturbStress U δ f p k i + tilde_ρ p * m p k * m p i := by
        funext p; exact (hstress_entry p k i).symm
      rw [hsum_fn]
      have hS_cd : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbStress U δ f p k i) :=
        hcd.2.2.2.2.2.1 k i
      have hM_cd : ContDiff ℝ ∞ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) :=
        (hcd.2.2.2.1.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hcd.2.2.1)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hcd.2.2.1)
      have hSM_fd := (hS_cd.differentiable (by simp) (t, x)).hasFDerivAt.add
        (hM_cd.differentiable (by simp) (t, x)).hasFDerivAt
      have hSM_ev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (0, e)) hSM_fd.fderiv
      rw [add_apply] at hSM_ev
      change fderiv ℝ (fun p : ℝ × V => smoothPerturbStress U δ f p k i + tilde_ρ p * m p k * m p i)
        (t, x) (0, e) = _ at hSM_ev
      rw [hSM_ev]
      have hline := ((hS_cd.differentiable (by simp) (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
      have hev := congrArg (fun A : V →L[ℝ] ℝ => A e) hline
      change fderiv ℝ (fun y : V => smoothPerturbStress U δ f (t, y) k i) x e =
        fderiv ℝ (fun p : ℝ × V => smoothPerturbStress U δ f p k i) (t, x) (0, e) at hev
      rw [← hev]
    simp_rw [heach, Finset.sum_add_distrib]
    congr 1
  refine ⟨h1, h2, h3, h4, ?_, ?_, h3_int, h4_int⟩
  · have heq : (fun v : V => fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
        fun v => u x * (stdGaussianPDFReal v * (1 * fderiv ℝ f (t, (x, v)) (1, (0, 0)))) := by
      funext v; rw [hfd_t_ρ]; ring
    rw [heq]
    exact ((hcompact_deriv_int hf hf_out (1, 0) (m_pow := 0) continuous_const
      (by intro v; simp)).2).const_mul _
  · intro k
    have heq : (fun v : V => v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
        fun v => u x * (stdGaussianPDFReal v * (v k * fderiv ℝ f (t, (x, v)) (1, (0, 0)))) := by
      funext v; rw [hfd_t_ρ]; ring
    rw [heq]
    exact ((hcompact_deriv_int hf hf_out (1, 0)
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous (by
        intro v; change |v k| ≤ ‖v‖ ^ 1; rw [pow_one]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k)).2).const_mul _

/-- Pointwise spatial continuity equation and momentum / material acceleration identity for a smooth
compact perturbation solving the weak kinetic continuity equation. -/
theorem smoothPerturb_pointwise_continuity_and_momentum {T : ℝ} {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hdiv : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
        let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
        let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
        (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F)))) :
    ∀ t ∈ Ioo 0 T, ∀ x : V,
      let tilde_ρ : ℝ × V → ℝ := smoothPerturbSpatialDensity U δ f
      let m : ℝ × V → V := smoothPerturbVel δ f
      (fderiv ℝ tilde_ρ (t, x) (1, 0) +
        ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x)
          (0, EuclideanSpace.single i (1 : ℝ)) = 0) ∧
      (tilde_ρ (t, x) • fderiv ℝ m (t, x) (1, m (t, x)) =
        -divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x -
        tilde_ρ (t, x) • gradient U x +
        tilde_ρ (t, x) • smoothPerturbAvgControl δ f W (t, x)) := by
  intro t ht x tilde_ρ m
  let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
  let ρ : Z → ℝ := fun p => (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
  let F : Z → V := fun p => (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
  let J : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))
  have hu_cd : ContDiff ℝ ∞ u := (hU.neg.exp).div_const _
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    ((hu_cd.comp (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_stdGaussianPDFReal.comp (contDiff_snd.comp contDiff_snd))).mul
      (contDiff_const.add hf)
  have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (contDiff_infty_iff_fderiv.mp hU).2
  have hF_cd : ContDiff ℝ ∞ F :=
    ((hu_cd.comp (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_stdGaussianPDFReal.comp (contDiff_snd.comp contDiff_snd))).smul hW
  have hJ_cd : ContDiff ℝ 1 J := by
    refine (hρ_cd.prodMk ((hρ_cd.smul (contDiff_snd.comp contDiff_snd)).prodMk
      ((hρ_cd.smul (hgradU_cd.comp (contDiff_fst.comp contDiff_snd))).neg.add hF_cd))).of_le
      (by simp)
  have hdiv_pt : ∀ v : V, classicalDivPhase J (t, (x, v)) = 0 := fun v =>
    classicalDivPhase_eq_zero_of_hasWeakDivergenceZero hJ_cd hdiv (t, (x, v)) ⟨ht, mem_univ _⟩
  let P_vel : V → V := fun v =>
    -((u x * stdGaussianPDFReal v * (δ + f (t, (x, v)))) • gradient U x) +
      (u x * stdGaussianPDFReal v) • W (t, (x, v))
  have hJ_vel_eq : ∀ v : V, ∀ i : Fin d,
      fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v)) (0, (0, EuclideanSpace.single i (1 : ℝ))) =
        fderiv ℝ (fun w : V => P_vel w i) v (EuclideanSpace.single i (1 : ℝ)) := by
    intro v i
    let e := EuclideanSpace.single i (1 : ℝ)
    have hline := (hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
    have hJ2i_cd : ContDiff ℝ 1 (fun q : Z => (J q).2.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp hJ_cd))
    have hcomp := ((hJ2i_cd.differentiable one_ne_zero (t, (x, v))).hasFDerivAt.comp v hline).fderiv
    have hfn : (fun w : V => (J (t, (x, w))).2.2 i) = fun w => P_vel w i := by
      funext w; simp [J, P_vel, ρ, F, mul_assoc]
    have hev := congrArg (fun A : V →L[ℝ] ℝ => A e) hcomp
    change fderiv ℝ (fun w : V => (J (t, (x, w))).2.2 i) v e = _ at hev
    rw [hfn] at hev
    simpa using hev.symm
  have hJ_space_eq : ∀ v : V, ∀ i : Fin d,
      fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v)) (0, (EuclideanSpace.single i (1 : ℝ), 0)) =
        fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v)) (0, (EuclideanSpace.single i (1 : ℝ), 0)) := by
    intro v i; rfl
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨hvd1, hvd2, hvd_int1, hvd_int2⟩ :=
    smoothPerturb_velDiv_integrals hU hZ hδ hf hf0 hW hsupp ht_icc x
  obtain ⟨hflux1, hflux2, hflux3, hflux4, hfl_int1, hfl_int2, hfl_int3, hfl_int4⟩ :=
    smoothPerturb_time_and_space_flux_integrals hU hZ hδ hf hf0 hW hsupp ht_icc x
  have hcont_eq : fderiv ℝ tilde_ρ (t, x) (1, 0) +
      ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ)) = 0 := by
    have hint_zero : (∫ v : V, classicalDivPhase J (t, (x, v))) = 0 := by
      simp_rw [hdiv_pt]; simp
    have hsum1 : Integrable (fun v : V => ∑ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v)) (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
      integrable_finsetSum Finset.univ fun i _ => by simpa only [hJ_space_eq _ i] using hfl_int3 i
    have hsum2 : Integrable (fun v : V => ∑ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v)) (0, (0, EuclideanSpace.single i (1 : ℝ)))) volume :=
      integrable_finsetSum Finset.univ fun i _ => by
        simpa only [hJ_vel_eq _ i] using hvd_int1 i
    have hexpand_int : (∫ v : V, classicalDivPhase J (t, (x, v))) =
        (∫ v : V, fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) +
        (∑ i : Fin d, ∫ v : V, fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
          (0, (EuclideanSpace.single i (1 : ℝ), 0))) +
        (∑ i : Fin d, ∫ v : V, fderiv ℝ (fun w : V => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) := by
      have h_in0 : Integrable (fun v : V => fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0))) volume :=
        hfl_int1
      have h_in01 : Integrable (fun v : V =>
          fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0)) +
          ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v))
            (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
        h_in0.add hsum1
      have hfun_eq : (fun v : V => classicalDivPhase J (t, (x, v))) =
          fun v => (fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0)) +
            ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v))
              (0, (EuclideanSpace.single i (1 : ℝ), 0))) +
            ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v))
              (0, (0, EuclideanSpace.single i (1 : ℝ))) := rfl
      rw [hfun_eq, integral_add h_in01 hsum2, integral_add h_in0 hsum1]
      rw [integral_finsetSum Finset.univ fun i _ => by simpa only [hJ_space_eq _ i] using hfl_int3 i]
      rw [integral_finsetSum Finset.univ fun i _ => by simpa only [hJ_vel_eq _ i] using hvd_int1 i]
      simp_rw [hJ_space_eq, hJ_vel_eq]
      rfl
    rw [hint_zero] at hexpand_int
    have hfl1 : (∫ v : V, fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) = fderiv ℝ tilde_ρ (t, x) (1, 0) :=
      hflux1
    have hfl3 : ∀ i : Fin d, (∫ v : V, fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
        (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
        fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x) (0, EuclideanSpace.single i (1 : ℝ)) :=
      hflux3
    have hvd1' : ∀ i : Fin d, (∫ v : V, fderiv ℝ (fun w : V => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) = 0 :=
      hvd1
    rw [hfl1] at hexpand_int
    simp [hfl3, hvd1'] at hexpand_int
    exact hexpand_int.symm
  refine ⟨hcont_eq, ?_⟩
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, _, _⟩ := smoothPerturb_support_and_bounds (le_trans ht_icc.1 ht_icc.2) hδ hf hf0 hsupp
  have hm_cd : ContDiff ℝ ∞ m := hcd.2.2.1
  have htrho_cd : ContDiff ℝ ∞ tilde_ρ := hcd.2.2.2.1
  have hW_int : Integrable (fun v : V => W (t, (x, v))) (stdGaussian V) := by
    have hcont : Continuous (fun v : V => W (t, (x, v))) :=
      hW.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    obtain ⟨C_W, hC_W⟩ := (isCompact_closedBall (0 : V) R).bddAbove_image hcont.norm.continuousOn
    refine (integrable_const (max C_W 0)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ closedBall (0 : V) R
    · exact (hC_W ⟨v, hv, rfl⟩).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hv
      have h0 := (hsupp (t, (x, v)) (by rw [mem_closedBall_zero_iff, not_le]; exact hv.trans_le (le_max_right _ _))).2
      rw [h0, norm_zero]
      exact le_max_right _ _
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hmom_k :
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0) +
      divMat (fun y : V => smoothPerturbStress U δ f (t, y)) x k +
      ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ)) +
      (tilde_ρ (t, x) * gradient U x k - u x * ∫ v : V, W (t, (x, v)) k ∂(stdGaussian V)) = 0 := by
    have hint_zero : (∫ v : V, v k * classicalDivPhase J (t, (x, v))) = 0 := by
      simp_rw [hdiv_pt, mul_zero]; simp
    have hsum1 : Integrable (fun v : V => v k * ∑ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v)) (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume := by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun i _ => by simpa only [hJ_space_eq _ i] using hfl_int4 k i
    have hsum2 : Integrable (fun v : V => v k * ∑ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v)) (0, (0, EuclideanSpace.single i (1 : ℝ)))) volume := by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun i _ => by simpa only [hJ_vel_eq _ i] using hvd_int2 k i
    have hexpand : (∫ v : V, v k * classicalDivPhase J (t, (x, v))) =
        (∫ v : V, v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) +
        (∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
          (0, (EuclideanSpace.single i (1 : ℝ), 0))) +
        (∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun w : V => P_vel w i) v (EuclideanSpace.single i (1 : ℝ))) := by
      have hsplit : (fun v : V => v k * classicalDivPhase J (t, (x, v))) =
          fun v => (v k * fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0)) +
            v k * ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v))
              (0, (EuclideanSpace.single i (1 : ℝ), 0))) +
            v k * ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v))
              (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
        funext v; dsimp [classicalDivPhase]; ring
      have h_in1 : Integrable (fun v : V => v k * fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0))) volume :=
        hfl_int2 k
      have h_in1s1 : Integrable (fun v : V =>
          v k * fderiv ℝ (fun q : Z => (J q).1) (t, (x, v)) (1, (0, 0)) +
          v k * ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v))
            (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
        h_in1.add hsum1
      rw [hsplit, integral_add h_in1s1 hsum2, integral_add h_in1 hsum1]
      have hss1 : (∫ v : V, v k * ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.1 i) (t, (x, v))
          (0, (EuclideanSpace.single i (1 : ℝ), 0))) =
          ∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun q : Z => ρ q * q.2.2 i) (t, (x, v))
            (0, (EuclideanSpace.single i (1 : ℝ), 0)) := by
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum Finset.univ fun i _ => by simpa only [hJ_space_eq _ i] using hfl_int4 k i]
        simp_rw [hJ_space_eq]
      have hss2 : (∫ v : V, v k * ∑ i : Fin d, fderiv ℝ (fun q : Z => (J q).2.2 i) (t, (x, v))
          (0, (0, EuclideanSpace.single i (1 : ℝ)))) =
          ∑ i : Fin d, ∫ v : V, v k * fderiv ℝ (fun w : V => P_vel w i) v
            (EuclideanSpace.single i (1 : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum Finset.univ fun i _ => by simpa only [hJ_vel_eq _ i] using hvd_int2 k i]
        simp_rw [hJ_vel_eq]
      rw [hss1, hss2]
    rw [hint_zero] at hexpand
    have hfl2 : (∫ v : V, v k * fderiv ℝ ρ (t, (x, v)) (1, (0, 0))) =
        fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0) := hflux2 k
    rw [hfl2, hflux4 k, hvd2 k] at hexpand
    linarith
  have hm_k_cd : ContDiff ℝ ∞ (fun p : ℝ × V => m p k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hm_cd
  have hprod_t : fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0) =
      tilde_ρ (t, x) * fderiv ℝ (fun p : ℝ × V => m p k) (t, x) (1, 0) +
        m (t, x) k * fderiv ℝ tilde_ρ (t, x) (1, 0) := by
    have hd := (htrho_cd.differentiable (by simp) (t, x)).hasFDerivAt.mul
      (hm_k_cd.differentiable (by simp) (t, x)).hasFDerivAt
    have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (1, 0)) hd.fderiv
    change fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k) (t, x) (1, 0) = _ at hev
    simpa [add_apply, smul_apply, smul_eq_mul, mul_comm, mul_assoc, add_comm] using hev
  have hprod_x : ∀ i : Fin d,
      fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p k * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ)) =
        (tilde_ρ (t, x) * m (t, x) i) * fderiv ℝ (fun p : ℝ × V => m p k) (t, x)
          (0, EuclideanSpace.single i (1 : ℝ)) +
        m (t, x) k * fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x)
          (0, EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hswap : (fun p : ℝ × V => tilde_ρ p * m p k * m p i) =
        fun p => (tilde_ρ p * m p i) * m p k := by funext p; ring
    have hmi_cd : ContDiff ℝ ∞ (fun p : ℝ × V => tilde_ρ p * m p i) :=
      htrho_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hm_cd)
    have hd := (hmi_cd.differentiable (by simp) (t, x)).hasFDerivAt.mul
      (hm_k_cd.differentiable (by simp) (t, x)).hasFDerivAt
    have hev := congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (0, EuclideanSpace.single i (1 : ℝ))) hd.fderiv
    change fderiv ℝ (fun p : ℝ × V => (tilde_ρ p * m p i) * m p k) (t, x)
      (0, EuclideanSpace.single i (1 : ℝ)) = _ at hev
    rw [hswap]
    simpa [add_apply, smul_apply, smul_eq_mul, mul_comm, mul_assoc, add_comm] using hev
  have hacc_k : fderiv ℝ m (t, x) (1, m (t, x)) k =
      fderiv ℝ (fun p : ℝ × V => m p k) (t, x) (1, 0) +
        ∑ i : Fin d, m (t, x) i * fderiv ℝ (fun p : ℝ × V => m p k) (t, x)
          (0, EuclideanSpace.single i (1 : ℝ)) := by
    have hcomp_mk : fderiv ℝ (fun p : ℝ × V => m p k) (t, x) =
        ((EuclideanSpace.proj (𝕜 := ℝ) k : V →L[ℝ] ℝ)).comp (fderiv ℝ m (t, x)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (t, x)
        (hm_cd.differentiable (by simp) (t, x)).hasFDerivAt).fderiv
    have hdec : ((1 : ℝ), m (t, x)) =
        ((1 : ℝ), (0 : V)) + ∑ i : Fin d, m (t, x) i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, euclidean_eq_sum_single]
    have hcomp_ev : fderiv ℝ (fun p : ℝ × V => m p k) (t, x) (1, m (t, x)) =
        fderiv ℝ m (t, x) (1, m (t, x)) k := by
      simpa using congrArg (fun A : (ℝ × V) →L[ℝ] ℝ => A (1, m (t, x))) hcomp_mk
    rw [← hcomp_ev]
    conv_lhs => rw [hdec]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have havg_k : u x * (∫ v : V, W (t, (x, v)) k ∂(stdGaussian V)) =
      tilde_ρ (t, x) * smoothPerturbAvgControl δ f W (t, x) k := by
    simp only [tilde_ρ, smoothPerturbSpatialDensity, smoothPerturbAvgControl, PiLp.smul_apply, smul_eq_mul]
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hW_int
    change ∫ v : V, W (t, (x, v)) k ∂(stdGaussian V) =
      (∫ v : V, W (t, (x, v)) ∂(stdGaussian V)) k at hproj
    rw [← hproj]
    have hq0 : smoothPerturbMarginal δ f t x ≠ 0 := (lt_of_lt_of_le hδ (hq_ge t x)).ne'
    field_simp
    ring
  rw [hprod_t] at hmom_k
  simp_rw [hprod_x, Finset.sum_add_distrib, ← Finset.mul_sum] at hmom_k
  have hcancel : m (t, x) k * fderiv ℝ tilde_ρ (t, x) (1, 0) +
      m (t, x) k * ∑ i : Fin d, fderiv ℝ (fun p : ℝ × V => tilde_ρ p * m p i) (t, x)
        (0, EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [← mul_add, hcont_eq, mul_zero]
  have hacc_rhs : tilde_ρ (t, x) * fderiv ℝ m (t, x) (1, m (t, x)) k =
      tilde_ρ (t, x) * fderiv ℝ (fun p : ℝ × V => m p k) (t, x) (1, 0) +
        ∑ i : Fin d, (tilde_ρ (t, x) * m (t, x) i) * fderiv ℝ (fun p : ℝ × V => m p k) (t, x)
          (0, EuclideanSpace.single i (1 : ℝ)) := by
    rw [hacc_k, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  linarith [hmom_k, hcancel, hacc_rhs, havg_k]

private instance vMeasurableAdd : MeasurableAdd V where
  measurable_const_add _ := (continuous_const.add continuous_id).measurable
  measurable_add_const _ := (continuous_id.add continuous_const).measurable

private instance rvVolume_isAddHaarMeasure : (volume : Measure (ℝ × V)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure V)

/-- Spatial weak continuity equation (`eq:weak-continuity`) for the spatial marginal curve
`μ_spatial` of a smooth compact perturbation solving the weak kinetic continuity equation. -/
theorem smoothPerturb_weakContinuityEquation {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hdiv : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
        let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
        let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
        (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F))))
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_dens : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x)))) :
    HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set V), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT.le μ_spatial) (smoothPerturbVel δ f) := by
  let tilde_ρ : ℝ × V → ℝ := smoothPerturbSpatialDensity U δ f
  let m : ℝ × V → V := smoothPerturbVel δ f
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, _, _⟩ := smoothPerturb_support_and_bounds hT.le hδ hf hf0 hsupp
  have htrho_nn : ∀ p : ℝ × V, 0 ≤ tilde_ρ p := fun p =>
    mul_nonneg (lt_of_lt_of_le hδ (hq_ge p.1 p.2)).le (gibbs_density_pos hZ p.2).le
  have hm_cd : ContDiff ℝ ∞ m := hcd.2.2.1
  have htrho_cd : ContDiff ℝ ∞ tilde_ρ := hcd.2.2.2.1
  refine ⟨(continuous_const.prodMk hm_cd.continuous).locallyIntegrable.locallyIntegrableOn _, fun φ => ?_⟩
  let Ω_x : Opens (ℝ × V) := ⟨Ioo 0 T ×ˢ (univ : Set V), isOpen_Ioo.prod isOpen_univ⟩
  have hrestrict : (occupationMeasure hT.le μ_spatial).restrict (Ω_x : Set (ℝ × V)) =
      occupationMeasure hT.le μ_spatial :=
    occupationMeasure_restrict_time_interval hT.le μ_spatial
  change ∫ p in (Ω_x : Set (ℝ × V)), fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p) ∂(occupationMeasure hT.le μ_spatial) = 0
  rw [hrestrict]
  have hfd_cont : Continuous (fun p : ℝ × V => fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p)) :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const.prodMk hm_cd.continuous))
  have hfd_supp : HasCompactSupport (fun p : ℝ × V => fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p)) := by
    refine (φ.hasCompactSupport.fderiv ℝ).mono ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro hzero
    exact hp (by simp [hzero])
  have hint_occ : Integrable (fun p : ℝ × V => fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p))
      (occupationMeasure hT.le μ_spatial) :=
    hfd_cont.integrable_of_hasCompactSupport hfd_supp
  rw [integral_occupationMeasure hT.le μ_spatial hint_occ]
  have ht_eq : ∀ t : ℝ, t ∈ Ioo 0 T →
      (∫ x : V, fderiv ℝ (φ : ℝ × V → ℝ) (t, x) (1, m (t, x))
        ∂(probabilityCurveKernel hT.le μ_spatial t)) =
        ∫ x : V, tilde_ρ (t, x) * fderiv ℝ (φ : ℝ × V → ℝ) (t, x) (1, m (t, x)) ∂volume := by
    intro t ht
    rw [probabilityCurveKernel_of_mem hT.le μ_spatial (Ioo_subset_Icc_self ht),
      hμ_dens ⟨t, Ioo_subset_Icc_self ht⟩]
    have hqm : Measurable (fun x : V => tilde_ρ (t, x)) :=
      (htrho_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hqm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (htrho_nn (t, x)), smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo ht_eq]
  have hout_t : ∀ t : ℝ, t ∉ Ioo 0 T →
      (∫ x : V, tilde_ρ (t, x) * fderiv ℝ (φ : ℝ × V → ℝ) (t, x) (1, m (t, x)) ∂volume) = 0 := by
    intro t ht
    have hzero : ∀ x : V, tilde_ρ (t, x) * fderiv ℝ (φ : ℝ × V → ℝ) (t, x) (1, m (t, x)) = 0 := by
      intro x
      have hp : (t, x) ∉ (Ω_x : Set (ℝ × V)) := fun h => ht h.1
      have hev : (φ : ℝ × V → ℝ) =ᶠ[𝓝 (t, x)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm => hp (φ.tsupport_subset hm)
      simp [hev.fderiv_eq]
    simp_rw [hzero, integral_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout_t]
  have hprod_int : Integrable (fun p : ℝ × V => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p))
      volume :=
    (htrho_cd.continuous.mul hfd_cont).integrable_of_hasCompactSupport (hfd_supp.mul_left)
  have hprod_int' : Integrable (fun p : ℝ × V => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p))
      ((volume : Measure ℝ).prod (volume : Measure V)) := by
    rwa [← Measure.volume_eq_prod]
  rw [← integral_prod _ hprod_int', ← Measure.volume_eq_prod]
  have hdecomp : (fun p : ℝ × V => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, m p)) =
      fun p => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, 0) +
        ∑ i : Fin d, (tilde_ρ p * m p i) * fderiv ℝ (φ : ℝ × V → ℝ) p (0, EuclideanSpace.single i (1 : ℝ)) := by
    funext p
    have hdec : ((1 : ℝ), m p) = ((1 : ℝ), (0 : V)) +
        ∑ i : Fin d, m p i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, euclidean_eq_sum_single]
    conv_lhs => rw [hdec]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hibp_time : (∫ p : ℝ × V, tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, 0)) =
      - ∫ p : ℝ × V, fderiv ℝ tilde_ρ p (1, 0) * (φ : ℝ × V → ℝ) p := by
    have h1 : Integrable (fun p : ℝ × V => fderiv ℝ tilde_ρ p (1, 0) * (φ : ℝ × V → ℝ) p) volume :=
      (((htrho_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    have h2 : Integrable (fun p : ℝ × V => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, 0)) volume :=
      (htrho_cd.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv_apply ℝ (1, 0)).mul_left)
    have h3 : Integrable (fun p : ℝ × V => tilde_ρ p * (φ : ℝ × V → ℝ) p) volume :=
      (htrho_cd.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun p _ => htrho_cd.differentiable (by simp) p)
      (fun p _ => φ.contDiff.differentiable (by simp) p)
  have hibp_space : ∀ i : Fin d,
      (∫ p : ℝ × V, (tilde_ρ p * m p i) * fderiv ℝ (φ : ℝ × V → ℝ) p (0, EuclideanSpace.single i (1 : ℝ))) =
        - ∫ p : ℝ × V, fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ)) *
          (φ : ℝ × V → ℝ) p := by
    intro i
    let hmi : ContDiff ℝ ∞ (fun q : ℝ × V => tilde_ρ q * m q i) :=
      htrho_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hm_cd)
    have h1 : Integrable (fun p : ℝ × V =>
        fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ)) * (φ : ℝ × V → ℝ) p) volume :=
      (((hmi.continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    have h2 : Integrable (fun p : ℝ × V =>
        (tilde_ρ p * m p i) * fderiv ℝ (φ : ℝ × V → ℝ) p (0, EuclideanSpace.single i (1 : ℝ))) volume :=
      (hmi.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv_apply ℝ (0, EuclideanSpace.single i (1 : ℝ))).mul_left)
    have h3 : Integrable (fun p : ℝ × V => (tilde_ρ p * m p i) * (φ : ℝ × V → ℝ) p) volume :=
      (hmi.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun p _ => hmi.differentiable (by simp) p)
      (fun p _ => φ.contDiff.differentiable (by simp) p)
  have h2_each : ∀ i : Fin d, Integrable (fun p : ℝ × V =>
      (tilde_ρ p * m p i) * fderiv ℝ (φ : ℝ × V → ℝ) p (0, EuclideanSpace.single i (1 : ℝ))) volume := by
    intro i
    let hmi : ContDiff ℝ ∞ (fun q : ℝ × V => tilde_ρ q * m q i) :=
      htrho_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hm_cd)
    exact (hmi.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv_apply ℝ (0, EuclideanSpace.single i (1 : ℝ))).mul_left)
  have h1_time : Integrable (fun p : ℝ × V => tilde_ρ p * fderiv ℝ (φ : ℝ × V → ℝ) p (1, 0)) volume :=
    (htrho_cd.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv_apply ℝ (1, 0)).mul_left)
  rw [hdecomp, integral_add h1_time (integrable_finsetSum Finset.univ fun i _ => h2_each i),
    integral_finsetSum Finset.univ fun i _ => h2_each i, hibp_time]
  simp_rw [hibp_space]
  have h1_rhs : Integrable (fun p : ℝ × V => fderiv ℝ tilde_ρ p (1, 0) * (φ : ℝ × V → ℝ) p) volume :=
    (((htrho_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have h2_rhs : ∀ i : Fin d, Integrable (fun p : ℝ × V =>
      fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ)) * (φ : ℝ × V → ℝ) p) volume := by
    intro i
    let hmi : ContDiff ℝ ∞ (fun q : ℝ × V => tilde_ρ q * m q i) :=
      htrho_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hm_cd)
    exact (((hmi.continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  rw [Finset.sum_neg_distrib, ← neg_add, ← integral_finsetSum Finset.univ fun i _ => h2_rhs i,
    ← integral_add h1_rhs (integrable_finsetSum Finset.univ fun i _ => h2_rhs i)]
  have hzero_ae : (fun p : ℝ × V => fderiv ℝ tilde_ρ p (1, 0) * (φ : ℝ × V → ℝ) p +
      ∑ i : Fin d, fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ)) *
        (φ : ℝ × V → ℝ) p) = 0 := by
    funext p
    by_cases hp : p ∈ (Ω_x : Set (ℝ × V))
    · have hpt := (smoothPerturb_pointwise_continuity_and_momentum hU hZ hδ hf hf0 hW hsupp hdiv p.1 hp.1 p.2).1
      have hfactor : fderiv ℝ tilde_ρ p (1, 0) * (φ : ℝ × V → ℝ) p +
          ∑ i : Fin d, fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ)) *
            (φ : ℝ × V → ℝ) p =
          (fderiv ℝ tilde_ρ p (1, 0) +
            ∑ i : Fin d, fderiv ℝ (fun q => tilde_ρ q * m q i) p (0, EuclideanSpace.single i (1 : ℝ))) *
            (φ : ℝ × V → ℝ) p := by
        rw [add_mul, Finset.sum_mul]
      rw [hfactor]
      dsimp only [tilde_ρ, m]
      rw [hpt, zero_mul]
      rfl
    · have hφ0 : (φ : ℝ × V → ℝ) p = 0 := image_eq_zero_of_notMem_tsupport fun hm => hp (φ.tsupport_subset hm)
      simp [hφ0]
  rw [hzero_ae]
  simp

end SmoothPerturbationMoments

end SpaceTimeHWI.Kinetic

end
