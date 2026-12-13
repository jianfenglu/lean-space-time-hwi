/-
Compact-local force estimates for the actual Galilean smoothing kernel.
-/
module

public import SpaceTimeHWI.Analysis.ForceCommutator
public import SpaceTimeHWI.Analysis.GalileanApproximation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local force commutators for Galilean smoothing

The force is controlled on a finite closed ball containing the spatial
projection of the chosen compact set and every kernel displacement. Smoothness
of the potential supplies the local derivative bound. No upper Hessian bound
on the whole space or global bound on the force is assumed.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution Pointwise ContDiff

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- The source's scaled, sheared kernel is continuous in phase space. -/
theorem continuous_scaled_galilean_kernel {θ : P → ℝ} (hθ : Continuous θ) (ε t : ℝ) :
    Continuous (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) := by
  have hs : Continuous (fun y : P => (y.1 - t • y.2, y.2)) :=
    (continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd
  exact continuous_const.mul (hθ.comp (hs.const_smul ε⁻¹))

/-- The source's positive-scale Galilean kernel is compactly supported. -/
theorem hasCompactSupport_scaled_galilean_kernel {θ : P → ℝ} (hc : HasCompactSupport θ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasCompactSupport (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) := by
  have hscale : HasCompactSupport (scaledPhaseKernel θ ε) :=
    (hc.comp_smul (inv_ne_zero hε.ne')).mul_left
  exact hscale.comp_homeomorph (galileanShear t).symm

/-- A bounded original support gives the exact `epsilon (1+T) R` bound on
the spatial coordinate of each sheared support point. -/
theorem norm_fst_le_of_mem_scaled_galilean_support
    {θ : P → ℝ} {R T ε t : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (ht : |t| ≤ T) (hθ : ∀ y ∈ Function.support θ, ‖y‖ ≤ R)
    {y : P} (hy : y ∈ Function.support
      (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))) :
    ‖y.1‖ ≤ ((1 + T) * R) * ε := by
  obtain ⟨w, hw, heq⟩ := support_scaledPhaseKernel_subset hε.ne' hy
  have hx : ε • w.1 = y.1 - t • y.2 := congrArg Prod.fst heq
  have hv : ε • w.2 = y.2 := congrArg Prod.snd heq
  have hpos : y.1 = ε • (w.1 + t • w.2) := by
    calc
      y.1 = (y.1 - t • y.2) + t • y.2 := (sub_add_cancel _ _).symm
      _ = ε • w.1 + t • (ε • w.2) := by rw [← hx, ← hv]
      _ = ε • (w.1 + t • w.2) := by simp only [smul_add, smul_smul, mul_comm]
  have hwx : ‖w.1‖ ≤ R := (norm_fst_le w).trans (hθ w hw)
  have hwv : ‖w.2‖ ≤ R := (norm_snd_le w).trans (hθ w hw)
  rw [hpos, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  calc
    ε * ‖w.1 + t • w.2‖ ≤ ε * (‖w.1‖ + ‖t • w.2‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hε.le
    _ = ε * (‖w.1‖ + |t| * ‖w.2‖) := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ε * (R + T * R) := mul_le_mul_of_nonneg_left
      (add_le_add hwx (mul_le_mul ht hwv (norm_nonneg _) hT)) hε.le
    _ = ((1 + T) * R) * ε := by ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuously differentiable force has uniformly `O(epsilon)`
increments on each compact observation set for bounded times. The
Lipschitz constant is obtained only on a finite closed ball. -/
theorem exists_uniform_galilean_force_increment_bound
    {G : V → F} (hG : ContDiff ℝ 1 G) {θ : P → ℝ} (hc : HasCompactSupport θ)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ z ∈ Q, ∀ y ∈ Function.support
        (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)),
        ‖G z.1 - G (z.1 - y.1)‖ ≤ C * ε := by
  obtain ⟨R, hR, hθbound⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨S, _, hQbound⟩ := (hQ.image continuous_fst).isBounded.exists_pos_norm_le
  let D : ℝ := (1 + T) * R
  have hD : 0 ≤ D := mul_nonneg (by positivity) hR.le
  obtain ⟨L, hL⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : V) (S + D)) (isCompact_closedBall (0 : V) (S + D))
  refine ⟨(L : ℝ) * D, mul_nonneg L.coe_nonneg hD, ?_⟩
  intro ε hε hεone t ht z hz y hy
  have hybound : ‖y.1‖ ≤ D * ε :=
    norm_fst_le_of_mem_scaled_galilean_support hT hε
      (by simpa only [abs_of_nonneg ht.1] using ht.2)
      (fun w hw => hθbound w (subset_tsupport θ hw)) hy
  have hybound' : ‖y.1‖ ≤ D :=
    hybound.trans ((mul_le_mul_of_nonneg_left hεone hD).trans_eq (mul_one D))
  have hzbound : ‖z.1‖ ≤ S := hQbound z.1 (Set.mem_image_of_mem Prod.fst hz)
  have hzball : z.1 ∈ Metric.closedBall (0 : V) (S + D) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hzbound.trans (le_add_of_nonneg_right hD)
  have hzsubball : z.1 - y.1 ∈ Metric.closedBall (0 : V) (S + D) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_sub_le z.1 y.1).trans (add_le_add hzbound hybound')
  have hinc : ‖G z.1 - G (z.1 - y.1)‖ ≤ (L : ℝ) * ‖y.1‖ := by
    simpa only [dist_eq_norm, sub_sub_cancel] using hL.dist_le_mul z.1 hzball
      (z.1 - y.1) hzsubball
  exact hinc.trans ((mul_le_mul_of_nonneg_left hybound L.coe_nonneg).trans_eq
    (mul_assoc (L : ℝ) D ε).symm)

/-- The actual compact-local Galilean force commutator is `O(epsilon)`
times the actual smoothed density, uniformly for times in `[0,T]`. -/
theorem exists_uniform_galilean_force_commutator_bound [CompleteSpace F]
    {G : V → F} (hG : ContDiff ℝ 1 G) {θ : P → ℝ}
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (hθn : ∀ y, 0 ≤ θ y)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ r : P → ℝ,
      Integrable r volume → (∀ᵐ w ∂volume, 0 ≤ r w) → ∀ z ∈ Q,
      ‖((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z • G z.1 -
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w : P => r w • G w.1)) z‖ ≤
        (C * ε) * ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z := by
  obtain ⟨C, hC, hinc⟩ := exists_uniform_galilean_force_increment_bound hG hc hQ hT
  refine ⟨C, hC, ?_⟩
  intro ε hε hεone t ht r hr hrn z hz
  exact norm_force_commutator_le (continuous_scaled_galilean_kernel hθ ε t)
    (hasCompactSupport_scaled_galilean_kernel hc hε t)
    (fun y => scaledPhaseKernel_nonneg hθn hε _) hr hrn hG.continuous z
    (hinc ε hε hεone t ht z hz)

/-- Smoothness of the source potential gives smoothness of the literal
gradient through the Riesz isometry and the actual Fréchet derivative. -/
theorem contDiff_gradient_of_smooth {U : V → ℝ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (gradient U) := by
  exact (InnerProductSpace.toDual ℝ V).symm.contDiff.comp
    (contDiff_infty_iff_fderiv.mp hU).2

/-- The local force commutator bound for the source's literal `gradient U`.
Only smoothness of `U` is needed; no global upper Hessian bound is assumed. -/
theorem exists_uniform_galilean_gradient_commutator_bound
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {θ : P → ℝ}
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (hθn : ∀ y, 0 ≤ θ y)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ r : P → ℝ,
      Integrable r volume → (∀ᵐ w ∂volume, 0 ≤ r w) → ∀ z ∈ Q,
      ‖((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z • gradient U z.1 -
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w : P => r w • gradient U w.1)) z‖ ≤
        (C * ε) * ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) z :=
  exists_uniform_galilean_force_commutator_bound
    ((contDiff_gradient_of_smooth hU).of_le (by simp)) hθ hc hθn hQ hT

end SpaceTimeHWI.Analysis

end
