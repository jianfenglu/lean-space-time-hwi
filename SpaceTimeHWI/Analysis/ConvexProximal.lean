/-
Moreau--Yosida proximal resolvent of a finite-dimensional convex potential.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Moreau--Yosida proximal resolvent of a global convex function

For a finite-dimensional Euclidean space `V = EuclideanSpace ℝ (Fin d)` and a
globally convex function `ψ : V → ℝ` (`ConvexOn ℝ univ ψ`), we construct the
unique proximal minimizer
`prox ψ y = argmin_x (ψ x + (1 / 2) * ‖x - y‖²)`,
characterize it via the subdifferential optimality inequality, prove firm
non-expansiveness (`1`-Lipschitzness and monotonicity), and prove that the
Moreau conjugate `moreauDual ψ` is everywhere differentiable with gradient
`prox ψ`.

This serves as the Rademacher-differentiable resolvent bridge for Alexandrov
second differentiability in Section 4 (`SpaceTimeHWI.Analysis.ConvexAlexandrov`).
-/

public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal

namespace SpaceTimeHWI.Analysis

section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A finite-dimensional convex function on `univ` is continuous everywhere. -/
theorem continuous_of_convexOn_univ {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    Continuous ψ :=
  continuousOn_univ.mp (hψ.continuousOn isOpen_univ)

/-- Every convex function on `V` is differentiable at some point (zero-dimensional
space included). -/
theorem exists_differentiableAt_of_convexOn_univ {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    ∃ x₀ : V, DifferentiableAt ℝ ψ x₀ := by
  obtain ⟨K, t, ht, hLip⟩ := hψ.locallyLipschitzOn isOpen_univ (mem_univ (0 : V))
  rw [nhdsWithin_univ] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  have hAE : ∀ᵐ x ∂(volume : Measure V),
      x ∈ ball 0 r → DifferentiableWithinAt ℝ ψ (ball 0 r) x :=
    (hLip.mono hrt).ae_differentiableWithinAt_of_mem_of_real
  have hne : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  have hpos : (volume : Measure V) (ball (0 : V) r) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨0, hne⟩).ne'
  have hex : ∃ x ∈ ball (0 : V) r, DifferentiableWithinAt ℝ ψ (ball 0 r) x := by
    by_contra hnot
    push Not at hnot
    have hnull : (volume : Measure V) (ball (0 : V) r) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hAE)
      simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨hx, hnot x hx⟩
    exact hpos hnull
  obtain ⟨x₀, hx₀, hd⟩ := hex
  exact ⟨x₀, hd.differentiableAt (isOpen_ball.mem_nhds hx₀)⟩

/-- Supporting affine hyperplane of a convex function at a point of differentiability. -/
theorem affine_le_of_convexOn_of_hasGradientAt {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x v : V} (hx : HasGradientAt ψ v x) (z : V) :
    ψ x + ⟪v, z - x⟫ ≤ ψ z := by
  by_cases hzx : z = x
  · subst hzx
    simp
  have hderiv : HasDerivAt (fun t : ℝ => ψ (x + t • (z - x))) ⟪v, z - x⟫ (0 : ℝ) := by
    have hline : HasDerivAt (fun t : ℝ => x + t • (z - x)) (z - x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
    have hx0 : HasFDerivAt ψ (InnerProductSpace.toDual ℝ V v) (x + (0 : ℝ) • (z - x)) := by
      simpa using hx.hasFDerivAt
    convert hx0.comp_hasDerivAt (0 : ℝ) hline <;> rfl
  have hlim : Tendsto (fun t : ℝ => (ψ (x + t • (z - x)) - ψ x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪v, z - x⟫) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht => ne_of_gt ht)
    refine hslope.congr fun t => ?_
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (ψ (x + t • (z - x)) - ψ x) / t ≤ ψ z - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hmem : (1 - t) + t = 1 := by ring
    have hcomb : (1 - t) • x + t • z = x + t • (z - x) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hconv := hψ.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr ht.2.le) ht.1.le hmem
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hmul : ψ (x + t • (z - x)) - ψ x ≤ t * (ψ z - ψ x) := by linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have hlim_le : ⟪v, z - x⟫ ≤ ψ z - ψ x := le_of_tendsto hlim hle_slope
  linarith

/-- Global affine lower bound for any convex function on `univ`. -/
theorem exists_affine_lower_bound_of_convexOn_univ {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    ∃ a : V, ∃ b : ℝ, ∀ x : V, b + ⟪a, x⟫ ≤ ψ x := by
  obtain ⟨x₀, hx₀⟩ := exists_differentiableAt_of_convexOn_univ hψ
  refine ⟨gradient ψ x₀, ψ x₀ - ⟪gradient ψ x₀, x₀⟫, fun x => ?_⟩
  have h := affine_le_of_convexOn_of_hasGradientAt hψ hx₀.hasGradientAt x
  rw [inner_sub_right] at h
  linarith

private lemma prox_obj_coercive {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y : V) :
    ∀ᶠ x : V in cocompact V, ψ 0 + (1 / 2 : ℝ) * ‖(0 : V) - y‖ ^ 2 ≤
      ψ x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  obtain ⟨a, b, hlb⟩ := exists_affine_lower_bound_of_convexOn_univ hψ
  let C0 : ℝ := ψ 0 + (1 / 2 : ℝ) * ‖(0 : V) - y‖ ^ 2
  let M : ℝ := max (4 * (‖a‖ + ‖y‖ + 1) + 4 * (|b| + |C0| + ‖y‖ ^ 2 + 1)) 1
  have hcomp : IsCompact (closedBall (0 : V) M) := isCompact_closedBall 0 M
  filter_upwards [hcomp.compl_mem_cocompact] with x hx
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_right _ _) hx.le
  have hxM : 4 * (‖a‖ + ‖y‖ + 1) + 4 * (|b| + |C0| + ‖y‖ ^ 2 + 1) ≤ ‖x‖ :=
    le_trans (le_max_left _ _) hx.le
  have hlin : -‖a‖ * ‖x‖ ≤ ⟪a, x⟫ := by
    have := abs_real_inner_le_norm a x
    linarith [(abs_le.mp this).1]
  have h_inv : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have h_sq_lower : ‖x‖ ^ 2 - 2 * ‖y‖ * ‖x‖ ≤ ‖x - y‖ ^ 2 := by
    by_cases hyx : ‖x‖ ≥ ‖y‖
    · have h1 : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - y)]) h_inv
      nlinarith [sq_nonneg ‖y‖]
    · nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg ‖x - y‖]
  have h_psi : b - ‖a‖ * ‖x‖ ≤ ψ x := by linarith [hlb x]
  have h_abs_b : -|b| ≤ b := neg_abs_le b
  have h_abs_C0 : C0 ≤ |C0| := le_abs_self C0
  have h_dom : (‖a‖ + ‖y‖) * ‖x‖ + |b| + |C0| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    have hA : (‖a‖ + ‖y‖ + 1) * ‖x‖ ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      have hpos1 : 0 ≤ |b| + |C0| + ‖y‖ ^ 2 + 1 := by positivity
      have h1 : 4 * (‖a‖ + ‖y‖ + 1) ≤ ‖x‖ := by linarith
      nlinarith [norm_nonneg x]
    have hB : |b| + |C0| + ‖y‖ ^ 2 + 1 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      have hpos2 : 0 ≤ ‖a‖ + ‖y‖ + 1 := by positivity
      have h1 : 4 * (|b| + |C0| + ‖y‖ ^ 2 + 1) ≤ ‖x‖ := by linarith
      have h2 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      linarith
    linarith [norm_nonneg x, sq_nonneg ‖y‖]
  have h_C0_def : C0 = ψ 0 + (1 / 2 : ℝ) * ‖(0 : V) - y‖ ^ 2 := rfl
  linarith [h_psi, h_sq_lower, h_abs_b, h_abs_C0, h_dom, h_C0_def]

/-- Existence and uniqueness of the Moreau--Yosida proximal minimizer. -/
theorem existsUnique_prox {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y : V) :
    ∃! x : V, ∀ z : V,
      ψ x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
  let J : V → ℝ := fun x => ψ x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2
  have hJcont : Continuous J :=
    (continuous_of_convexOn_univ hψ).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨x, hx⟩ := hJcont.exists_forall_le' 0 (prox_obj_coercive hψ y)
  refine ⟨x, hx, fun x' hx' => ?_⟩
  by_contra hne
  let m : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x'
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hψm : ψ m ≤ (1 / 2 : ℝ) * ψ x + (1 / 2 : ℝ) * ψ x' := by
    simpa [m, smul_eq_mul] using hψ.2 (mem_univ x) (mem_univ x') (by norm_num) (by norm_num) hhalf
  have hnorm_id : ‖m - y‖ ^ 2 + (1 / 4 : ℝ) * ‖x - x'‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2 := by
    have h1 : m - y = (1 / 2 : ℝ) • ((x - y) + (x' - y)) := by
      simp only [m]
      module
    have h2 : (x - y) - (x' - y) = x - x' := by module
    have hp := parallelogram_law_with_norm ℝ (x - y) (x' - y)
    rw [h2] at hp
    have hm2 : ‖m - y‖ ^ 2 = (1 / 4 : ℝ) * ‖(x - y) + (x' - y)‖ ^ 2 := by
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    linarith
  have hpos : 0 < ‖x - x'‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hJm : J m < (1 / 2 : ℝ) * J x + (1 / 2 : ℝ) * J x' := by
    dsimp [J]
    linarith
  have hJle : J x ≤ J m := hx m
  have hJeq : J x = J x' := le_antisymm (hx x') (hx' x)
  linarith

/-- The proximal resolvent `prox ψ y := argmin_x (ψ x + (1 / 2) * ‖x - y‖²)`. -/
noncomputable def prox (ψ : V → ℝ) (y : V) : V := by
  classical
  exact if hψ : ConvexOn ℝ univ ψ then (existsUnique_prox hψ y).choose else 0

theorem prox_isMin {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y z : V) :
    ψ (prox ψ y) + (1 / 2 : ℝ) * ‖prox ψ y - y‖ ^ 2 ≤
      ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
  classical
  simpa [prox, hψ] using (existsUnique_prox hψ y).choose_spec.1 z

theorem prox_unique {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) {x y : V}
    (hx : ∀ z : V, ψ x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ ψ z + (1 / 2 : ℝ) * ‖z - y‖ ^ 2) :
    x = prox ψ y := by
  classical
  have h := (existsUnique_prox hψ y).choose_spec.2 x hx
  simpa [prox, hψ] using h

/-- Subdifferential optimality characterization:
`x = prox ψ y ↔ ∀ z, ψ x + ⟪y - x, z - x⟫ ≤ ψ z`. -/
theorem eq_prox_iff_subgrad {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (x y : V) :
    x = prox ψ y ↔ ∀ z : V, ψ x + ⟪y - x, z - x⟫ ≤ ψ z := by
  constructor
  · rintro rfl z
    set x := prox ψ y
    have hmin : ∀ t ∈ Ioo (0 : ℝ) 1,
        ψ x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤
          ψ ((1 - t) • x + t • z) + (1 / 2 : ℝ) * ‖((1 - t) • x + t • z) - y‖ ^ 2 :=
      fun t _ => prox_isMin hψ y ((1 - t) • x + t • z)
    have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
        t * (ψ x + ⟪y - x, z - x⟫ - ψ z) ≤ (1 / 2 : ℝ) * t ^ 2 * ‖z - x‖ ^ 2 := by
      intro t ht
      have hconv := hψ.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      rw [smul_eq_mul, smul_eq_mul] at hconv
      have hquad : ‖((1 - t) • x + t • z) - y‖ ^ 2 =
          ‖x - y‖ ^ 2 + 2 * t * ⟪x - y, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2 := by
        have hdiff : ((1 - t) • x + t • z) - y = (x - y) + t • (z - x) := by module
        rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        ring
      have hm := hmin t ht
      rw [hquad] at hm
      have hinner : t * ⟪y - x, z - x⟫ = -(t * ⟪x - y, z - x⟫) := by
        rw [show y - x = -(x - y) by abel, inner_neg_left]
        ring
      have hsub_lin : t * (ψ x + ⟪y - x, z - x⟫ - ψ z) =
          ψ x - ((1 - t) * ψ x + t * ψ z) + t * ⟪y - x, z - x⟫ := by ring
      linarith
    have hle_lim : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ψ x + ⟪y - x, z - x⟫ - ψ z ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 * t := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
      have hs := hstep t ht
      have h1 : t * (ψ x + ⟪y - x, z - x⟫ - ψ z) ≤ t * ((1 / 2 : ℝ) * ‖z - x‖ ^ 2 * t) := by
        linarith
      exact (mul_le_mul_iff_right₀ ht.1).mp h1
    have hlim0 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * ‖z - x‖ ^ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun t : ℝ => (1 / 2 : ℝ) * ‖z - x‖ ^ 2 * t) :=
        continuous_const.mul continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hnonpos : ψ x + ⟪y - x, z - x⟫ - ψ z ≤ 0 :=
      ge_of_tendsto hlim0 hle_lim
    linarith
  · intro hsub
    apply prox_unique hψ
    intro z
    have hsq : ‖z - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, z - x⟫ + ‖z - x‖ ^ 2 := by
      have hdiff : z - y = (x - y) + (z - x) := by abel
      rw [hdiff, norm_add_sq_real]
    have hsubz := hsub z
    have hneg : ⟪y - x, z - x⟫ = -⟪x - y, z - x⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_left]
    have hznn : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
    linarith

theorem prox_subgrad {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y z : V) :
    ψ (prox ψ y) + ⟪y - prox ψ y, z - prox ψ y⟫ ≤ ψ z :=
  (eq_prox_iff_subgrad hψ (prox ψ y) y).mp rfl z

/-- At any point of differentiability, `prox ψ (x + gradient ψ x) = x`. -/
theorem prox_add_gradient_eq {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : DifferentiableAt ℝ ψ x) :
    prox ψ (x + gradient ψ x) = x := by
  symm
  rw [eq_prox_iff_subgrad hψ x (x + gradient ψ x)]
  intro z
  simpa [add_sub_cancel_left] using
    affine_le_of_convexOn_of_hasGradientAt hψ hx.hasGradientAt z

/-- Firm non-expansiveness of the proximal operator:
`‖prox ψ y₁ - prox ψ y₂‖² ≤ ⟪y₁ - y₂, prox ψ y₁ - prox ψ y₂⟫`. -/
theorem norm_sq_prox_sub_le_inner {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y₁ y₂ : V) :
    ‖prox ψ y₁ - prox ψ y₂‖ ^ 2 ≤ ⟪y₁ - y₂, prox ψ y₁ - prox ψ y₂⟫ := by
  have h1 := prox_subgrad hψ y₁ (prox ψ y₂)
  have h2 := prox_subgrad hψ y₂ (prox ψ y₁)
  have hsub1 : ⟪y₁ - prox ψ y₁, prox ψ y₂ - prox ψ y₁⟫ =
      -⟪y₁ - prox ψ y₁, prox ψ y₁ - prox ψ y₂⟫ := by
    rw [show prox ψ y₂ - prox ψ y₁ = -(prox ψ y₁ - prox ψ y₂) by abel, inner_neg_right]
  have hnorm : ‖prox ψ y₁ - prox ψ y₂‖ ^ 2 =
      ⟪prox ψ y₁ - prox ψ y₂, prox ψ y₁ - prox ψ y₂⟫ := by
    rw [real_inner_self_eq_norm_sq]
  have hadd : ⟪y₁ - y₂, prox ψ y₁ - prox ψ y₂⟫ - ⟪prox ψ y₁ - prox ψ y₂, prox ψ y₁ - prox ψ y₂⟫ =
      ⟪y₁ - prox ψ y₁, prox ψ y₁ - prox ψ y₂⟫ - ⟪y₂ - prox ψ y₂, prox ψ y₁ - prox ψ y₂⟫ := by
    rw [← inner_sub_left, ← inner_sub_left]
    congr 1
    abel
  linarith

/-- Monotonicity of `prox ψ`. -/
theorem inner_prox_sub_nonneg {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y₁ y₂ : V) :
    0 ≤ ⟪y₁ - y₂, prox ψ y₁ - prox ψ y₂⟫ :=
  (sq_nonneg _).trans (norm_sq_prox_sub_le_inner hψ y₁ y₂)

/-- `prox ψ` is `1`-Lipschitz everywhere. -/
theorem lipschitzWith_prox {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    LipschitzWith 1 (prox ψ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hfirm := norm_sq_prox_sub_le_inner hψ y₁ y₂
  have hcs : ⟪y₁ - y₂, prox ψ y₁ - prox ψ y₂⟫ ≤ ‖y₁ - y₂‖ * ‖prox ψ y₁ - prox ψ y₂‖ :=
    real_inner_le_norm _ _
  have hsq : ‖prox ψ y₁ - prox ψ y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖prox ψ y₁ - prox ψ y₂‖ :=
    hfirm.trans hcs
  by_cases h0 : ‖prox ψ y₁ - prox ψ y₂‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · have hpos : 0 < ‖prox ψ y₁ - prox ψ y₂‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The Moreau dual conjugate `moreauDual ψ y := ⟪y, prox ψ y⟫ - ψ (prox ψ y) - ½ ‖prox ψ y‖²`,
whose gradient everywhere is `prox ψ y`. -/
noncomputable def moreauDual (ψ : V → ℝ) (y : V) : ℝ :=
  ⟪y, prox ψ y⟫ - ψ (prox ψ y) - (1 / 2 : ℝ) * ‖prox ψ y‖ ^ 2

theorem moreauDual_sub_ge {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y y' : V) :
    ⟪prox ψ y, y' - y⟫ ≤ moreauDual ψ y' - moreauDual ψ y := by
  have hmin : ψ (prox ψ y') + (1 / 2 : ℝ) * ‖prox ψ y' - y'‖ ^ 2 ≤
      ψ (prox ψ y) + (1 / 2 : ℝ) * ‖prox ψ y - y'‖ ^ 2 :=
    prox_isMin hψ y' (prox ψ y)
  have hsq1 : ‖prox ψ y' - y'‖ ^ 2 = ‖prox ψ y'‖ ^ 2 - 2 * ⟪y', prox ψ y'⟫ + ‖y'‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsq2 : ‖prox ψ y - y'‖ ^ 2 = ‖prox ψ y‖ ^ 2 - 2 * ⟪y', prox ψ y⟫ + ‖y'‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hsq1, hsq2] at hmin
  dsimp [moreauDual]
  rw [inner_sub_right]
  have hc1 : ⟪prox ψ y, y'⟫ = ⟪y', prox ψ y⟫ := real_inner_comm _ _
  have hc2 : ⟪prox ψ y, y⟫ = ⟪y, prox ψ y⟫ := real_inner_comm _ _
  linarith

/-- `moreauDual ψ` is everywhere differentiable with gradient `prox ψ y`. -/
theorem hasGradientAt_moreauDual {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (y : V) :
    HasGradientAt (moreauDual ψ) (prox ψ y) y := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds y hε] with y' hy'
  have hlo : ⟪prox ψ y, y' - y⟫ ≤ moreauDual ψ y' - moreauDual ψ y :=
    moreauDual_sub_ge hψ y y'
  have hhi_neg : ⟪prox ψ y', y - y'⟫ ≤ moreauDual ψ y - moreauDual ψ y' :=
    moreauDual_sub_ge hψ y' y
  have hhi : moreauDual ψ y' - moreauDual ψ y - ⟪prox ψ y, y' - y⟫ ≤
      ⟪prox ψ y' - prox ψ y, y' - y⟫ := by
    have h1 : ⟪prox ψ y', y - y'⟫ = -⟪prox ψ y', y' - y⟫ := by
      rw [show y - y' = -(y' - y) by abel, inner_neg_right]
    rw [inner_sub_left]
    linarith
  have hdiff_nn : 0 ≤ moreauDual ψ y' - moreauDual ψ y - ⟪prox ψ y, y' - y⟫ := by linarith
  have hnorm_diff : ⟪prox ψ y' - prox ψ y, y' - y⟫ ≤ ‖prox ψ y' - prox ψ y‖ * ‖y' - y‖ :=
    real_inner_le_norm _ _
  have hLip : ‖prox ψ y' - prox ψ y‖ ≤ ‖y' - y‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_prox hψ).dist_le_mul y' y
  have hball : ‖y' - y‖ ≤ ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    exact hy'.le
  rw [Real.norm_of_nonneg hdiff_nn]
  have hbound : ‖prox ψ y' - prox ψ y‖ * ‖y' - y‖ ≤ ε * ‖y' - y‖ := by
    have : ‖prox ψ y' - prox ψ y‖ ≤ ε := hLip.trans hball
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  exact hhi.trans (hnorm_diff.trans hbound)

end

end SpaceTimeHWI.Analysis

end
