/-
Alexandrov second differentiability of finite-dimensional convex functions via the Moreau resolvent.
-/
module

public import SpaceTimeHWI.Analysis.ConvexProximal
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alexandrov second differentiability for convex functions

For a globally convex potential `ψ : V → ℝ` (`ConvexOn ℝ univ ψ`) on
`V = EuclideanSpace ℝ (Fin d)`:

1. `schwarz_symmetry_of_hasGradientAt`: if `F` has gradient `g` everywhere and `g` is
   Fréchet differentiable at `y₀` with derivative `L`, then `L` is self-adjoint.
2. `ae_differentiableAt_of_convexOn_univ`: `ψ` is differentiable almost everywhere.
3. `alexandrovSet ψ`: the full-measure set of points `x` where `ψ` is differentiable,
   `prox ψ` is differentiable at `x + gradient ψ x`, and `det (D (prox ψ) (x + gradient ψ x)) ≠ 0`.
4. `alexandrovHessian ψ x` and `alexandrovMatrix ψ x`: `L⁻¹ - id`, proved symmetric positive
   semidefinite and equal to the derivative of `gradient ψ` within `{z | DifferentiableAt ℝ ψ z}`.
5. `injOn_gradient_of_det_pos`: `gradient ψ` is injective on
   `{x ∈ alexandrovSet ψ | 0 < (alexandrovMatrix ψ x).det}`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal Matrix

namespace SpaceTimeHWI.Analysis

section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma schwarz_square_bound {F : V → ℝ} {g : V → V}
    (hF : ∀ y : V, HasGradientAt F (g y) y) {y₀ : V} {L : V →L[ℝ] V}
    (hg : HasFDerivAt g L y₀) (u v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h * (‖u‖ + ‖v‖) ≤ δ →
      |F (y₀ + h • u + h • v) - F (y₀ + h • u) - F (y₀ + h • v) + F y₀ -
          h ^ 2 * ⟪L v, u⟫| ≤ 2 * ε * (‖u‖ + ‖v‖) * ‖u‖ * h ^ 2 := by
  have hg_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hg) hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hg_o
  refine ⟨δ / 2, by positivity, fun h hh hbound => ?_⟩
  let φ : ℝ → ℝ := fun t =>
    F (y₀ + t • u + h • v) - F (y₀ + t • u) - t * (h * ⟪L v, u⟫)
  let φ' : ℝ → ℝ := fun t =>
    ⟪g (y₀ + t • u + h • v) - g (y₀ + t • u) - L (h • v), u⟫
  have hderiv : ∀ t ∈ Icc (0 : ℝ) h, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) h) t := by
    intro t _
    have hl1 : HasDerivAt (fun s : ℝ => y₀ + s • u + h • v) u t := by
      simpa using (((hasDerivAt_id t).smul_const u).const_add y₀).add_const (h • v)
    have hl2 : HasDerivAt (fun s : ℝ => y₀ + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y₀
    have hd1 : HasDerivAt (fun s : ℝ => F (y₀ + s • u + h • v))
        ⟪g (y₀ + t • u + h • v), u⟫ t := by
      convert (hF (y₀ + t • u + h • v)).hasFDerivAt.comp_hasDerivAt t hl1 <;>
        simp [Function.comp, real_inner_comm]
    have hd2 : HasDerivAt (fun s : ℝ => F (y₀ + s • u)) ⟪g (y₀ + t • u), u⟫ t := by
      convert (hF (y₀ + t • u)).hasFDerivAt.comp_hasDerivAt t hl2 <;>
        simp [Function.comp, real_inner_comm]
    have hd3 : HasDerivAt (fun s : ℝ => s * (h * ⟪L v, u⟫)) (h * ⟪L v, u⟫) t := by
      simpa using (hasDerivAt_id t).mul_const (h * ⟪L v, u⟫)
    have hsub := ((hd1.sub hd2).sub hd3).hasDerivWithinAt (s := Icc (0 : ℝ) h)
    convert hsub using 1
    simp only [φ', ContinuousLinearMap.map_smul, inner_sub_left, inner_smul_left, conj_trivial]
  have hbound_φ' : ∀ t ∈ Ico (0 : ℝ) h,
      ‖φ' t‖ ≤ 2 * ε * (‖u‖ + ‖v‖) * ‖u‖ * h := by
    intro t ht
    have htabs : |t| ≤ h := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.le
    have hw1_norm : ‖t • u + h • v‖ ≤ h * (‖u‖ + ‖v‖) := by
      calc
        ‖t • u + h • v‖ ≤ ‖t • u‖ + ‖h • v‖ := norm_add_le _ _
        _ = |t| * ‖u‖ + h * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hh.le]
        _ ≤ h * ‖u‖ + h * ‖v‖ := by gcongr
        _ = h * (‖u‖ + ‖v‖) := by ring
    have hw2_norm : ‖t • u‖ ≤ h * (‖u‖ + ‖v‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hw1_mem : y₀ + t • u + h • v ∈ ball y₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, show y₀ + t • u + h • v - y₀ = t • u + h • v by abel]
      exact lt_of_le_of_lt hw1_norm (lt_of_le_of_lt hbound (half_lt_self hδ))
    have hw2_mem : y₀ + t • u ∈ ball y₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt hw2_norm (lt_of_le_of_lt hbound (half_lt_self hδ))
    have h1 := hball hw1_mem
    have h2 := hball hw2_mem
    simp only [mem_ofPred_eq, show y₀ + t • u + h • v - y₀ = t • u + h • v by abel,
      show y₀ + t • u - y₀ = t • u by abel] at h1 h2
    have hid : g (y₀ + t • u + h • v) - g (y₀ + t • u) - L (h • v) =
        (g (y₀ + t • u + h • v) - g y₀ - L (t • u + h • v)) -
          (g (y₀ + t • u) - g y₀ - L (t • u)) := by
      rw [ContinuousLinearMap.map_add]
      abel
    have hdiff_norm : ‖g (y₀ + t • u + h • v) - g (y₀ + t • u) - L (h • v)‖ ≤
        2 * ε * (‖u‖ + ‖v‖) * h := by
      rw [hid]
      calc
        ‖(g (y₀ + t • u + h • v) - g y₀ - L (t • u + h • v)) -
            (g (y₀ + t • u) - g y₀ - L (t • u))‖
            ≤ ‖g (y₀ + t • u + h • v) - g y₀ - L (t • u + h • v)‖ +
                ‖g (y₀ + t • u) - g y₀ - L (t • u)‖ := norm_sub_le _ _
        _ ≤ ε * ‖t • u + h • v‖ + ε * ‖t • u‖ := add_le_add h1 h2
        _ ≤ ε * (h * (‖u‖ + ‖v‖)) + ε * (h * (‖u‖ + ‖v‖)) := by gcongr
        _ = 2 * ε * (‖u‖ + ‖v‖) * h := by ring
    calc
      ‖φ' t‖ ≤ ‖g (y₀ + t • u + h • v) - g (y₀ + t • u) - L (h • v)‖ * ‖u‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (2 * ε * (‖u‖ + ‖v‖) * h) * ‖u‖ := mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _)
      _ = 2 * ε * (‖u‖ + ‖v‖) * ‖u‖ * h := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound_φ' h ⟨hh.le, le_rfl⟩
  have hφ_diff : φ h - φ 0 =
      F (y₀ + h • u + h • v) - F (y₀ + h • u) - F (y₀ + h • v) + F y₀ - h ^ 2 * ⟪L v, u⟫ := by
    simp only [φ, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  rw [hφ_diff, Real.norm_eq_abs, sub_zero] at hmvt
  linarith

/-- Pointwise Schwarz symmetry: if `F : V → ℝ` has gradient `g` everywhere on `V`,
and `g` has Fréchet derivative `L` at `y₀`, then `L` is self-adjoint: `⟪L u, v⟫ = ⟪u, L v⟫`. -/
theorem schwarz_symmetry_of_hasGradientAt {F : V → ℝ} {g : V → V}
    (hF : ∀ y : V, HasGradientAt F (g y) y) {y₀ : V} {L : V →L[ℝ] V}
    (hg : HasFDerivAt g L y₀) (u v : V) :
    ⟪L u, v⟫ = ⟪u, L v⟫ := by
  suffices h : |⟪L u, v⟫ - ⟪L v, u⟫| = 0 by
    have h0 := abs_eq_zero.mp h
    have hcomm : ⟪L v, u⟫ = ⟪u, L v⟫ := real_inner_comm _ _
    linarith
  apply le_antisymm _ (abs_nonneg _)
  by_contra hlt
  push Not at hlt
  let C : ℝ := 2 * (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖) + 1
  have hC : 0 < C := by positivity
  let ε : ℝ := |⟪L u, v⟫ - ⟪L v, u⟫| / (4 * C)
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hb1⟩ := schwarz_square_bound hF hg u v hε
  obtain ⟨δ₂, hδ₂, hb2⟩ := schwarz_square_bound hF hg v u hε
  let M : ℝ := ‖u‖ + ‖v‖ + 1
  have hM : 0 < M := by positivity
  let h : ℝ := min (min δ₁ δ₂ / (2 * M)) 1
  have hh : 0 < h := by positivity
  have hh1 : h * (‖u‖ + ‖v‖) ≤ δ₁ := by
    have hle1 : h ≤ δ₁ / (2 * M) := by
      have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right this (by positivity))
    calc
      h * (‖u‖ + ‖v‖) ≤ (δ₁ / (2 * M)) * M := by
        gcongr; linarith [norm_nonneg u, norm_nonneg v]
      _ = δ₁ / 2 := by field_simp
      _ ≤ δ₁ := half_le_self hδ₁.le
  have hh2 : h * (‖v‖ + ‖u‖) ≤ δ₂ := by
    have hle2 : h ≤ δ₂ / (2 * M) := by
      have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right this (by positivity))
    calc
      h * (‖v‖ + ‖u‖) ≤ (δ₂ / (2 * M)) * M := by
        gcongr; linarith [norm_nonneg u, norm_nonneg v]
      _ = δ₂ / 2 := by field_simp
      _ ≤ δ₂ := half_le_self hδ₂.le
  have b1 := hb1 h hh hh1
  have b2 := hb2 h hh hh2
  have hsymm : F (y₀ + h • u + h • v) - F (y₀ + h • u) - F (y₀ + h • v) + F y₀ =
      F (y₀ + h • v + h • u) - F (y₀ + h • v) - F (y₀ + h • u) + F y₀ := by
    rw [show y₀ + h • u + h • v = y₀ + h • v + h • u by abel]
    ring
  rw [hsymm] at b1
  have htri : h ^ 2 * |⟪L u, v⟫ - ⟪L v, u⟫| ≤
      2 * ε * (‖u‖ + ‖v‖) * ‖u‖ * h ^ 2 + 2 * ε * (‖v‖ + ‖u‖) * ‖v‖ * h ^ 2 := by
    have h_abs_eq : h ^ 2 * |⟪L u, v⟫ - ⟪L v, u⟫| =
        |(F (y₀ + h • v + h • u) - F (y₀ + h • v) - F (y₀ + h • u) + F y₀ - h ^ 2 * ⟪L v, u⟫) -
          (F (y₀ + h • v + h • u) - F (y₀ + h • v) - F (y₀ + h • u) + F y₀ - h ^ 2 * ⟪L u, v⟫)| := by
      rw [show (F (y₀ + h • v + h • u) - F (y₀ + h • v) - F (y₀ + h • u) + F y₀ - h ^ 2 * ⟪L v, u⟫) -
            (F (y₀ + h • v + h • u) - F (y₀ + h • v) - F (y₀ + h • u) + F y₀ - h ^ 2 * ⟪L u, v⟫) =
            h ^ 2 * (⟪L u, v⟫ - ⟪L v, u⟫) by ring, abs_mul, abs_of_nonneg (sq_nonneg h)]
    rw [h_abs_eq]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hdiv : |⟪L u, v⟫ - ⟪L v, u⟫| ≤ 2 * ε * (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖) := by
    have : h ^ 2 * |⟪L u, v⟫ - ⟪L v, u⟫| ≤ h ^ 2 * (2 * ε * (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖)) := by
      linarith
    exact (mul_le_mul_iff_right₀ hsq).mp this
  have hC_lt : 2 * ε * (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖) < |⟪L u, v⟫ - ⟪L v, u⟫| := by
    have : 2 * ε * (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖) ≤ (2 * C) * ε := by
      nlinarith [sq_nonneg (‖u‖ + ‖v‖)]
    have hhalf : (2 * C) * ε = |⟪L u, v⟫ - ⟪L v, u⟫| / 2 := by
      calc
        (2 * C) * ε = (2 * C) * (|⟪L u, v⟫ - ⟪L v, u⟫| / (4 * C)) := rfl
        _ = |⟪L u, v⟫ - ⟪L v, u⟫| / 2 := by
          field_simp
          ring
    linarith
  linarith

/-- A globally convex function on `V` is differentiable almost everywhere. -/
theorem ae_differentiableAt_of_convexOn_univ {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    ∀ᵐ x ∂(volume : Measure V), DifferentiableAt ℝ ψ x := by
  let bad : Set V := {x | ¬DifferentiableAt ℝ ψ x}
  suffices h : (volume : Measure V) bad = 0 from
    ae_iff.mpr (by simpa [bad] using h)
  apply measure_null_of_locally_null
  intro x _
  obtain ⟨K, t, ht, hLip⟩ := hψ.locallyLipschitzOn isOpen_univ (mem_univ x)
  rw [nhdsWithin_univ] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  have hR : ∀ᵐ y ∂(volume : Measure V), y ∈ ball x r → DifferentiableWithinAt ℝ ψ (ball x r) y :=
    (hLip.mono hrt).ae_differentiableWithinAt_of_mem_of_real
  refine ⟨ball x r ∩ bad, inter_comm bad (ball x r) ▸ inter_mem_nhdsWithin bad (Metric.ball_mem_nhds x hr), ?_⟩
  apply measure_mono_null _ (ae_iff.mp hR)
  intro y hy h
  exact hy.2 ((h hy.1).differentiableAt (isOpen_ball.mem_nhds hy.1))

/-- A globally Lipschitz map sends Lebesgue null sets to Lebesgue null sets. -/
theorem addHaar_image_eq_zero_of_lipschitzWith {K : ℝ≥0} {f : V → V}
    (hf : LipschitzWith K f) {s : Set V} (hs : (volume : Measure V) s = 0) :
    (volume : Measure V) (f '' s) = 0 := by
  let μH : Measure V := Measure.hausdorffMeasure (Module.finrank ℝ V)
  have hc1 : μH = Measure.addHaarScalarFactor μH (volume : Measure V) • (volume : Measure V) :=
    Measure.isAddLeftInvariant_eq_smul μH volume
  have hc2 : (volume : Measure V) = Measure.addHaarScalarFactor (volume : Measure V) μH • μH :=
    Measure.isAddLeftInvariant_eq_smul volume μH
  have hsH : μH s = 0 := by
    rw [hc1]
    change (μH.addHaarScalarFactor volume) • volume s = 0
    rw [hs, smul_zero]
  have himgH : μH (f '' s) = 0 := by
    have hle := hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ V : ℝ)) (by simp) s
    rw [hsH, mul_zero] at hle
    exact le_antisymm hle (by positivity)
  rw [hc2]
  change (volume.addHaarScalarFactor μH) • μH (f '' s) = 0
  rw [himgH, smul_zero]

/-- Full-measure set of Alexandrov points where `ψ` is differentiable, `prox ψ` is
differentiable at `x + gradient ψ x`, and `D (prox ψ) (x + gradient ψ x)` has nonzero determinant. -/
@[expose] def alexandrovSet (ψ : V → ℝ) : Set V :=
  {x : V | DifferentiableAt ℝ ψ x ∧
    DifferentiableAt ℝ (prox ψ) (x + gradient ψ x) ∧
    (fderiv ℝ (prox ψ) (x + gradient ψ x)).toLinearMap.det ≠ 0}

theorem volume_alexandrovSet_compl_eq_zero {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    (volume : Measure V) (alexandrovSet ψ)ᶜ = 0 := by
  let N₁ : Set V := {x | ¬DifferentiableAt ℝ ψ x}
  let N₂ : Set V := {y | ¬DifferentiableAt ℝ (prox ψ) y}
  let g : V → V := fun x => x + gradient ψ x
  let D : Set V := {x | DifferentiableAt ℝ ψ x}
  let S₀ : Set V :=
    {y | DifferentiableAt ℝ (prox ψ) y ∧ (fderiv ℝ (prox ψ) y).toLinearMap.det = 0}
  have hN₁ : (volume : Measure V) N₁ = 0 := ae_iff.mp (ae_differentiableAt_of_convexOn_univ hψ)
  have hN₂ : (volume : Measure V) N₂ = 0 :=
    ae_iff.mp (lipschitzWith_prox hψ).ae_differentiableAt
  have hprox_N₂ : (volume : Measure V) (prox ψ '' N₂) = 0 :=
    addHaar_image_eq_zero_of_lipschitzWith (lipschitzWith_prox hψ) hN₂
  have hS₀ : (volume : Measure V) (prox ψ '' S₀) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (f := prox ψ)
      (f' := fun y => fderiv ℝ (prox ψ) y) (s := S₀) ?_ ?_
    · exact fun y hy => hy.1.hasFDerivAt.hasFDerivWithinAt
    · intro y hy
      change (fderiv ℝ (prox ψ) y).toLinearMap.det = 0
      exact hy.2
  have hsub : (alexandrovSet ψ)ᶜ ⊆ N₁ ∪ (prox ψ '' N₂) ∪ (prox ψ '' S₀) := by
    intro x hx
    simp only [alexandrovSet, mem_compl_iff, mem_ofPred_eq, not_and] at hx
    by_cases hdψ : DifferentiableAt ℝ ψ x
    · have hpx : prox ψ (g x) = x := prox_add_gradient_eq hψ hdψ
      by_cases hdprox : DifferentiableAt ℝ (prox ψ) (g x)
      · right
        refine ⟨g x, ⟨hdprox, ?_⟩, hpx⟩
        by_contra hdet
        exact (hx hdψ hdprox) hdet
      · left; right
        exact ⟨g x, hdprox, hpx⟩
    · left; left
      exact hdψ
  exact measure_mono_null hsub
    (measure_union_null (measure_union_null hN₁ hprox_N₂) hS₀)

/-- Along the differentiability set `D`, `gradient ψ` is continuous at every point of `D`. -/
theorem tendsto_gradient_within_differentiable {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : DifferentiableAt ℝ ψ x) :
    Tendsto (gradient ψ) (𝓝[{z | DifferentiableAt ℝ ψ z}] x) (𝓝 (gradient ψ x)) := by
  let D : Set V := {z | DifferentiableAt ℝ ψ z}
  obtain ⟨K, t, ht, hLip⟩ := hψ.locallyLipschitzOn isOpen_univ (mem_univ x)
  rw [nhdsWithin_univ] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  have hLipB : LipschitzOnWith K ψ (ball x r) := hLip.mono hrt
  have hbound : ∀ z ∈ ball x r ∩ D, gradient ψ z ∈ closedBall (0 : V) K := by
    intro z ⟨hzb, _⟩
    have hL : ‖fderiv ℝ ψ z‖ ≤ K := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hzb) hLipB
    rw [mem_closedBall_zero_iff]
    simpa [gradient, LinearIsometryEquiv.norm_map] using hL
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  choose z hzD hzdist hzgrad using fun n : ℕ =>
    hstep (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))
  have hz_mem : ∀ n : ℕ, gradient ψ (z n) ∈ closedBall (0 : V) K := fun n =>
    hbound (z n) ⟨(hzdist n).trans_le (min_le_left _ _), hzD n⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : V) K).tendsto_subseq hz_mem
  have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (z (φ n)) x < 1 / ((φ n : ℝ) + 1) :=
      (hzdist (φ n)).trans_le (min_le_right _ _)
    have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
      exact_mod_cast hn.trans (hφ_mono.id_le n)
    exact h1.trans_le (h2.trans hN.le)
  have hsubgrad : ∀ w : V, ψ x + ⟪g, w - x⟫ ≤ ψ w := by
    intro w
    have hle_n : ∀ n : ℕ, ψ (z (φ n)) + ⟪gradient ψ (z (φ n)), w - z (φ n)⟫ ≤ ψ w := fun n =>
      affine_le_of_convexOn_of_hasGradientAt hψ (hzD (φ n)).hasGradientAt w
    have hlim_lhs : Tendsto (fun n => ψ (z (φ n)) + ⟪gradient ψ (z (φ n)), w - z (φ n)⟫)
        atTop (𝓝 (ψ x + ⟪g, w - x⟫)) := by
      have hψc := (continuous_of_convexOn_univ hψ).continuousAt.tendsto.comp hz_lim
      have hwlim : Tendsto (fun n => w - z (φ n)) atTop (𝓝 (w - x)) :=
        tendsto_const_nhds.sub hz_lim
      exact hψc.add (hφ_lim.inner hwlim)
    exact le_of_tendsto hlim_lhs (Eventually.of_forall hle_n)
  have hg_eq : g = gradient ψ x := by
    apply ext_inner_right ℝ
    intro v
    have hle : ∀ u : V, ⟪g, u⟫ ≤ ⟪gradient ψ x, u⟫ := by
      intro u
      have hdir : HasDerivAt (fun t : ℝ => ψ (x + t • u)) ⟪gradient ψ x, u⟫ 0 := by
        have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
        have hg0 : HasFDerivAt ψ ((InnerProductSpace.toDual ℝ V) (gradient ψ x)) (x + (0 : ℝ) • u) := by
          simpa using hx.hasGradientAt.hasFDerivAt
        exact hg0.comp_hasDerivAt 0 hl
      have hslope : Tendsto (fun t : ℝ => t⁻¹ * (ψ (x + t • u) - ψ x))
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient ψ x, u⟫) := by
        have hslope0 := hdir.tendsto_slope_zero_right
        have heq : (fun t : ℝ => t⁻¹ • (ψ (x + (0 + t) • u) - ψ (x + (0 : ℝ) • u))) =
            fun t : ℝ => t⁻¹ * (ψ (x + t • u) - ψ x) := by
          ext t
          rw [zero_add, zero_smul, add_zero, smul_eq_mul]
        exact heq ▸ hslope0
      have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪g, u⟫ ≤ t⁻¹ * (ψ (x + t • u) - ψ x) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0 < t := ht
        have hst := hsubgrad (x + t • u)
        rw [add_sub_cancel_left, inner_smul_right] at hst
        have hmul : t * ⟪g, u⟫ ≤ ψ (x + t • u) - ψ x := by linarith
        calc
          ⟪g, u⟫ = t⁻¹ * (t * ⟪g, u⟫) := by field_simp
          _ ≤ t⁻¹ * (ψ (x + t • u) - ψ x) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr htpos.le)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hle_slope
    have hge : ⟪gradient ψ x, v⟫ ≤ ⟪g, v⟫ := by
      have hneg := hle (-v)
      rw [inner_neg_right, inner_neg_right] at hneg
      linarith
    exact le_antisymm (hle v) hge
  have hdist_lim : Tendsto (fun n => dist (gradient ψ (z (φ n))) (gradient ψ x))
      atTop (𝓝 (dist g (gradient ψ x))) :=
    hφ_lim.dist tendsto_const_nhds
  have hdist_ge : ε ≤ dist g (gradient ψ x) :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun n => hzgrad (φ n))
  rw [hg_eq, dist_self] at hdist_ge
  linarith

/-- Matrix representation of `L : V →L[ℝ] V` in the canonical orthonormal basis `EuclideanSpace.basisFun`. -/
@[expose] noncomputable def toMatrixEuclidean (L : V →L[ℝ] V) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap

theorem det_toMatrixEuclidean (L : V →L[ℝ] V) :
    (toMatrixEuclidean L).det = L.toLinearMap.det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap

theorem toMatrixEuclidean_apply (L : V →L[ℝ] V) (i j : Fin d) :
    toMatrixEuclidean L i j = ⟪EuclideanSpace.basisFun (Fin d) ℝ i, L (EuclideanSpace.basisFun (Fin d) ℝ j)⟫ := by
  simp only [toMatrixEuclidean, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

theorem dotProduct_mulVec_toMatrixEuclidean (L : V →L[ℝ] V) (v : V) :
    (v : Fin d → ℝ) ⬝ᵥ ((toMatrixEuclidean L) *ᵥ (v : Fin d → ℝ)) = ⟪v, L v⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : v = ∑ j : Fin d, v j • b j := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hmul : ∀ i : Fin d, ((toMatrixEuclidean L) *ᵥ (v : Fin d → ℝ)) i = L v i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, toMatrixEuclidean_apply]
    calc
      ∑ j : Fin d, ⟪b i, L (b j)⟫ * v j = ∑ j : Fin d, ⟪b i, v j • L (b j)⟫ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, mul_comm]
      _ = ⟪b i, ∑ j : Fin d, v j • L (b j)⟫ := (inner_sum _ _ _).symm
      _ = ⟪b i, L (∑ j : Fin d, v j • b j)⟫ := by
        simp [map_sum]
      _ = ⟪b i, L v⟫ := by rw [← hv]
      _ = L v i := (b.repr_apply_apply (L v) i).symm
  simp_rw [dotProduct, hmul]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Algebraic inverse of `L : V →L[ℝ] V`, exact whenever `L.toLinearMap.det ≠ 0`. -/
noncomputable def continuousLinearMapInv (L : V →L[ℝ] V) : V →L[ℝ] V :=
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  (Matrix.toLin b b (toMatrixEuclidean L)⁻¹).toContinuousLinearMap

/-- Alexandrov Hessian `∇² ψ(x) = (D(prox ψ)(x + ∇ψ(x)))⁻¹ - I` on `alexandrovSet ψ`, and `0` outside. -/
noncomputable def alexandrovHessian (ψ : V → ℝ) (x : V) : V →L[ℝ] V :=
  by
    classical
    exact if x ∈ alexandrovSet ψ then
      continuousLinearMapInv (fderiv ℝ (prox ψ) (x + gradient ψ x)) - ContinuousLinearMap.id ℝ V
    else 0

/-- Matrix representation of `alexandrovHessian ψ x` in the canonical orthonormal basis. -/
@[expose] noncomputable def alexandrovMatrix (ψ : V → ℝ) (x : V) : Matrix (Fin d) (Fin d) ℝ :=
  toMatrixEuclidean (alexandrovHessian ψ x)

theorem norm_sq_fderiv_prox_le_inner {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {y : V} (hy : DifferentiableAt ℝ (prox ψ) y) (u : V) :
    ‖fderiv ℝ (prox ψ) y u‖ ^ 2 ≤ ⟪u, fderiv ℝ (prox ψ) y u⟫ := by
  let L := fderiv ℝ (prox ψ) y
  have hl : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have hdir : HasDerivAt (fun t : ℝ => prox ψ (y + t • u)) (L u) 0 := by
    have hf : HasFDerivAt (prox ψ) L (y + (0 : ℝ) • u) := by
      simpa [L] using hy.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hl
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (prox ψ (y + t • u) - prox ψ y))
      (𝓝[>] (0 : ℝ)) (𝓝 (L u)) := by
    convert hdir.tendsto_slope_zero_right using 1
    ext t
    simp [zero_smul, add_zero]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • (prox ψ (y + t • u) - prox ψ y)‖ ^ 2 ≤
        ⟪u, t⁻¹ • (prox ψ (y + t • u) - prox ψ y)⟫ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hfirm := norm_sq_prox_sub_le_inner hψ (y + t • u) y
    rw [add_sub_cancel_left] at hfirm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), mul_pow,
      inner_smul_right]
    calc
      (t⁻¹) ^ 2 * ‖prox ψ (y + t • u) - prox ψ y‖ ^ 2
        ≤ (t⁻¹) ^ 2 * ⟪t • u, prox ψ (y + t • u) - prox ψ y⟫ := by gcongr
      _ = (t⁻¹) ^ 2 * (t * ⟪u, prox ψ (y + t • u) - prox ψ y⟫) := by
          rw [inner_smul_left]
          rfl
      _ = t⁻¹ * ⟪u, prox ψ (y + t • u) - prox ψ y⟫ := by field_simp
  have hlim_lhs : Tendsto (fun t : ℝ => ‖t⁻¹ • (prox ψ (y + t • u) - prox ψ y)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖L u‖ ^ 2)) :=
    (hslope.norm.pow 2)
  have hlim_rhs : Tendsto (fun t : ℝ => ⟪u, t⁻¹ • (prox ψ (y + t • u) - prox ψ y)⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪u, L u⟫) :=
    tendsto_const_nhds.inner hslope
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle

private lemma selfAdjoint_fderiv_prox {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {y : V} (hy : DifferentiableAt ℝ (prox ψ) y) (u v : V) :
    ⟪fderiv ℝ (prox ψ) y u, v⟫ = ⟪u, fderiv ℝ (prox ψ) y v⟫ :=
  schwarz_symmetry_of_hasGradientAt (hasGradientAt_moreauDual hψ) hy.hasFDerivAt u v

private lemma continuousLinearMapInv_comp' {L : V →L[ℝ] V} (hdet : L.toLinearMap.det ≠ 0) :
    (continuousLinearMapInv L).comp L = ContinuousLinearMap.id ℝ V ∧
      L.comp (continuousLinearMapInv L) = ContinuousLinearMap.id ℝ V := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hunit : IsUnit (toMatrixEuclidean L).det := by
    rw [det_toMatrixEuclidean]
    exact Ne.isUnit hdet
  have hL : L.toLinearMap = Matrix.toLin b b (toMatrixEuclidean L) :=
    (Matrix.toLin_toMatrix b b L.toLinearMap).symm
  constructor
  · ext v i
    have hcomp : (Matrix.toLin b b (toMatrixEuclidean L)⁻¹).comp L.toLinearMap = LinearMap.id := by
      rw [hL, ← Matrix.toLin_mul b b b, Matrix.nonsing_inv_mul _ hunit, Matrix.toLin_one]
    have hv := DFunLike.congr_fun hcomp v
    simpa [continuousLinearMapInv, b] using congr_arg (fun z : V => z i) hv
  · ext v i
    have hcomp : L.toLinearMap.comp (Matrix.toLin b b (toMatrixEuclidean L)⁻¹) = LinearMap.id := by
      rw [hL, ← Matrix.toLin_mul b b b, Matrix.mul_nonsing_inv _ hunit, Matrix.toLin_one]
    have hv := DFunLike.congr_fun hcomp v
    simpa [continuousLinearMapInv, b] using congr_arg (fun z : V => z i) hv

theorem alexandrovHessian_selfAdjoint {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : x ∈ alexandrovSet ψ) (u v : V) :
    ⟪alexandrovHessian ψ x u, v⟫ = ⟪u, alexandrovHessian ψ x v⟫ := by
  classical
  simp only [alexandrovHessian, hx, ↓reduceIte, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right]
  have ⟨_, hprox, hdet⟩ := hx
  obtain ⟨hl, hr⟩ := continuousLinearMapInv_comp' hdet
  let L := fderiv ℝ (prox ψ) (x + gradient ψ x)
  let I := continuousLinearMapInv L
  have hI_symm : ⟪I u, v⟫ = ⟪u, I v⟫ := by
    have hv : L (I v) = v := DFunLike.congr_fun hr v
    have hu : L (I u) = u := DFunLike.congr_fun hr u
    calc
      ⟪I u, v⟫ = ⟪I u, L (I v)⟫ := by rw [hv]
      _ = ⟪L (I u), I v⟫ := (selfAdjoint_fderiv_prox hψ hprox (I u) (I v)).symm
      _ = ⟪u, I v⟫ := by rw [hu]
  rw [hI_symm, real_inner_comm v u]

theorem alexandrovHessian_inner_nonneg {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : x ∈ alexandrovSet ψ) (v : V) :
    0 ≤ ⟪alexandrovHessian ψ x v, v⟫ := by
  classical
  simp only [alexandrovHessian, hx, ↓reduceIte, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_left]
  have ⟨_, hprox, hdet⟩ := hx
  obtain ⟨_, hr⟩ := continuousLinearMapInv_comp' hdet
  let L := fderiv ℝ (prox ψ) (x + gradient ψ x)
  let u := continuousLinearMapInv L v
  have hLu : L u = v := DFunLike.congr_fun hr v
  have hfirm := norm_sq_fderiv_prox_le_inner hψ hprox u
  rw [hLu, ← real_inner_self_eq_norm_sq] at hfirm
  linarith

theorem alexandrovMatrix_posSemidef {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (x : V) : (alexandrovMatrix ψ x).PosSemidef := by
  by_cases hx : x ∈ alexandrovSet ψ
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian]
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, alexandrovMatrix,
        toMatrixEuclidean_apply]
      rw [real_inner_comm]
      exact alexandrovHessian_selfAdjoint hψ hx _ _
    · intro c
      let v : V := (WithLp.equiv 2 (Fin d → ℝ)).symm c
      have hvc : (v : Fin d → ℝ) = c := rfl
      have hnn : 0 ≤ ⟪v, alexandrovHessian ψ x v⟫ := by
        rw [real_inner_comm]
        exact alexandrovHessian_inner_nonneg hψ hx v
      rw [star_trivial, ← hvc, alexandrovMatrix, dotProduct_mulVec_toMatrixEuclidean]
      exact hnn
  · have hzero : alexandrovMatrix ψ x = 0 := by
      ext i j
      simp [alexandrovMatrix, alexandrovHessian, hx, toMatrixEuclidean]
    rw [hzero]
    exact Matrix.PosSemidef.zero

theorem hasFDerivWithinAt_gradient_alexandrov {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {x : V} (hx : x ∈ alexandrovSet ψ) :
    HasFDerivWithinAt (gradient ψ) (alexandrovHessian ψ x) {z | DifferentiableAt ℝ ψ z} x := by
  classical
  have ⟨hdψ, hdprox, hdet⟩ := hx
  obtain ⟨hl, _⟩ := continuousLinearMapInv_comp' hdet
  let L := fderiv ℝ (prox ψ) (x + gradient ψ x)
  let I := continuousLinearMapInv L
  let H := I - ContinuousLinearMap.id ℝ V
  have hH : alexandrovHessian ψ x = H := by
    simp [alexandrovHessian, hx, L, I, H]
  rw [hH, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let y := x + gradient ψ x
  let C : ℝ := ‖I‖ + 1
  have hC : 0 < C := by positivity
  let ε₁ : ℝ := min (1 / (2 * C)) (c / (2 * C * C))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hP_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hdprox.hasFDerivAt) hε₁
  have hw_tend : Tendsto (fun z => z + gradient ψ z) (𝓝[{z | DifferentiableAt ℝ ψ z}] x) (𝓝 y) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.tendsto) |>.add
      (tendsto_gradient_within_differentiable hψ hdψ)
  have hP_ev : ∀ᶠ z in 𝓝[{z | DifferentiableAt ℝ ψ z}] x,
      ‖prox ψ (z + gradient ψ z) - prox ψ y - L ((z + gradient ψ z) - y)‖ ≤
        ε₁ * ‖(z + gradient ψ z) - y‖ :=
    hw_tend.eventually hP_o
  filter_upwards [self_mem_nhdsWithin, hP_ev] with z hzD hPz
  change DifferentiableAt ℝ ψ z at hzD
  have hPzw : prox ψ (z + gradient ψ z) = z := prox_add_gradient_eq hψ hzD
  have hPyw : prox ψ y = x := prox_add_gradient_eq hψ hdψ
  let w := z + gradient ψ z
  have hLw : ‖w - y‖ ≤ ‖I‖ * ‖L (w - y)‖ := by
    have hIw : I (L (w - y)) = w - y := DFunLike.congr_fun hl (w - y)
    calc
      ‖w - y‖ = ‖I (L (w - y))‖ := by rw [hIw]
      _ ≤ ‖I‖ * ‖L (w - y)‖ := I.le_opNorm _
  have hL_tri : ‖L (w - y)‖ ≤ ‖z - x‖ + ε₁ * ‖w - y‖ := by
    have h1 : ‖L (w - y)‖ - ‖z - x‖ ≤ ‖(z - x) - L (w - y)‖ := by
      calc
        ‖L (w - y)‖ - ‖z - x‖ ≤ ‖L (w - y) - (z - x)‖ := norm_sub_norm_le _ _
        _ = ‖(z - x) - L (w - y)‖ := norm_sub_rev _ _
    rw [hPzw, hPyw] at hPz
    linarith
  have hw_bound : ‖w - y‖ ≤ 2 * C * ‖z - x‖ := by
    have hI_le : ‖I‖ ≤ C := by dsimp [C]; linarith
    have hε₁_le : ε₁ ≤ 1 / (2 * C) := min_le_left _ _
    have hprod : ‖I‖ * ε₁ ≤ 1 / 2 := by
      calc
        ‖I‖ * ε₁ ≤ C * (1 / (2 * C)) := mul_le_mul hI_le hε₁_le hε₁.le hC.le
        _ = 1 / 2 := by field_simp
    have h1 : ‖w - y‖ ≤ ‖I‖ * ‖z - x‖ + (‖I‖ * ε₁) * ‖w - y‖ := by
      calc
        ‖w - y‖ ≤ ‖I‖ * ‖L (w - y)‖ := hLw
        _ ≤ ‖I‖ * (‖z - x‖ + ε₁ * ‖w - y‖) := by gcongr
        _ = ‖I‖ * ‖z - x‖ + (‖I‖ * ε₁) * ‖w - y‖ := by ring
    have h2 : (1 / 2 : ℝ) * ‖w - y‖ ≤ ‖I‖ * ‖z - x‖ := by
      nlinarith [norm_nonneg (w - y)]
    have h3 : ‖w - y‖ ≤ 2 * ‖I‖ * ‖z - x‖ := by linarith
    have h4 : 2 * ‖I‖ * ‖z - x‖ ≤ 2 * C * ‖z - x‖ := by gcongr
    exact h3.trans h4
  have hdiff_id : gradient ψ z - gradient ψ x - H (z - x) =
      I (L (w - y) - (prox ψ w - prox ψ y)) := by
    have hIw : I (L (w - y)) = w - y := DFunLike.congr_fun hl (w - y)
    calc
      gradient ψ z - gradient ψ x - H (z - x)
        = gradient ψ z - gradient ψ x - (I (z - x) - (z - x)) := rfl
      _ = (w - y) - I (prox ψ w - prox ψ y) := by
          rw [hPzw, hPyw]
          simp only [w, y]
          abel
      _ = I (L (w - y)) - I (prox ψ w - prox ψ y) := by rw [hIw]
      _ = I (L (w - y) - (prox ψ w - prox ψ y)) := (map_sub I _ _).symm
  rw [hdiff_id]
  have hrev : ‖L (w - y) - (prox ψ w - prox ψ y)‖ = ‖prox ψ w - prox ψ y - L (w - y)‖ :=
    norm_sub_rev _ _
  have hI_le : ‖I‖ ≤ C := by dsimp [C]; linarith
  calc
    ‖I (L (w - y) - (prox ψ w - prox ψ y))‖
      ≤ ‖I‖ * ‖L (w - y) - (prox ψ w - prox ψ y)‖ := I.le_opNorm _
    _ = ‖I‖ * ‖prox ψ w - prox ψ y - L (w - y)‖ := by rw [hrev]
    _ ≤ ‖I‖ * (ε₁ * ‖w - y‖) := by gcongr
    _ ≤ C * (ε₁ * (2 * C * ‖z - x‖)) := by gcongr
    _ = (2 * C * C) * ε₁ * ‖z - x‖ := by ring
    _ ≤ (2 * C * C) * (c / (2 * C * C)) * ‖z - x‖ := by
      gcongr
      exact min_le_right _ _
    _ = c * ‖z - x‖ := by field_simp

/-- `gradient ψ` is injective on the set of Alexandrov points with strictly positive Hessian determinant. -/
theorem injOn_gradient_of_det_pos {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) :
    InjOn (gradient ψ) {x ∈ alexandrovSet ψ | 0 < (alexandrovMatrix ψ x).det} := by
  classical
  intro x₁ hx₁ x₂ hx₂ hgrad
  have ⟨hx₁_A, hdet₁⟩ := hx₁
  have ⟨hx₁_d, hx₁_p, hx₁_det⟩ := hx₁_A
  have ⟨⟨hx₂_d, _, _⟩, _⟩ := hx₂
  let g := gradient ψ x₁
  have hg₂ : gradient ψ x₂ = g := hgrad.symm
  let v := x₂ - x₁
  have h12 : ψ x₁ + ⟪g, v⟫ ≤ ψ x₂ :=
    affine_le_of_convexOn_of_hasGradientAt hψ hx₁_d.hasGradientAt x₂
  have h21 : ψ x₂ + ⟪g, x₁ - x₂⟫ ≤ ψ x₁ := by
    rw [← hg₂]
    exact affine_le_of_convexOn_of_hasGradientAt hψ hx₂_d.hasGradientAt x₁
  have hneg : ⟪g, x₁ - x₂⟫ = -⟪g, v⟫ := by
    rw [show x₁ - x₂ = -v by simp [v], inner_neg_right]
  have hψ_diff : ψ x₂ = ψ x₁ + ⟪g, v⟫ := by linarith
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, prox ψ ((x₁ + g) + t • v) = x₁ + t • v := by
    intro t ht
    let xₜ := x₁ + t • v
    have hxₜ_eq : (1 - t) • x₁ + t • x₂ = xₜ := by
      simp only [xₜ, v]
      module
    have hconv_le : ψ xₜ ≤ ψ x₁ + t * ⟪g, v⟫ := by
      have hconv := hψ.2 (mem_univ x₁) (mem_univ x₂) (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [smul_eq_mul, smul_eq_mul, hxₜ_eq, hψ_diff] at hconv
      linarith
    have haff_ge : ψ x₁ + t * ⟪g, v⟫ ≤ ψ xₜ := by
      have ha := affine_le_of_convexOn_of_hasGradientAt hψ hx₁_d.hasGradientAt xₜ
      rw [show xₜ - x₁ = t • v by simp [xₜ], inner_smul_right] at ha
      exact ha
    have hψ_xₜ : ψ xₜ = ψ x₁ + t * ⟪g, v⟫ := le_antisymm hconv_le haff_ge
    symm
    rw [eq_prox_iff_subgrad hψ xₜ ((x₁ + g) + t • v)]
    intro z
    have hstep1 : ψ xₜ + ⟪(x₁ + g) + t • v - xₜ, z - xₜ⟫ = ψ x₁ + ⟪g, z - x₁⟫ := by
      have hvec : (x₁ + g) + t • v - xₜ = g := by
        simp only [xₜ]
        abel
      have hdiffz : z - xₜ = (z - x₁) - t • v := by
        simp only [xₜ]
        abel
      have hinner : ⟪g, (z - x₁) - t • v⟫ = ⟪g, z - x₁⟫ - t * ⟪g, v⟫ := by
        rw [inner_sub_right, inner_smul_right]
      rw [hvec, hψ_xₜ, hdiffz, hinner]
      ring
    rw [hstep1]
    exact affine_le_of_convexOn_of_hasGradientAt hψ hx₁_d.hasGradientAt z
  let L := fderiv ℝ (prox ψ) (x₁ + g)
  have hL_deriv : HasDerivWithinAt (fun t : ℝ => prox ψ ((x₁ + g) + t • v)) (L v) (Icc 0 1) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (x₁ + g) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x₁ + g)
    have hpf : HasFDerivAt (prox ψ) L ((x₁ + g) + (0 : ℝ) • v) := by
      simpa [L, g] using hx₁_p.hasFDerivAt
    exact (hpf.comp_hasDerivAt 0 hl).hasDerivWithinAt
  have hR_deriv : HasDerivWithinAt (fun t : ℝ => x₁ + t • v) v (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁).hasDerivWithinAt
  have hL_deriv' : HasDerivWithinAt (fun t : ℝ => x₁ + t • v) (L v) (Icc 0 1) 0 :=
    hL_deriv.congr (fun t ht => (hline t ht).symm) (by simpa using (hline 0 ⟨le_rfl, zero_le_one⟩).symm)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
  have hLv : L v = v :=
    (hL_deriv'.derivWithin hu).symm.trans (hR_deriv.derivWithin hu)
  have hHv : alexandrovHessian ψ x₁ v = 0 := by
    obtain ⟨hl, _⟩ := continuousLinearMapInv_comp' hx₁_det
    have hIv : continuousLinearMapInv L v = v := by
      calc
        continuousLinearMapInv L v = continuousLinearMapInv L (L v) := by rw [hLv]
        _ = v := DFunLike.congr_fun hl v
    simp only [alexandrovHessian, hx₁_A, ↓reduceIte, sub_apply, ContinuousLinearMap.id_apply]
    simpa [L, g] using sub_eq_zero.mpr hIv
  have hposdef : (alexandrovMatrix ψ x₁).PosDef :=
    (alexandrovMatrix_posSemidef hψ x₁).posDef_iff_det_ne_zero.mpr hdet₁.ne'
  by_contra hne
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hc_ne : (v : Fin d → ℝ) ≠ 0 := by
    intro hzero
    apply hv_ne
    ext i
    exact congr_fun hzero i
  have hpos : 0 < (v : Fin d → ℝ) ⬝ᵥ ((alexandrovMatrix ψ x₁) *ᵥ (v : Fin d → ℝ)) := by
    simpa [star_trivial] using hposdef.dotProduct_mulVec_pos hc_ne
  rw [alexandrovMatrix, dotProduct_mulVec_toMatrixEuclidean, hHv, inner_zero_right] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

theorem det_alexandrovMatrix (ψ : V → ℝ) (x : V) :
    (alexandrovMatrix ψ x).det = (alexandrovHessian ψ x).toLinearMap.det :=
  det_toMatrixEuclidean (alexandrovHessian ψ x)

theorem det_alexandrovMatrix_nonneg {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ) (x : V) :
    0 ≤ (alexandrovMatrix ψ x).det :=
  (alexandrovMatrix_posSemidef hψ x).det_nonneg

end

end SpaceTimeHWI.Analysis

end
