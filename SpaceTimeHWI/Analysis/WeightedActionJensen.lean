/-
The extended weighted quadratic action decreases under integration.
-/
module

public import SpaceTimeHWI.Analysis.WeightedAction
public import SpaceTimeHWI.Analysis.SquareRoot

/-!
# Jensen inequality for the weighted quadratic action

The integral inequality proved here is the analytic input for the convolution
upper bound in Lemma A.3 of Li--Lu, arXiv:2611.04831v2. No probability
normalization is required. The density is a nonnegative integrable real
function and the vector field is a.e. strongly measurable. Finite action
proves integrability of the field; infinite action is retained in the bound.

This file proves the integration inequality, not the construction or
convergence of the paper's Galilean smoothing.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SpaceTimeHWI.Analysis

section IntegralBound

variable {α F : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure α} {f : α → ℝ} {g : α → F}

/-- Integral Cauchy--Schwarz for a scalar L2 function times a vector L2
function, with the actual second-moment integrals in the bound. -/
theorem norm_integral_smul_sq_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x • g x ∂μ‖ ^ 2 ≤
      (∫ x, (f x) ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let u : Lp ℝ 2 μ := hf.norm.toLp (fun x => ‖f x‖)
  let v : Lp ℝ 2 μ := hg.norm.toLp (fun x => ‖g x‖)
  have huv : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ⟪u, v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    change ‖f x‖ * ‖g x‖ = inner ℝ
      (hf.norm.toLp (fun y => ‖f y‖) x) (hg.norm.toLp (fun y => ‖g y‖) x)
    rw [hx, hy]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have huu : ‖u‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    simpa only [u, Real.norm_eq_abs, abs_abs, sq_abs] using
      norm_toLp_sq_eq_integral_norm_sq hf.norm
  have hvv : ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    simpa only [v, Real.norm_eq_abs, abs_norm] using
      norm_toLp_sq_eq_integral_norm_sq hg.norm
  have hcs := real_inner_mul_inner_self_le u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, huu, hvv,
    ← huv, ← pow_two] at hcs
  have hnorm : ‖∫ x, f x • g x ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    simpa only [norm_smul] using norm_integral_le_integral_norm (fun x => f x • g x)
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm).trans hcs

end IntegralBound

section Jensen

variable {α F : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {μ : Measure α} {r : α → ℝ} {B : α → F}

/-- Finite weighted action both proves integrability of the field and bounds
its integral by the density mass times that action. -/
theorem integrable_and_norm_integral_sq_le_mass_mul_action
    (hr : Integrable r μ) (hrn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ) ≠ ⊤) :
    Integrable B μ ∧ ‖∫ x, B x ∂μ‖ ^ 2 ≤
      (∫ x, r x ∂μ) * (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ).toReal := by
  refine ⟨integrable_field_of_real_action hr hrn hB hfinite, ?_⟩
  let q : α → F := fun x => (Real.sqrt (r x))⁻¹ • B x
  have hq : MemLp q 2 μ :=
    memLp_inv_sqrt_smul_of_real_action hr.aestronglyMeasurable.aemeasurable hrn hB hfinite
  have hprod : ∀ᵐ x ∂μ, Real.sqrt (r x) • q x = B x :=
    ae_sqrt_smul_inv_sqrt_smul_of_real_action
      hr.aestronglyMeasurable.aemeasurable hrn hB hfinite
  have hrint : (∫ x, (Real.sqrt (r x)) ^ 2 ∂μ) = ∫ x, r x ∂μ :=
    integral_congr_ae (hrn.mono fun _ hx => Real.sq_sqrt hx)
  have hqint : (∫ x, ‖q x‖ ^ 2 ∂μ) =
      (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ).toReal := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hq]
    exact norm_toLp_inv_sqrt_smul_sq_eq_real_action
      hr.aestronglyMeasurable.aemeasurable hrn hB hfinite
  calc
    ‖∫ x, B x ∂μ‖ ^ 2 = ‖∫ x, Real.sqrt (r x) • q x ∂μ‖ ^ 2 := by
      rw [integral_congr_ae hprod]
    _ ≤ (∫ x, (Real.sqrt (r x)) ^ 2 ∂μ) * (∫ x, ‖q x‖ ^ 2 ∂μ) :=
      norm_integral_smul_sq_le (memLp_sqrt_of_integrable hr hrn) hq
    _ = (∫ x, r x ∂μ) *
        (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ).toReal := by rw [hrint, hqint]

/-- The extended quadratic action of the integrals does not exceed the
integrated action. There is no normalization, strict-positivity, field
integrability, or finite-action premise. -/
theorem quadraticAction_integral_le_lintegral
    (hr : Integrable r μ) (hrn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : AEStronglyMeasurable B μ) :
    quadraticAction (∫ x, r x ∂μ).toNNReal (∫ x, B x ∂μ) ≤
      ∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ := by
  by_cases hfinite : (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ) = ⊤
  · rw [hfinite]
    exact le_top
  · have hmass : 0 ≤ ∫ x, r x ∂μ := integral_nonneg_of_ae hrn
    obtain ⟨-, hbound⟩ :=
      integrable_and_norm_integral_sq_le_mass_mul_action hr hrn hB hfinite
    by_cases hz : (∫ x, r x ∂μ) = 0
    · have hBzero : (∫ x, B x ∂μ) = 0 := by
        apply norm_eq_zero.mp
        rw [hz, zero_mul] at hbound
        nlinarith [norm_nonneg (∫ x, B x ∂μ)]
      rw [hBzero, quadraticAction_zero]
      exact bot_le
    · have hpos : 0 < ∫ x, r x ∂μ := lt_of_le_of_ne hmass (Ne.symm hz)
      have hzero : (∫ x, r x ∂μ).toNNReal = 0 → (∫ x, B x ∂μ) = 0 := by
        intro h
        exact ((not_le.mpr hpos) (Real.toNNReal_eq_zero.mp h)).elim
      rw [← ofReal_norm_sq_inv_sqrt_smul_eq hzero, norm_sq_inv_sqrt_smul,
        Real.coe_toNNReal _ hmass]
      calc
        ENNReal.ofReal (‖∫ x, B x ∂μ‖ ^ 2 / ∫ x, r x ∂μ) ≤
            ENNReal.ofReal (∫⁻ x, quadraticAction (r x).toNNReal (B x) ∂μ).toReal := by
          apply ENNReal.ofReal_le_ofReal
          exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hbound)
        _ = _ := ENNReal.ofReal_toReal hfinite

end Jensen

end SpaceTimeHWI.Analysis

end
