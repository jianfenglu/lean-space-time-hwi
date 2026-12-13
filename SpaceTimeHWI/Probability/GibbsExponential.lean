/-
Exponential cancellation under the literal normalized Gibbs measure.
-/
module

public import SpaceTimeHWI.Probability.Gibbs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exponential moment used for energy integrability

The factor `exp U` cancels the Gibbs weight `exp (-U)` in the actual measure.
Integrability is proved from that cancellation before the integral is
identified. In Euclidean space the remaining weight `exp (-‖x‖²)` is Gaussian
and integrable, including in dimension zero.

These ordinary providers establish the exponential-moment calculation in the
proof of Li--Lu, arXiv:2611.04831v2, Lemma A.6. They do not assert the remaining
curvature, negative-part, or modified-energy integrability arguments.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SpaceTimeHWI.Probability

/-- Integrable Boltzmann weights give an integrable Gibbs exponential moment
and its exact ratio of partition integrals. -/
theorem integrable_exp_sub_and_integral_gibbs
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {U Q : α → ℝ}
    (hU : Integrable (fun x => Real.exp (-U x)) μ)
    (hQ : Integrable (fun x => Real.exp (-Q x)) μ) :
    Integrable (fun x => Real.exp (U x - Q x)) (gibbsMeasure μ U hU) ∧
      (∫ x, Real.exp (U x - Q x) ∂gibbsMeasure μ U hU) =
        (∫ x, Real.exp (-Q x) ∂μ) / (∫ x, Real.exp (-U x) ∂μ) := by
  have htilt : gibbsMeasure μ U hU = μ.tilted (fun x => -U x) := rfl
  have hsum (x : α) : -U x + (U x - Q x) = -Q x := by ring
  have hcancel (x : α) :
      Real.exp (-U x) * Real.exp (U x - Q x) = Real.exp (-Q x) := by
    rw [← Real.exp_add, hsum]
  constructor
  · rw [htilt, integrable_tilted_iff hU]
    refine hQ.congr (Filter.Eventually.of_forall (fun x => ?_))
    change Real.exp (-Q x) = Real.exp (-U x) * Real.exp (U x - Q x)
    exact (hcancel x).symm
  · rw [htilt, integral_exp_tilted]
    simp only [Pi.add_apply, hsum]

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The unnormalized Euclidean Gaussian weight is actually integrable.
There is no positive-dimension restriction. -/
theorem integrable_exp_neg_norm_sq :
    Integrable (fun x : E => Real.exp (-‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (1 : ℂ)) (by norm_num) 0 (0 : E)
  have hc : Integrable (fun x : E => Complex.exp ((-‖x‖ ^ 2 : ℝ) : ℂ)) volume := by
    simpa only [zero_mul, add_zero, neg_one_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg] using h
  have hr : Integrable (fun x : E => (Complex.exp ((-‖x‖ ^ 2 : ℝ) : ℂ)).re) volume := hc.re
  simpa only [Complex.exp_ofReal_re] using hr

/-- The Euclidean Gaussian integral, including its value one in dimension
zero. -/
theorem integral_exp_neg_norm_sq :
    (∫ x : E, Real.exp (-‖x‖ ^ 2)) = Real.pi ^ ((d : ℝ) / 2) := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := E) (b := 1) (by norm_num)

/-- The spatial Gibbs law has the exact exponential moment used in Lemma A.6;
the Gaussian numerator supplies integrability. -/
theorem gibbs_exp_potential_sub_norm_sq (U : E → ℝ)
    (hU : Integrable (fun x => Real.exp (-U x)) volume) :
    Integrable (fun x => Real.exp (U x - ‖x‖ ^ 2)) (gibbsMeasure volume U hU) ∧
      (∫ x, Real.exp (U x - ‖x‖ ^ 2) ∂gibbsMeasure volume U hU) =
        (∫ x : E, Real.exp (-‖x‖ ^ 2)) / (∫ x, Real.exp (-U x)) :=
  integrable_exp_sub_and_integral_gibbs hU integrable_exp_neg_norm_sq

/-- The phase product with any actual velocity probability law has the same
finite exponential moment. In particular this applies to the paper's
standard Gaussian velocity law. -/
theorem gibbs_product_exp_potential_sub_norm_sq
    {β : Type*} [MeasurableSpace β] (U : E → ℝ)
    (hU : Integrable (fun x => Real.exp (-U x)) volume)
    (κ : Measure β) [IsProbabilityMeasure κ] :
    Integrable (fun z : E × β => Real.exp (U z.1 - ‖z.1‖ ^ 2))
      ((gibbsMeasure volume U hU).prod κ) ∧
      (∫ z : E × β, Real.exp (U z.1 - ‖z.1‖ ^ 2)
        ∂(gibbsMeasure volume U hU).prod κ) =
        (∫ x : E, Real.exp (-‖x‖ ^ 2)) / (∫ x, Real.exp (-U x)) := by
  obtain ⟨h_integrable, h_integral⟩ := gibbs_exp_potential_sub_norm_sq U hU
  refine ⟨h_integrable.comp_fst κ, ?_⟩
  rw [integral_fun_fst (fun x : E => Real.exp (U x - ‖x‖ ^ 2)),
    probReal_univ, one_smul]
  exact h_integral

end SpaceTimeHWI.Probability

end
