/-
Uniform cutoff estimates on positive time intervals.
-/
module

public import SpaceTimeHWI.Analysis.TimeRescale
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform time cutoff bounds

This file supplies all three estimates in (5.9) of arXiv:2611.04831v2,
with one positive constant independent of the interval length. All functions
and their squared derivatives are proved integrable, and the set integrals
are genuine integrals over the open time interval.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

/-- A continuous compactly supported real function has integrable square. -/
theorem integrable_sq_of_continuous_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (fun t => (f t) ^ 2) := by
  have hm : Integrable (f * f) :=
    (hf.mul hf).integrable_of_hasCompactSupport (hc.mul_right (f' := f))
  apply hm.congr
  exact Filter.Eventually.of_forall (fun t => (pow_two (f t)).symm)

/-- The squared derivative of a smooth compactly supported function is integrable. -/
theorem integrable_sq_deriv_of_smooth_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun t => (deriv f t) ^ 2) :=
  integrable_sq_of_continuous_of_hasCompactSupport
    (hf.continuous_deriv (by simp)) hc.deriv

/-- The normalized cutoff integral can be restricted to its time interval. -/
theorem setIntegral_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : tsupport χ ⊆ Set.Ioo 0 1) :
    (∫ t in Set.Ioo 0 L, timeRescale L χ t) = ∫ t, χ t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_timeRescale χ hL
  · intro t ht
    exact image_eq_zero_of_notMem_tsupport
      (fun hm => ht (tsupport_timeRescale_subset hL hs hm))

/-- The squared-cutoff integral on the interval has exact inverse-length scaling. -/
theorem setIntegral_sq_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : tsupport χ ⊆ Set.Ioo 0 1) :
    (∫ t in Set.Ioo 0 L, (timeRescale L χ t) ^ 2) = L⁻¹ * ∫ t, (χ t) ^ 2 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_sq_timeRescale χ hL
  · intro t ht
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm => ht (tsupport_timeRescale_subset hL hs hm)), zero_pow (by decide)]

/-- The squared-derivative integral on the interval has exact inverse-cubic scaling. -/
theorem setIntegral_sq_deriv_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : tsupport χ ⊆ Set.Ioo 0 1) (hχ : Differentiable ℝ χ) :
    (∫ t in Set.Ioo 0 L, (deriv (timeRescale L χ) t) ^ 2) =
      (L⁻¹) ^ 3 * ∫ t, (deriv χ t) ^ 2 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_sq_deriv_timeRescale hL hχ
  · intro t ht
    rw [deriv_of_notMem_tsupport
      (fun hm => ht (tsupport_timeRescale_subset hL hs hm)), zero_pow (by decide)]

/-- One fixed normalized smooth cutoff and one positive constant give the
pointwise and square-integral bounds for every positive interval length.
-/
theorem exists_uniform_time_cutoff :
    ∃ (χ : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Set.Ioo 0 1 ∧ (∀ t, 0 ≤ χ t) ∧ (∫ t, χ t) = 1 ∧
      ∀ L : ℝ, 0 < L →
        ContDiff ℝ ∞ (timeRescale L χ) ∧ HasCompactSupport (timeRescale L χ) ∧
        tsupport (timeRescale L χ) ⊆ Set.Ioo 0 L ∧
        (∀ t, 0 ≤ timeRescale L χ t ∧ timeRescale L χ t ≤ C / L) ∧
        Integrable (timeRescale L χ) ∧
        (∫ t in Set.Ioo 0 L, timeRescale L χ t) = 1 ∧
        Integrable (fun t => (timeRescale L χ t) ^ 2) ∧
        Integrable (fun t => (deriv (timeRescale L χ) t) ^ 2) ∧
        (∫ t in Set.Ioo 0 L, (timeRescale L χ t) ^ 2) ≤ C / L ∧
        (∫ t in Set.Ioo 0 L, (deriv (timeRescale L χ) t) ^ 2) ≤ C / L ^ 3 := by
  obtain ⟨χ, hχ, hc, hs, hn, hi, hu⟩ := exists_normalized_time_cutoff
  obtain ⟨M, hM⟩ := hχ.continuous.bddAbove_range_of_hasCompactSupport hc
  let C := max 1 (max M (max (∫ t, (χ t) ^ 2) (∫ t, (deriv χ t) ^ 2)))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMC : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : (∫ t, (χ t) ^ 2) ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBC : (∫ t, (deriv χ t) ^ 2) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨χ, C, hCpos, hχ, hc, hs, hn, hu, ?_⟩
  intro L hL
  have hsm := contDiff_timeRescale hχ L
  have hcomp := hasCompactSupport_timeRescale hL.ne' hc
  refine ⟨hsm, hcomp, tsupport_timeRescale_subset hL hs, ?_,
    integrable_timeRescale hL.ne' hi, ?_,
    integrable_sq_of_continuous_of_hasCompactSupport hsm.continuous hcomp,
    integrable_sq_deriv_of_smooth_of_hasCompactSupport hsm hcomp, ?_, ?_⟩
  · intro t
    refine ⟨timeRescale_nonneg hL hn t, ?_⟩
    have ht : χ (t / L) ≤ C := (hM (Set.mem_range_self _)).trans hMC
    simpa only [timeRescale, div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hL.le)
  · rw [setIntegral_timeRescale hL hs, hu]
  · rw [setIntegral_sq_timeRescale hL hs]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hAC (inv_nonneg.mpr hL.le)
  · rw [setIntegral_sq_deriv_timeRescale hL hs (hχ.differentiable (by simp))]
    simpa only [div_eq_mul_inv, inv_pow, mul_comm] using
      mul_le_mul_of_nonneg_left hBC (pow_nonneg (inv_nonneg.mpr hL.le) 3)

end SpaceTimeHWI.Analysis

end
