/-
Integrating-factor estimates for actual absolutely continuous observables.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grönwall bounds for actual absolutely continuous functions

These ordinary providers use the integrating factor and the genuine
Lebesgue derivative of an integral primitive. Endpoint identities are
inputs only to the elementary primitive lemma; the PDE consumer derives
those identities from its compact-test weak equation.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SpaceTimeHWI.Analysis

/-- An integrating factor bounds an absolutely continuous observable from
its almost-everywhere differential inequality and nonnegative forcing. -/
theorem ac_le_exp_mul_of_ae_deriv_le {e q : ℝ → ℝ} {a b K : ℝ}
    (hK : 0 ≤ K) (he : AbsolutelyContinuousOnInterval e a b)
    (hq : IntervalIntegrable q volume a b)
    (hq_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ q s)
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv e s ≤ K * e s + q s) :
    ∀ t ∈ Icc a b, e t ≤ Real.exp (K * (t - a)) * (e a + ∫ s in a..t, q s) := by
  let w := fun s ↦ Real.exp (-K * (s - a)) * e s
  have hfactor : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-K * (s - a))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hw : AbsolutelyContinuousOnInterval w a b :=
    hfactor.contDiffOn.absolutelyContinuousOnInterval.mul he
  have he_diff : ∀ᵐ s ∂volume.restrict (Icc a b), DifferentiableAt ℝ e s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [he.ae_differentiableAt] with s hs hmem
    exact hs (Icc_subset_uIcc hmem)
  have hw_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv w s ≤ q s := by
    filter_upwards [he_diff, hderiv, hq_nonneg, ae_restrict_mem measurableSet_Icc]
      with s hs hbound hqpos hmem
    have hf : HasDerivAt (fun u : ℝ ↦ Real.exp (-K * (u - a)))
        (Real.exp (-K * (s - a)) * -K) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).sub_const a).const_mul (-K)).exp
    have hwd := hf.mul hs.hasDerivAt
    change HasDerivAt w _ s at hwd
    rw [hwd.deriv]
    have hsub : deriv e s - K * e s ≤ q s := by linarith only [hbound]
    have hexp : Real.exp (-K * (s - a)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hproduct := mul_nonneg hK (sub_nonneg.mpr hmem.1)
      simpa only [neg_mul] using neg_nonpos.mpr hproduct
    calc
      Real.exp (-K * (s - a)) * -K * e s + Real.exp (-K * (s - a)) * deriv e s =
          Real.exp (-K * (s - a)) * (deriv e s - K * e s) := by ring
      _ ≤ Real.exp (-K * (s - a)) * q s :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ ≤ q s := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hqpos
  intro t ht
  have hsubinterval : uIcc a t ⊆ uIcc a b :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  have hwt := hw.mono hsubinterval
  have hqt := hq.mono_set hsubinterval
  have hcomparison := intervalIntegral.integral_mono_ae_restrict ht.1
    hwt.intervalIntegrable_deriv hqt
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hw_deriv)
  rw [hwt.integral_deriv_eq_sub] at hcomparison
  change Real.exp (-K * (t - a)) * e t - Real.exp (-K * (a - a)) * e a ≤
    ∫ s in a..t, q s at hcomparison
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hcomparison
  have hscaled : Real.exp (-K * (t - a)) * e t ≤ e a + ∫ s in a..t, q s := by
    linarith only [hcomparison]
  have hexp : Real.exp (K * (t - a)) * Real.exp (-K * (t - a)) = 1 := by
    rw [← Real.exp_add, show K * (t - a) + -K * (t - a) = 0 by ring, Real.exp_zero]
  calc
    e t = Real.exp (K * (t - a)) * (Real.exp (-K * (t - a)) * e t) := by
      rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (K * (t - a)) * (e a + ∫ s in a..t, q s) :=
      mul_le_mul_of_nonneg_left hscaled (Real.exp_pos _).le

/-- An actual endpoint primitive identity gives its derivative almost
everywhere, including when the time measure is written on the closed interval. -/
theorem ae_hasDerivAt_of_intervalIntegral_eq {e G : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hG : IntervalIntegrable G volume a b)
    (heq : ∀ t ∈ Icc a b, e t - e a = ∫ s in a..t, G s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt e (G t) t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hG.ae_hasDerivAt_integral] with t ht htd
  have htcc : t ∈ uIcc a b := by
    simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht
  have hp := (htd htcc a (by simp)).const_add (e a)
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  linarith only [heq s (Ioo_subset_Icc_self hs)]

/-- The integrating-factor estimate is uniform on the full interval when
the initial value and forcing are nonnegative. -/
theorem ac_le_exp_mul_total_of_ae_deriv_le {e q : ℝ → ℝ} {a b K : ℝ}
    (hK : 0 ≤ K) (he : AbsolutelyContinuousOnInterval e a b)
    (hq : IntervalIntegrable q volume a b) (he₀ : 0 ≤ e a)
    (hq_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ q s)
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv e s ≤ K * e s + q s) :
    ∀ t ∈ Icc a b, e t ≤ Real.exp (K * (b - a)) * (e a + ∫ s in a..b, q s) := by
  intro t ht
  have hleft := hq.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hright := hq.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))
  have hremaining : 0 ≤ ∫ s in t..b, q s :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.2
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht.1 le_rfl) hq_nonneg)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hmono : (∫ s in a..t, q s) ≤ ∫ s in a..b, q s := by linarith only [hsplit, hremaining]
  have htotal : 0 ≤ ∫ s in a..b, q s :=
    intervalIntegral.integral_nonneg_of_ae_restrict (ht.1.trans ht.2) hq_nonneg
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK)
  calc
    e t ≤ Real.exp (K * (t - a)) * (e a + ∫ s in a..t, q s) :=
      ac_le_exp_mul_of_ae_deriv_le hK he hq hq_nonneg hderiv t ht
    _ ≤ Real.exp (K * (t - a)) * (e a + ∫ s in a..b, q s) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hmono) (Real.exp_pos _).le
    _ ≤ Real.exp (K * (b - a)) * (e a + ∫ s in a..b, q s) :=
      mul_le_mul_of_nonneg_right hexp (add_nonneg he₀ htotal)

end SpaceTimeHWI.Analysis

end
