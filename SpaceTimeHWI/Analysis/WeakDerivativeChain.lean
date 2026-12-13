/-
Renormalization of genuine compact-test weak derivatives in time.
-/
module

public import SpaceTimeHWI.Analysis.WeakDerivativeFTC
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-!
# Scalar time chain rules from the actual weak derivative

The input is the literal compact-test weak derivative, an integrable
derivative representative, and continuity of the prescribed function on the
closed time interval. Absolute continuity and the almost-everywhere
classical derivative are derived from these inputs.

A C1 renormalization is Lipschitz on the actual compact range of that
function. Its chain integrand is genuinely integrable, and the resulting
endpoint identity holds for every pair of times, including the endpoints.
No absolute-continuity, chain-rule, or endpoint identity is an input.

These ordinary analytic providers supply the scalar time step used in the
proof of Li--Lu, arXiv:2611.04831v2, Lemma A.4. They do not assert that a
spacetime PDE has already supplied the required slice weak derivatives or
that a smoothed density has the prescribed continuous time traces.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Distributions

namespace SpaceTimeHWI.Analysis

/-- A continuous representative with the actual integrable compact-test weak
derivative has that classical derivative almost everywhere in the interval. -/
theorem ae_hasDerivAt_of_integral_test_deriv
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : IntegrableOn G (Ioo a b))
    (hweak : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, deriv ψ t * F t) = -(∫ t in Ioo a b, ψ t * G t)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt F (G t) t := by
  have hFTC := absolutelyContinuousOnInterval_and_integral_eq_sub_of_weak_deriv
    hab hF hG hweak
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hG
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hGi.ae_hasDerivAt_integral] with t ht htd
  have htcc : t ∈ uIcc a b := by
    simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht
  have ha : a ∈ uIcc a b := by simp
  have hp := (htd htcc a ha).const_add (F a)
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have he := hFTC.2 a ⟨le_rfl, hab⟩ s (Ioo_subset_Icc_self hs)
  linarith

/-- A C1 scalar map preserves absolute continuity on a compact interval.
Only a Lipschitz bound on the actual compact range is used. -/
theorem absolutelyContinuousOnInterval_comp_of_contDiff
    {a b : ℝ} {F β : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hβ : ContDiff ℝ 1 β) :
    AbsolutelyContinuousOnInterval (fun t => β (F t)) a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨K, hK⟩ := (hβ.contDiffOn : ContDiffOn ℝ 1 β (Icc (-C) C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ hF
  intro t ht
  have hFt : |F t| ≤ C := by simpa only [Real.norm_eq_abs] using hC t ht
  exact abs_le.mp hFt

/-- The genuine weak derivative gives the renormalized endpoint identity.
The chain integrand's integrability and the renormalized function's absolute
continuity are conclusions. No global bound on the derivative of the C1
renormalization is required. -/
theorem renormalized_integral_eq_sub_of_weak_deriv
    {a b : ℝ} (hab : a ≤ b) {F G β : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : IntegrableOn G (Ioo a b))
    (hweak : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, deriv ψ t * F t) = -(∫ t in Ioo a b, ψ t * G t))
    (hβ : ContDiff ℝ 1 β) :
    IntegrableOn (fun t => deriv β (F t) * G t) (Ioo a b) ∧
      AbsolutelyContinuousOnInterval (fun t => β (F t)) a b ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        β (F t) - β (F s) = ∫ r in s..t, deriv β (F r) * G r := by
  have hFTC := absolutelyContinuousOnInterval_and_integral_eq_sub_of_weak_deriv
    hab hF hG hweak
  have hac := absolutelyContinuousOnInterval_comp_of_contDiff hFTC.1 hβ
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hG
  have hβd : ContinuousOn (fun t => deriv β (F t)) (uIcc a b) := by
    simpa only [uIcc_of_le hab, Function.comp_def] using
      (hβ.continuous_deriv (by decide)).comp_continuousOn hF
  have hint : IntervalIntegrable (fun t => deriv β (F t) * G t) volume a b :=
    hGi.continuousOn_mul hβd
  have hderiv := ae_hasDerivAt_of_integral_test_deriv hab hF hG hweak
  rw [restrict_Ioo_eq_restrict_Icc] at hderiv
  have hderiv' : ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt F (G t) t :=
    (ae_restrict_iff' measurableSet_Icc).mp hderiv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hint, hac, ?_⟩
  intro s hs t ht
  have hsub : uIcc s t ⊆ uIcc a b := uIcc_subset_uIcc
    (by simpa only [uIcc_of_le hab] using hs)
    (by simpa only [uIcc_of_le hab] using ht)
  calc
    β (F t) - β (F s) = ∫ r in s..t, deriv (fun q => β (F q)) r :=
      (hac.mono hsub).integral_deriv_eq_sub.symm
    _ = ∫ r in s..t, deriv β (F r) * G r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv'] with r hr hrst
      have hrab : r ∈ Icc a b := by
        simpa only [uIcc_of_le hab] using hsub (uIoc_subset_uIcc hrst)
      exact ((hβ.differentiable (by decide) (F r)).hasDerivAt.comp r (hr hrab)).deriv

end SpaceTimeHWI.Analysis

end
