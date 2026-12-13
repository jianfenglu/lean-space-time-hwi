/-
Compact-test weak derivatives on a real interval.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact tests for weak derivatives on a real interval

The compact primitive is constructed from the actual interval integral.
It remains supported strictly inside the original interval. Zero weak
first derivative then gives an actual almost-everywhere constant, using
Mathlib's fundamental lemma for smooth compact tests.

Subtracting the actual primitive of an integrable weak derivative gives
absolute continuity and every endpoint integral identity. Only continuity
on the closed interval and integrability on its interior are required.

These ordinary analytic providers introduce no source equation, endpoint
identity, or path law as a definition or an extra premise.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Distributions

namespace SpaceTimeHWI.Analysis

private theorem compact_subset_strict_inner_interval {a b : ℝ} (hab : a < b)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Ioo a b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ K ⊆ Ioo c d := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3,
      by linarith, by linarith, by linarith, ?_⟩
    simp [hKe]
  · obtain ⟨l, hl⟩ := hK.exists_isLeast hKn
    obtain ⟨r, hr⟩ := hK.exists_isGreatest hKn
    have hal := (hKsub hl.1).1
    have hrb := (hKsub hr.1).2
    have hlr := hl.2 hr.1
    refine ⟨(a + l) / 2, (r + b) / 2,
      by linarith, by linarith, by linarith, ?_⟩
    intro x hx
    have hlx := hl.2 hx
    have hxr := hr.2 hx
    constructor <;> linarith

/-- A zero-mean smooth compact test has a true smooth compact primitive
inside the same open interval. -/
theorem exists_testFunction_primitive_of_integral_eq_zero
    {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huK : HasCompactSupport u)
    (huI : tsupport u ⊆ Ioo a b) (hu0 : ∫ x, u x = 0) :
    ∃ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ), ∀ x, deriv ψ x = u x := by
  obtain ⟨c, d, hac, hcd, hdb, hucd⟩ :=
    compact_subset_strict_inner_interval hab huK huI
  let P : ℝ → ℝ := fun t => ∫ x in c..t, u x
  have hPderiv (t : ℝ) : HasDerivAt P (u t) t :=
    (hu.continuous.integral_hasStrictDerivAt c t).hasDerivAt
  have hPd : deriv P = u := funext fun t => (hPderiv t).deriv
  have hPsmooth : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hPderiv t).differentiableAt, ?_⟩
    rw [hPd]
    exact hu
  have hPleft (t : ℝ) (ht : t ≤ c) : P t = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun x hx => by
      have hxc : x ≤ c := (show x ∈ Ioc t c from by
        simpa only [uIoc_of_ge ht] using hx).2
      exact image_eq_zero_of_notMem_tsupport fun hxu =>
        (not_lt_of_ge hxc) (hucd hxu).1
  have hPright (t : ℝ) (ht : d ≤ t) : P t = 0 := by
    change (∫ x in c..t, u x) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset ?_, hu0]
    intro x hx
    have hx' := hucd (subset_tsupport u hx)
    exact ⟨hx'.1, hx'.2.le.trans ht⟩
  have hsupp : Function.support P ⊆ Icc c d := by
    intro t ht
    by_contra hnot
    change ¬(c ≤ t ∧ t ≤ d) at hnot
    rcases not_and_or.mp hnot with htc | hdt
    · exact ht (hPleft t (le_of_lt (lt_of_not_ge htc)))
    · exact ht (hPright t (le_of_lt (lt_of_not_ge hdt)))
  have hPK : HasCompactSupport P :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hPI : tsupport P ⊆ Ioo a b := by
    have hPc : tsupport P ⊆ Icc c d := closure_minimal hsupp isClosed_Icc
    intro t ht
    exact ⟨hac.trans_le (hPc ht).1, (hPc ht).2.trans_lt hdb⟩
  exact ⟨⟨P, hPsmooth, hPK, hPI⟩, fun t => (hPderiv t).deriv⟩

private theorem exists_testFunction_integral_eq_one {a b : ℝ} (hab : a < b) :
    ∃ η : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ), ∫ t, η t = 1 := by
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hsub : tsupport (χ.normed volume) ⊆ Ioo a b := by
    rw [χ.tsupport_normed_eq]
    intro t ht
    have hd : |t - (a + b) / 2| ≤ (b - a) / 4 := by
      simpa [Metric.mem_closedBall, Real.dist_eq, χ] using ht
    obtain ⟨hl, hr⟩ := abs_le.mp hd
    constructor <;> linarith
  exact ⟨⟨χ.normed volume, χ.contDiff_normed,
    χ.hasCompactSupport_normed, hsub⟩, χ.integral_normed⟩

/-- A locally integrable scalar function with zero weak derivative on a real
interval is almost everywhere constant there. The weak condition is tested
against actual smooth compactly supported derivatives. -/
theorem ae_eq_const_of_integral_test_deriv_eq_zero
    {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : LocallyIntegrableOn F (Ioo a b))
    (hweak : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      ∫ t, deriv ψ t * F t = 0) :
    ∃ C : ℝ, F =ᵐ[volume.restrict (Ioo a b)] fun _ => C := by
  obtain ⟨η, hη⟩ := exists_testFunction_integral_eq_one hab
  let C : ℝ := ∫ t, η t * F t
  have hηi : Integrable η :=
    η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
  have hηFi : Integrable (fun t => η t * F t) := by
    simpa only [smul_eq_mul] using η.integrable_smul hF
  have htest (χ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
      ∫ t, χ t * F t = (∫ t, χ t) * C := by
    let u : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := χ - (∫ t, χ t) • η
    have hχi : Integrable χ :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have hχFi : Integrable (fun t => χ t * F t) := by
      simpa only [smul_eq_mul] using χ.integrable_smul hF
    have hu0 : ∫ t, u t = 0 := by
      change (∫ t, χ t - (∫ s, χ s) * η t) = 0
      rw [integral_sub hχi (hηi.const_mul _), integral_const_mul, hη, mul_one, sub_self]
    obtain ⟨ψ, hψ⟩ := exists_testFunction_primitive_of_integral_eq_zero
      hab u.contDiff u.hasCompactSupport u.tsupport_subset hu0
    have hz : ∫ t, u t * F t = 0 := by
      simpa only [hψ] using hweak ψ
    have heq : (fun t => u t * F t) =
        (fun t => χ t * F t - (∫ s, χ s) * (η t * F t)) := by
      funext t
      change (χ t - (∫ s, χ s) * η t) * F t = _
      ring
    rw [heq, integral_sub hχFi (hηFi.const_mul _), integral_const_mul] at hz
    exact sub_eq_zero.mp hz
  have hFC : LocallyIntegrableOn (fun t => F t - C) (Ioo a b) :=
    hF.sub (continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioo)
  have hzero : ∀ᵐ t, t ∈ Ioo a b → F t - C = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hFC
    intro χ hχsmooth hχK hχI
    let ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨χ, hχsmooth, hχK, hχI⟩
    have hχi : Integrable χ := hχsmooth.continuous.integrable_of_hasCompactSupport hχK
    have hχFi : Integrable (fun t => χ t * F t) := by
      simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using ψ.integrable_smul hF
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hχFi (hχi.mul_const _), integral_mul_const]
    exact sub_eq_zero.mpr (htest ψ)
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hzero]
    with t htab ht
  exact sub_eq_zero.mp (ht htab)

private theorem integral_test_deriv_mul_intervalIntegral
    {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Ioo a b))
    (ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    (∫ t in Ioo a b, deriv ψ t * (∫ r in a..t, G r)) =
      -(∫ t in Ioo a b, ψ t * G t) := by
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hG
  let P : ℝ → ℝ := fun t => ∫ r in a..t, G r
  have hPac : AbsolutelyContinuousOnInterval P a b :=
    hGi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hψac : AbsolutelyContinuousOnInterval ψ a b :=
    (ψ.contDiff.of_le (by simp) : ContDiff ℝ 1 ψ).contDiffOn.absolutelyContinuousOnInterval
  have hψa : ψ a = 0 := ψ.zero_on_compl (by simp)
  have hψb : ψ b = 0 := ψ.zero_on_compl (by simp)
  have hparts := hPac.integral_mul_deriv_eq_deriv_mul hψac
  rw [hψa, hψb, mul_zero, mul_zero, sub_self, zero_sub] at hparts
  have hderiv : (∫ t in a..b, deriv P t * ψ t) = ∫ t in a..b, G t * ψ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hGi.ae_hasDerivAt_integral] with t ht htab
    rw [(ht (uIoc_subset_uIcc htab) a (by simp)).deriv]
  rw [hderiv] at hparts
  simpa only [intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, mul_comm] using hparts

/-- The actual weak derivative identity, continuity on the closed interval,
and integrability of the derivative imply absolute continuity and every
endpoint integral identity. No absolute continuity or endpoint formula is
assumed. The degenerate interval is included. -/
theorem absolutelyContinuousOnInterval_and_integral_eq_sub_of_weak_deriv
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : IntegrableOn G (Ioo a b))
    (hweak : ∀ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, deriv ψ t * F t) = -(∫ t in Ioo a b, ψ t * G t)) :
    AbsolutelyContinuousOnInterval F a b ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, G r := by
  rcases hab.eq_or_lt with rfl | hablt
  · refine ⟨.refl F a, ?_⟩
    intro s hs t ht
    have hs' : s = a := le_antisymm hs.2 hs.1
    have ht' : t = a := le_antisymm ht.2 ht.1
    simp [hs', ht']
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hablt.le).2 hG
  let P : ℝ → ℝ := fun t => ∫ r in a..t, G r
  have hPac : AbsolutelyContinuousOnInterval P a b :=
    hGi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hPcont : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hablt.le] using hPac.continuousOn
  have hFPcont : ContinuousOn (fun t => F t - P t) (Icc a b) := hF.sub hPcont
  have hFPlocal : LocallyIntegrableOn (fun t => F t - P t) (Ioo a b) :=
    (hFPcont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
  have hzero (ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
      ∫ t, deriv ψ t * (F t - P t) = 0 := by
    have hψdcont : Continuous (deriv ψ) := ψ.contDiff.continuous_deriv (by simp)
    have hFi : IntegrableOn (fun t => deriv ψ t * F t) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hablt.le).1
        ((hψdcont.continuousOn.mul hF).intervalIntegrable_of_Icc hablt.le)
    have hPi : IntegrableOn (fun t => deriv ψ t * P t) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hablt.le).1
        ((hψdcont.continuousOn.mul hPcont).intervalIntegrable_of_Icc hablt.le)
    calc
      (∫ t, deriv ψ t * (F t - P t)) =
          ∫ t in Ioo a b, deriv ψ t * (F t - P t) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        have hd0 : deriv ψ t = 0 := image_eq_zero_of_notMem_tsupport fun ht' =>
          ht (ψ.tsupport_subset (tsupport_deriv_subset ht'))
        simp [hd0]
      _ = (∫ t in Ioo a b, deriv ψ t * F t) -
          ∫ t in Ioo a b, deriv ψ t * P t := by
        simp_rw [mul_sub]
        exact integral_sub hFi hPi
      _ = 0 := by
        rw [hweak ψ, integral_test_deriv_mul_intervalIntegral hablt.le hG ψ, sub_self]
  obtain ⟨C, hC⟩ := ae_eq_const_of_integral_test_deriv_eq_zero hablt hFPlocal hzero
  rw [restrict_Ioo_eq_restrict_Icc] at hC
  have hCpoint : EqOn (fun t => F t - P t) (fun _ => C) (Icc a b) :=
    Measure.eqOn_Icc_of_ae_eq volume hablt.ne hC hFPcont continuousOn_const
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : F t = P t + C := by
    have := hCpoint ht
    linarith
  have hCdiff : ContDiffOn ℝ 1 (fun _ : ℝ => C) (uIcc a b) :=
    contDiff_const.contDiffOn
  have hCac : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) a b :=
    hCdiff.absolutelyContinuousOnInterval
  refine ⟨(hPac.add hCac).congr ?_, ?_⟩
  · intro t ht
    exact (hrep t (by simpa only [uIcc_of_le hablt.le] using ht)).symm
  · intro s hs t ht
    have hGt : IntervalIntegrable G volume a t :=
      hGi.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le hablt.le] using ht))
    have hGs : IntervalIntegrable G volume a s :=
      hGi.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le hablt.le] using hs))
    calc
      F t - F s = P t - P s := by rw [hrep t ht, hrep s hs]; ring
      _ = ∫ r in s..t, G r := intervalIntegral.integral_interval_sub_left hGt hGs

end SpaceTimeHWI.Analysis

end
