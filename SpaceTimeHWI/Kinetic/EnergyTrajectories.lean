/-
Modified energy on absolutely continuous controlled trajectories.
-/
module

public import SpaceTimeHWI.Kinetic.EnergyDynamics
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Energy estimates on actual absolutely continuous trajectories

These ordinary providers concern the deterministic path calculation in the
proof of Li--Lu, arXiv:2611.04831v2, Lemma A.5. They use an actual absolutely
continuous phase curve and the characteristic equation almost everywhere.
Energy absolute continuity and its derivative are derived, not assumed.
All time hypotheses concern the stated finite interval. No superposition
measure or probability-law conclusion is asserted here.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem contDiff_modified_energy {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) :
    ContDiff ℝ 1 (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) := by
  have hpotential : ContDiff ℝ 1 (fun z : H × H ↦ U z.1) := hU.comp contDiff_fst
  have hposition : ContDiff ℝ 1 (fun z : H × H ↦ c * ‖z.1‖ ^ 2) :=
    contDiff_const.mul (contDiff_fst.norm_sq ℝ)
  have hvelocity : ContDiff ℝ 1 (fun z : H × H ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :=
    contDiff_const.mul (contDiff_snd.norm_sq ℝ)
  exact ((hpotential.add hposition).add contDiff_const).add hvelocity

/-- The literal energy of an absolutely continuous phase curve is absolutely
continuous. Local C¹ regularity of the potential on the compact trajectory
image supplies the needed Lipschitz estimate. -/
theorem absolutelyContinuous_modified_energy {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) {Z : ℝ → H × H} {a b : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b) :
    AbsolutelyContinuousOnInterval (fun t ↦
      U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2) a b := by
  let E := fun z : H × H ↦
    U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hE : ContDiff ℝ 1 E := contDiff_modified_energy hU c C₀
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hZ.continuousOn)
    hE.locallyLipschitz.locallyLipschitzOn
  exact hL.comp_absolutelyContinuousOnInterval (fun t ht ↦ ⟨t, ht, rfl⟩) hZ

variable [CompleteSpace H]

/-- The actual characteristic derivative gives the derivative of the literal
energy along the phase curve at the same time. -/
theorem hasDerivAt_modified_energy_curve {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) {Z : ℝ → H × H} {t : ℝ} (A : H)
    (hZ : HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A) t) :
    HasDerivAt (fun s ↦
      U (Z s).1 + c * ‖(Z s).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z s).2‖ ^ 2)
      (2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A⟫) t := by
  let E := fun z : H × H ↦
    U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hE : ContDiff ℝ 1 E := contDiff_modified_energy hU c C₀
  have h := (hE.differentiable (by decide) (Z t)).hasFDerivAt.comp_hasDerivAt t hZ
  have hvalue : fderiv ℝ E (Z t) ((Z t).2, -gradient U (Z t).1 + A) =
      2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A⟫ :=
    fderiv_modified_energy_controlled_drift
      (hU.differentiable (by decide) (Z t).1) c C₀ (Z t).2 A
  rw [hvalue] at h
  exact h

/-- The characteristic equation almost everywhere yields the exact energy
derivative almost everywhere on the same closed time interval. -/
theorem ae_hasDerivAt_modified_energy_curve {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) {Z : ℝ → H × H} {A : ℝ → H} {a b : ℝ}
    (hZ : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦
        U (Z s).1 + c * ‖(Z s).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z s).2‖ ^ 2)
        (2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A t⟫) t := by
  filter_upwards [hZ] with t ht
  exact hasDerivAt_modified_energy_curve hU c C₀ (A t) ht

/-- The characteristic energy derivative is integrable and its integral is
the actual energy increment. Its integrability follows from the derived
absolute continuity of energy. -/
theorem modified_energy_curve_integral_identity {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) {Z : ℝ → H × H} {A : ℝ → H} {a b : ℝ}
    (hab : a ≤ b) (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A t) t) :
    IntervalIntegrable (fun t ↦
      2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A t⟫) volume a b ∧
      (∫ t in a..b, 2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A t⟫) =
        (U (Z b).1 + c * ‖(Z b).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z b).2‖ ^ 2) -
        (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2) := by
  let e := fun t ↦ U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2
  have he : AbsolutelyContinuousOnInterval e a b := absolutelyContinuous_modified_energy hU c C₀ hZ
  have heq : deriv e =ᵐ[volume.restrict (uIoc a b)]
      (fun t ↦ 2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A t⟫) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (ae_hasDerivAt_modified_energy_curve hU c C₀ hODE)] with t ht
    exact ht.deriv
  exact ⟨he.intervalIntegrable_deriv.congr_ae heq,
    (intervalIntegral.integral_congr_ae_restrict heq).symm.trans he.integral_deriv_eq_sub⟩

private theorem ac_le_exp_mul_of_ae_deriv_le {e q : ℝ → ℝ} {a b K : ℝ}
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

/-- An actual absolutely continuous controlled characteristic satisfies the
energy bound with the integrated squared control. The ODE is required only
almost everywhere on the stated interval. -/
theorem modified_energy_curve_bound {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {Z : ℝ → H × H} {A : ℝ → H} {a b : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A t) t)
    (hA : IntervalIntegrable (fun t ↦ ‖A t‖ ^ 2) volume a b) :
    ∀ t ∈ Icc a b,
      U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2 ≤
        Real.exp ((2 * c + 1) * (t - a)) *
          (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2 +
            (1 / 2 : ℝ) * ∫ s in a..t, ‖A s‖ ^ 2) := by
  let e := fun t ↦ U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2
  have he : AbsolutelyContinuousOnInterval e a b := absolutelyContinuous_modified_energy hU c C₀ hZ
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt e (2 * c * ⟪(Z t).1, (Z t).2⟫ + ⟪(Z t).2, A t⟫) t :=
    ae_hasDerivAt_modified_energy_curve hU c C₀ hODE
  have hbound : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv e t ≤ (2 * c + 1) * e t + (1 / 2 : ℝ) * ‖A t‖ ^ 2 := by
    filter_upwards [hderiv] with t ht
    rw [ht.deriv]
    have hpoint := abs_fderiv_modified_energy_controlled_drift_le
      (hU.differentiable (by decide) (Z t).1) hc C₀ (Z t).2 (A t) (hE (Z t))
    rw [fderiv_modified_energy_controlled_drift
      (hU.differentiable (by decide) (Z t).1) c C₀ (Z t).2 (A t)] at hpoint
    exact (le_abs_self _).trans hpoint
  intro t ht
  have hcoeff : 0 ≤ 2 * c + 1 := by linarith only [hc]
  have hnonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ (1 / 2 : ℝ) * ‖A s‖ ^ 2 :=
    Eventually.of_forall (fun s ↦ by positivity)
  simpa only [intervalIntegral.integral_const_mul] using
    ac_le_exp_mul_of_ae_deriv_le hcoeff he
      (hA.const_mul (1 / 2 : ℝ)) hnonneg hbound t ht

/-- The deterministic energy estimate is uniform on the whole time interval,
with the total squared control integral on that interval. -/
theorem modified_energy_curve_uniform_bound {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {Z : ℝ → H × H} {A : ℝ → H} {a b : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A t) t)
    (hA : IntervalIntegrable (fun t ↦ ‖A t‖ ^ 2) volume a b) :
    ∀ t ∈ Icc a b,
      U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2 ≤
        Real.exp ((2 * c + 1) * (b - a)) *
          (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2 +
            (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) := by
  intro t ht
  let e := fun s ↦ U (Z s).1 + c * ‖(Z s).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z s).2‖ ^ 2
  have hpoint := modified_energy_curve_bound hU hc C₀ hE hZ hODE hA t ht
  change e t ≤ Real.exp ((2 * c + 1) * (t - a)) *
    (e a + (1 / 2 : ℝ) * ∫ s in a..t, ‖A s‖ ^ 2) at hpoint
  have hmono : (∫ s in a..t, ‖A s‖ ^ 2) ≤ ∫ s in a..b, ‖A s‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall (fun s ↦ sq_nonneg ‖A s‖)) hA
  have hinit : 0 ≤ e a :=
    (by positivity : 0 ≤ 1 + ‖(Z a).1‖ ^ 2 + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2).trans (hE (Z a))
  have htotal : 0 ≤ ∫ s in a..b, ‖A s‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (ht.1.trans ht.2) (fun s ↦ sq_nonneg ‖A s‖)
  have hcoeff : 0 ≤ 2 * c + 1 := by linarith only [hc]
  have hexp : Real.exp ((2 * c + 1) * (t - a)) ≤ Real.exp ((2 * c + 1) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hcoeff)
  change e t ≤ Real.exp ((2 * c + 1) * (b - a)) *
    (e a + (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2)
  calc
    e t ≤ Real.exp ((2 * c + 1) * (t - a)) *
        (e a + (1 / 2 : ℝ) * ∫ s in a..t, ‖A s‖ ^ 2) := hpoint
    _ ≤ Real.exp ((2 * c + 1) * (t - a)) *
        (e a + (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmono]) (Real.exp_pos _).le
    _ ≤ Real.exp ((2 * c + 1) * (b - a)) *
        (e a + (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)

/-- The same actual trajectory has a uniform physical squared-radius bound.
The radius is the sum of the position and velocity squares. -/
theorem phase_sq_curve_uniform_bound {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {Z : ℝ → H × H} {A : ℝ → H} {a b : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt Z ((Z t).2, -gradient U (Z t).1 + A t) t)
    (hA : IntervalIntegrable (fun t ↦ ‖A t‖ ^ 2) volume a b) :
    ∀ t ∈ Icc a b, ‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2 ≤
      2 * Real.exp ((2 * c + 1) * (b - a)) *
        (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) := by
  intro t ht
  have hbound := modified_energy_curve_uniform_bound hU hc C₀ hE hZ hODE hA t ht
  have hphase : ‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2 ≤
      2 * (U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2) := by
    nlinarith only [hE (Z t), sq_nonneg ‖(Z t).1‖]
  calc
    ‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2 ≤
        2 * (U (Z t).1 + c * ‖(Z t).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z t).2‖ ^ 2) := hphase
    _ ≤ 2 * (Real.exp ((2 * c + 1) * (b - a)) *
        (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 2 * Real.exp ((2 * c + 1) * (b - a)) *
        (U (Z a).1 + c * ‖(Z a).1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖(Z a).2‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) := by ring

end SpaceTimeHWI.Kinetic

end
