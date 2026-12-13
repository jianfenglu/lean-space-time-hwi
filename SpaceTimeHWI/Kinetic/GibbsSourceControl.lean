/-
Canonical control and occupation weak equation from the literal source current.

-/
module

public import SpaceTimeHWI.Kinetic.GibbsSourceCurrent
public import SpaceTimeHWI.Kinetic.CurrentConvolution
import Mathlib.Tactic.FieldSimp

/-!
# The original current as a canonical control

The actual jointly measurable Lebesgue density and the literal source current
F=wW determine a canonical control A=F/rho. Finite source action proves that
F vanishes on the zero-density set, so the product identity and the exact
occupation action hold without a supplied factorization. The literal ordinary
weak equation then implies the genuine occupation continuity equation.

These ordinary bridges retain arbitrary original slice density representatives.
They impose neither joint measurability of those representatives nor a control
as additional source data. Passing the resulting smoothed chain to the original
density remains a separate renormalization obligation.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff Distributions

namespace SpaceTimeHWI.Kinetic

private theorem source_control_action_density_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (A : E) (hr : 0 ≤ r) :
    (‖r • A‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal r =
      ENNReal.ofReal r * ENNReal.ofReal (‖A‖ ^ 2) := by
  have hs (B : E) : ENNReal.ofReal (‖B‖ ^ 2) = (‖B‖₊ : ℝ≥0∞) ^ 2 := by
    change ENNReal.ofReal ((‖B‖₊ : ℝ) ^ 2) = _
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  rw [← hs, ← ENNReal.ofReal_div_of_pos hrp, ← ENNReal.ofReal_mul hr]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
  field_simp

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal source current gives a canonical measurable control of the
actual occupation law. Its product identity and exact action are conclusions,
including the zero-density convention, rather than supplied factorizations. -/
theorem narrow_gibbs_curve_control_of_source
    {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (W : Z → V) (hW : Measurable W)
    (hfinite : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < (⊤ : ℝ≥0∞)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let F : Z → V := fun p => w p.2 • W p
    let A : Z → V := fun p => (ρ p)⁻¹ • F p
    Measurable A ∧
      (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod volume, ρ p • A p = F p) ∧
      (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) =
        ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
          ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂volume.restrict (Ioo 0 T) := by
  intro μ κ f w ρ F A
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hcurrent := narrow_gibbs_curve_ordinary_current_of_source
    hT τ U hU hZ ν g hg0 hmass hν W hW hfinite
  have hA : Measurable A := hdensity.1.inv.smul hcurrent.1
  have hproduct : ∀ᵐ p ∂τ.prod volume, ρ p • A p = F p := by
    filter_upwards [hcurrent.2.2.2.1] with p hp
    by_cases hz : ρ p = 0
    · rw [hz, zero_smul]
      exact (hp hz).symm
    · change ρ p • ((ρ p)⁻¹ • F p) = F p
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hoccupation : occupationMeasure hT ν =
      (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)) := hdensity.2.2.2.2.2
  refine ⟨hA, hproduct, ?_⟩
  rw [hoccupation, lintegral_withDensity_eq_lintegral_mul _
    hdensity.1.ennreal_ofReal (hA.norm.pow_const 2).ennreal_ofReal]
  calc
    _ = ∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume := by
      apply lintegral_congr_ae
      filter_upwards [hproduct] with p hp
      change ENNReal.ofReal (ρ p) * ENNReal.ofReal (‖A p‖ ^ 2) = _
      rw [← source_control_action_density_smul (ρ p) (A p) (hdensity.2.1 p), hp]
    _ = _ := hcurrent.2.2.2.2

/-- The actual ordinary source equation with F=wW implies the occupation
continuity equation for the constructed canonical control. The original
current and source action remain the only current inputs. -/
theorem narrow_gibbs_curve_weak_continuity_of_source
    {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (W : Z → V) (hW : Measurable W)
    (hfinite : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < (⊤ : ℝ≥0∞)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let F : Z → V := fun p => w p.2 • W p
    let A : Z → V := fun p => (ρ p)⁻¹ • F p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))) →
      Measurable A ∧
      (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) < (⊤ : ℝ≥0∞) ∧
      HasWeakContinuityEquation Ω (occupationMeasure hT ν)
        (fun p => (p.2.2, -gradient U p.2.1 + A p)) := by
  intro μ κ f w ρ F A Ω hweak
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hcontrol := narrow_gibbs_curve_control_of_source hT U hU hZ ν g hg0 hmass hν W hW hfinite
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hbase : τ.prod (volume : Measure P) = (volume : Measure Z).restrict Ω := by
    rw [show (volume : Measure Z) = (volume : Measure ℝ).prod (volume : Measure P) from
      Measure.volume_eq_prod ℝ P]
    change τ.prod (volume : Measure P) =
      ((volume : Measure ℝ).prod (volume : Measure P)).restrict (Ioo 0 T ×ˢ univ)
    simpa only [τ, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure P))
        (Ioo 0 T) (univ : Set P))
  have hproduct : ∀ᵐ p ∂(volume : Measure Z).restrict Ω, ρ p • A p = F p := by
    rw [← hbase]
    exact hcontrol.2.1
  let r : Z → ℝ := (Ω : Set Z).indicator ρ
  have hr : Measurable r := hdensity.1.indicator Ω.isOpen.measurableSet
  have hr0 (p : Z) : 0 ≤ r p := indicator_nonneg (fun z _hz => hdensity.2.1 z) p
  have hη : occupationMeasure hT ν = (volume : Measure Z).withDensity
      (fun p => ENNReal.ofReal (r p)) := by
    rw [show (volume : Measure Z) = (volume : Measure ℝ).prod (volume : Measure P) from
      Measure.volume_eq_prod ℝ P]
    apply occupationMeasure_eq_withDensity_indicator hT ν (volume : Measure P) hdensity.1
    intro s
    rw [← probabilityCurveKernel_of_mem hT ν s.2]
    exact (hdensity.2.2.1 s.1).2.2.symm
  refine ⟨hcontrol.1, ?_, ?_⟩
  · rw [hcontrol.2.2]
    exact hfinite
  · rw [hη]
    apply (hasWeakContinuityEquation_withDensity_ofReal_iff
      hr.aemeasurable (Eventually.of_forall hr0)).mpr
    apply hweak.congr_ae
    filter_upwards [hproduct, ae_restrict_mem Ω.isOpen.measurableSet] with p hp hpΩ
    simp only [r, indicator_of_mem hpΩ, Prod.smul_mk, smul_add, smul_neg, hp]


end SpaceTimeHWI.Kinetic

end
