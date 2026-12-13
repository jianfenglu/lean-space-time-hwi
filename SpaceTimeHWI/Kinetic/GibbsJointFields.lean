/-
Actual joint Lebesgue density, ordinary score, and controlled current of Gibbs curves.
-/
module

public import SpaceTimeHWI.Kinetic.GibbsFisherCurve
public import SpaceTimeHWI.Kinetic.OccupationDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint ordinary fields from the original narrow Gibbs curve

The canonical joint Radon--Nikodym density, multiplied by the literal Gibbs
weight, gives a jointly measurable Lebesgue density. Every prescribed time
slice agrees with the original density, including both endpoints. Unit mass
provides product L1 membership for any finite time measure, and the actual
occupation measure is identified with this density.

Finite integrated original velocity Fisher information constructs the ordinary
score with its genuine weak velocity derivative, vacuum value, normalized L2
membership, and exact integrated extended action. A measurable control with
finite original occupation action similarly supplies its literal ordinary
current and exact action. No raw joint measurability of the supplied original
density representatives, selected weak-gradient field, or score-action identity
is assumed. These are ordinary input bridges for the Appendix A approximation
arguments, not numbered source conclusions.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-- The canonical joint RN density of an actual narrow Gibbs curve, multiplied
by the literal Gibbs weight, is a joint Lebesgue density. Every original time
slice is recovered, including both endpoints, and its product L1 membership
follows from normalization and finite time mass. -/
theorem narrow_gibbs_curve_joint_lebesgue_density
    {d m : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))
    let κ := probabilityCurveKernel hab ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => w p.2 * f p
    (∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z) →
      (∀ s, (∫ z, g s z ∂μ) = 1) →
      (∀ s, (ν s : Measure _) = μ.withDensity (fun z => ENNReal.ofReal (g s z))) →
      Measurable ρ ∧ (∀ p, 0 ≤ ρ p) ∧
      (∀ t, Integrable (fun z => ρ (t, z)) volume ∧ (∫ z, ρ (t, z)) = 1 ∧
        volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))) = κ t) ∧
      (∀ s : Icc a b, (fun z => ρ (s.1, z)) =ᵐ[volume] fun z => w z * g s z) ∧
      Integrable ρ (τ.prod volume) ∧
      τ ⊗ₘ κ = (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)) := by
  intro μ κ f w ρ hg0 hmass hν
  have hrn := narrow_curve_joint_density hab ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc a b, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hρmeas : Measurable ρ := (hw.measurable.comp measurable_snd).mul hrn.1
  have hρ0 (p) : 0 ≤ ρ p := mul_nonneg (hw0 p.2).le (hrn.2.1 p)
  have hwtoreal (z) : (ENNReal.ofReal (w z)).toReal = w z :=
    ENNReal.toReal_ofReal (hw0 z).le
  have hwt : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))),
      ENNReal.ofReal (w z) < (⊤ : ℝ≥0∞) := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hslice (t : ℝ) : Integrable (fun z => ρ (t, z)) volume ∧
      (∫ z, ρ (t, z)) = 1 ∧
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))) = κ t := by
    have hfi := (hrn.2.2.1 t).1
    rw [hμeq] at hfi
    have hri := (integrable_withDensity_iff_integrable_smul'
      hw.measurable.ennreal_ofReal hwt).mp hfi
    have hm := (hrn.2.2.1 t).2.1
    rw [hμeq, integral_withDensity_eq_integral_toReal_smul
      hw.measurable.ennreal_ofReal hwt] at hm
    refine ⟨by simpa only [hwtoreal, smul_eq_mul] using hri,
      by simpa only [hwtoreal, smul_eq_mul] using hm, ?_⟩
    calc
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))) =
          volume.withDensity (fun z => ENNReal.ofReal (w z) * ENNReal.ofReal (f (t, z))) := by
        congr 1
        funext z
        exact ENNReal.ofReal_mul (hw0 z).le
      _ = (volume.withDensity (fun z => ENNReal.ofReal (w z))).withDensity
          (fun z => ENNReal.ofReal (f (t, z))) :=
        withDensity_mul volume hw.measurable.ennreal_ofReal
          (hrn.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      _ = κ t := by rw [← hμeq]; exact (hrn.2.2.1 t).2.2
  refine ⟨hρmeas, hρ0, hslice, ?_, ?_, ?_⟩
  · intro s
    filter_upwards [hback.ae_le (hrn.2.2.2 s)] with z hz
    exact congrArg (w z * ·) hz
  · apply (integrable_prod_iff hρmeas.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (hslice t).1, ?_⟩
    have hnorm : (fun t => ∫ z, ‖ρ (t, z)‖) = fun _ => (1 : ℝ) := by
      funext t
      simp only [Real.norm_eq_abs, abs_of_nonneg (hρ0 _)]
      exact (hslice t).2.1
    rw [hnorm]
    exact integrable_const 1
  · exact compProd_eq_withDensity_prod_of_ae_eq hρmeas.ennreal_ofReal
      (Eventually.of_forall fun t => (hslice t).2.2.symm)


/-- Original narrow-curve densities and finite integrated source Fisher
construct the actual joint ordinary score for the canonical Lebesgue density.
The exact action, genuine weak derivative, vacuum value, and integrability
are conclusions; no raw joint density or preselected score is an input. -/
theorem narrow_gibbs_curve_joint_score
    {d : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (hfinite : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc a b hab t))
      (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) ∂τ) < (⊤ : ℝ≥0∞)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let κ := probabilityCurveKernel hab ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => w p.2 * f p
    ∃ S : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d),
      StronglyMeasurable S ∧ Integrable S (τ.prod volume) ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • S p) 2 (τ.prod volume) ∧
      (∀ p, ρ p = 0 → S p = 0) ∧
      (∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => ρ (t, z)) (fun z => S (t, z) - ρ (t, z) • z.2)) ∧
      (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
        (∫⁻ t, velocityFisherInformation U hZ (g (projIcc a b hab t))
          (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) ∂τ) := by
  intro μ κ f w ρ
  have hrn := narrow_curve_joint_density hab ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc a b, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hab τ U hU hZ ν g
    hg0 hmass hν
  have hρmeas : Measurable ρ := hdensity.1
  have hρ0 : ∀ p, 0 ≤ ρ p := hdensity.2.1
  have hρint : Integrable ρ (τ.prod volume) := hdensity.2.2.2.2.1
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc a b hab t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc a b hab t))).aemeasurable
      (hg0 (projIcc a b hab t))
    exact hν (projIcc a b hab t)
  obtain ⟨H, hH, _, hweak, _⟩ :=
    narrow_curve_fisher_joint_gradient hab τ U hU hZ ν g hg0 hmass hν hfinite
  let S : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p => (2 * w p.2 * Real.sqrt (f p)) • H p
  have hS : StronglyMeasurable S :=
    ((measurable_const.mul (hw.measurable.comp measurable_snd)).mul
      hrn.1.sqrt).stronglyMeasurable.smul hH
  have hFmeas := narrow_curve_fisher_aemeasurable hab τ U hU hZ ν g hg0 hmass hν
  have hFfinite := ae_lt_top' hFmeas hfinite.ne
  have hslice : ∀ᵐ t ∂τ,
      HasWeakGradientAlong (⊤ : Opens
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => ρ (t, z)) (fun z => S (t, z) - ρ (t, z) • z.2) ∧
      (∫⁻ z, (‖S (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) =
        velocityFisherInformation U hZ (g (projIcc a b hab t))
          (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) := by
    filter_upwards [hweak, hFfinite] with t ht hft
    have hroot_eq : (fun z => Real.sqrt (g (projIcc a b hab t) z)) =ᵐ[volume]
        fun z => Real.sqrt (f (t, z)) := by
      filter_upwards [hback.ae_le (hagree t)] with z hz
      exact congrArg Real.sqrt hz.symm
    have hweakf := ht.congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hroot_eq) EventuallyEq.rfl
    have hf0 : ∀ᵐ z ∂μ, 0 ≤ f (t, z) := Eventually.of_forall fun z => hrn.2.1 (t, z)
    have hfmass : (∫ z, f (t, z) ∂μ) = 1 := (hrn.2.2.1 t).2.1
    have hFagree : velocityFisherInformation U hZ (fun z => f (t, z)) hf0 hfmass =
        velocityFisherInformation U hZ (g (projIcc a b hab t))
          (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) :=
      velocityFisherInformation_congr_ae U hZ (fun z => f (t, z)) hf0 hfmass hU
        (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) (hagree t)
    have henergy : (4 : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) ≠ ⊤ := by
      rw [← velocityFisherInformation_eq_lintegral U hZ (fun z => f (t, z)) hf0 hfmass hweakf,
        hFagree]
      exact hft.ne
    have hscore := gibbs_weak_score_and_action U hU hZ hweakf hf0 hfmass henergy
    refine ⟨hscore.1, ?_⟩
    rw [← hFagree]
    exact (velocityFisherInformation_eq_score_action U hZ (fun z => f (t, z))
      hf0 hfmass hU hweakf).symm
  have hactionmeas : AEMeasurable
      (fun p => (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) (τ.prod volume) :=
    (hS.aestronglyMeasurable.nnNorm.aemeasurable.coe_nnreal_ennreal.pow_const 2).div
      hρmeas.aemeasurable.ennreal_ofReal
  have haction : (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
      ∫⁻ t, velocityFisherInformation U hZ (g (projIcc a b hab t))
        (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) ∂τ := by
    rw [lintegral_prod _ hactionmeas]
    exact lintegral_congr_ae (hslice.mono fun _ ht => ht.2)
  have hactionfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (S p) ∂τ.prod volume) ≠ ⊤ := by
    change (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) ≠ ⊤
    rw [haction]
    exact hfinite.ne
  refine ⟨S, hS,
    integrable_field_of_real_action hρint (Eventually.of_forall hρ0)
      hS.aestronglyMeasurable hactionfinite,
    memLp_inv_sqrt_smul_of_real_action hρmeas.aemeasurable (Eventually.of_forall hρ0)
      hS.aestronglyMeasurable hactionfinite, ?_, hslice.mono fun _ ht => ht.1, haction⟩
  intro p hp
  exact square_root_score_zero_of_density_zero (w p.2) (f p) (H p) hp


private theorem action_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- The literal ordinary current of a measurable control has exactly the
original occupation action. Joint integrability and normalized L2 follow
from that finite action and the normalized canonical density. -/
theorem narrow_gibbs_curve_joint_current
    {d m : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin m))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin m)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (A : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin m)) (hA : Measurable A)
    (hfinite : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2)
      ∂τ ⊗ₘ probabilityCurveKernel hab ν) < (⊤ : ℝ≥0∞)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))
    let κ := probabilityCurveKernel hab ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => w p.2 * f p
    let B : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin m) := fun p => ρ p • A p
    Measurable B ∧ Integrable B (τ.prod volume) ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • B p) 2 (τ.prod volume) ∧
      (∀ p, ρ p = 0 → B p = 0) ∧
      (∫⁻ p, (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
        ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂τ ⊗ₘ probabilityCurveKernel hab ν := by
  intro μ κ f w ρ B
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hab τ U hU hZ ν g
    hg0 hmass hν
  have hρmeas : Measurable ρ := hdensity.1
  have hρ0 : ∀ p, 0 ≤ ρ p := hdensity.2.1
  have hρint : Integrable ρ (τ.prod volume) := hdensity.2.2.2.2.1
  have hoccupation : τ ⊗ₘ κ =
      (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)) := hdensity.2.2.2.2.2
  have hB : Measurable B := hρmeas.smul hA
  have hAenergy : Measurable (fun p => ENNReal.ofReal (‖A p‖ ^ 2)) :=
    (hA.norm.pow_const 2).ennreal_ofReal
  have haction : (∫⁻ p, (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
      ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂τ ⊗ₘ κ := by
    calc
      _ = ∫⁻ p, ENNReal.ofReal (ρ p) * ENNReal.ofReal (‖A p‖ ^ 2) ∂τ.prod volume := by
        apply lintegral_congr
        intro p
        exact action_density_smul (ρ p) (A p) (hρ0 p)
      _ = _ := by
        rw [hoccupation]
        exact (lintegral_withDensity_eq_lintegral_mul _ hρmeas.ennreal_ofReal hAenergy).symm
  have hactionfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (B p) ∂τ.prod volume) ≠ ⊤ := by
    change (∫⁻ p, (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) ≠ ⊤
    rw [haction]
    exact hfinite.ne
  refine ⟨hB, integrable_field_of_real_action hρint (Eventually.of_forall hρ0)
      hB.aestronglyMeasurable hactionfinite,
    memLp_inv_sqrt_smul_of_real_action hρmeas.aemeasurable (Eventually.of_forall hρ0)
      hB.aestronglyMeasurable hactionfinite, ?_, haction⟩
  intro p hp
  change ρ p • A p = 0
  rw [hp, zero_smul]

end SpaceTimeHWI.Kinetic

end
