/-
The literal measurable source current and its ordinary Lebesgue action.
-/
module

public import SpaceTimeHWI.Kinetic.GibbsJointFields
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From the paper's current W to the literal ordinary current F

The source supplies a measurable velocity current and the iterated extended
action relative to the original density at each time. Every original density
slice agrees with the canonical joint RN density, so the actual action
transfers without assuming joint measurability of the original density family.
Multiplication by the strictly positive literal Gibbs weight produces the
ordinary current `F = w W` and preserves its full extended quadratic action.

The finite source action then gives genuine product L1 membership of F,
product L2 membership after normalization, and the almost-everywhere vacuum
value. No chosen velocity control or current-density factorization is an input.
This ordinary source bridge does not assume or assert the kinetic PDE or any
of the numbered approximation conclusions.
-/

public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

private theorem action_positive_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w r : ℝ) (B : E) (hw : 0 < w) :
    (‖w • B‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (w * r) =
      ENNReal.ofReal w * ((‖B‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal r) := by
  have hs (A : E) : ENNReal.ofReal (‖A‖ ^ 2) = (‖A‖₊ : ℝ≥0∞) ^ 2 := by
    change ENNReal.ofReal ((‖A‖₊ : ℝ) ^ 2) = _
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]
  have hnum : (‖w • B‖₊ : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal w * (ENNReal.ofReal w * (‖B‖₊ : ℝ≥0∞) ^ 2) := by
    rw [← hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.le, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg w), ENNReal.ofReal_pow hw.le 2, hs, pow_two,
      mul_assoc]
  rw [hnum, ENNReal.ofReal_mul hw.le,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top,
    mul_div_assoc]

/-- The literal source current W, with its original iterated extended action,
supplies the actual ordinary current F = w W. Canonical slice agreement
transfers the action without any joint-measurability premise on original g.
The normalized product L2, ordinary product L1, and a.e. vacuum value follow. -/
theorem narrow_gibbs_curve_ordinary_current_of_source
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
    (W : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin m)) (hW : Measurable W)
    (hfinite : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc a b hab t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m))) ∂τ) < (⊤ : ℝ≥0∞)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))
    let κ := probabilityCurveKernel hab ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p => w p.2 * f p
    let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin m) := fun p => w p.2 • W p
    Measurable F ∧ Integrable F (τ.prod volume) ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • F p) 2 (τ.prod volume) ∧
      (∀ᵐ p ∂τ.prod volume, ρ p = 0 → F p = 0) ∧
      (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
        ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc a b hab t) z)
          ∂μ ∂τ := by
  intro μ κ f w ρ F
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
  have hprod : τ.prod μ = (τ.prod volume).withDensity
      (fun p => ENNReal.ofReal (w p.2)) := by
    rw [hμeq, prod_withDensity_right hw.measurable.ennreal_ofReal]
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc a b hab t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc a b hab t))).aemeasurable
      (hg0 (projIcc a b hab t))
    exact hν (projIcc a b hab t)
  let q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞ :=
    fun p => (‖W p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)
  have hq (η : Measure (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) :
      AEMeasurable q η :=
    (hW.aestronglyMeasurable.nnNorm.aemeasurable.coe_nnreal_ennreal.pow_const 2).div
      hrn.1.aemeasurable.ennreal_ofReal
  have hsourceaction : (∫⁻ p, q p ∂τ.prod μ) =
      ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc a b hab t) z)
        ∂μ ∂τ := by
    rw [lintegral_prod _ (hq _)]
    apply lintegral_congr
    intro t
    apply lintegral_congr_ae
    filter_upwards [hagree t] with z hz
    change (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) = _
    rw [hz]
  have haction : (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) =
      ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc a b hab t) z)
        ∂μ ∂τ := by
    calc
      _ = ∫⁻ p, ENNReal.ofReal (w p.2) * q p ∂τ.prod volume := by
        apply lintegral_congr
        intro p
        exact action_positive_weight (w p.2) (f p) (W p) (hw0 p.2)
      _ = ∫⁻ p, q p ∂τ.prod μ := by
        rw [hprod]
        exact (lintegral_withDensity_eq_lintegral_mul₀
          (hw.measurable.comp measurable_snd).aemeasurable.ennreal_ofReal (hq _)).symm
      _ = _ := hsourceaction
  have hF : Measurable F := (hw.measurable.comp measurable_snd).smul hW
  have hactionfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (F p) ∂τ.prod volume) ≠ ⊤ := by
    change (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) ≠ ⊤
    rw [haction]
    exact hfinite.ne
  refine ⟨hF, integrable_field_of_real_action hρint (Eventually.of_forall hρ0)
      hF.aestronglyMeasurable hactionfinite,
    memLp_inv_sqrt_smul_of_real_action hρmeas.aemeasurable (Eventually.of_forall hρ0)
      hF.aestronglyMeasurable hactionfinite, ?_, haction⟩
  filter_upwards [ae_zero_of_lintegral_quadraticAction_ne_top
    hρmeas.aemeasurable.real_toNNReal hF.aestronglyMeasurable hactionfinite] with p hp
  intro hz
  apply hp
  simp only [hz, Real.toNNReal_zero]

end SpaceTimeHWI.Kinetic

end
