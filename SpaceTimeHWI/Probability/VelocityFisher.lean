/-
Full extended velocity Fisher information on the actual Gibbs density domain.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradientEnergy
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import SpaceTimeHWI.Analysis.SquareScoreActionEquality
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Genuine extended velocity Fisher information

The actual density domain consists of real functions that are nonnegative
almost everywhere and have integral one under the Gibbs product law.
The value is four times the proved extended weak-gradient energy of the
square root, along the literal velocity inclusion. No representative is
chosen in the definition. Both absence of a weak derivative and existence
with infinite squared energy retain infinity.

The accessors prove actual square-root L2 membership, finite-energy witness
recovery, representative invariance on the standing smooth Gibbs domain,
equilibrium zero, the exact extended ordinary-score action, and agreement
with the classical velocity-gradient quotient for smooth positive densities.
The density domain and complete numeric definition received independent
review before promotion. This ordinary definition is not a frozen source
theorem or a claim that the paper's Fisher inequalities are proved.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Probability

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- The full source velocity Fisher information on its actual density
domain. The explicit a.e. nonnegativity and normalization proofs exclude
arbitrary real functions from the declared domain; they do not affect the
numeric value. The derivative is the genuine weak derivative along the
velocity inclusion under the actual Gibbs product reference measure. Both absence
of a derivative and existence with infinite squared energy give infinity. -/
@[expose] noncomputable def velocityFisherInformation (U : V → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) (g : P → ℝ)
    (_hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (_hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) : ℝ≥0∞ :=
  4 * weakGradientEnergy ((gibbsMeasure volume U hZ).prod (stdGaussian V))
    (by rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
        exact withDensity_absolutelyContinuous _ _)
    (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z))

/-- The density domain supplies the actual square-root L2 membership. -/
theorem memLp_sqrt_of_velocityFisher_domain (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) :
    MemLp (fun z => Real.sqrt (g z)) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have hi := integrable_of_integral_eq_one hmass
  apply (memLp_two_iff_integrable_sq hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
  exact hi.congr (hg0.mono fun z hz => (Real.sq_sqrt hz).symm)

/-- Every genuine weak representative computes the full extended value. -/
theorem velocityFisherInformation_eq_lintegral (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun z => Real.sqrt (g z)) G) :
    velocityFisherInformation U hZ g hg0 hmass =
      (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian V) := by
  unfold velocityFisherInformation
  rw [weakGradientEnergy_eq_lintegral _ _ hG]

/-- The no-weak-derivative branch is genuinely infinity. -/
theorem velocityFisherInformation_eq_top_of_not_exists (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hn : ¬ ∃ G : P → V, HasWeakGradientAlong (⊤ : Opens P)
      (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z)) G) :
    velocityFisherInformation U hZ g hg0 hmass = (⊤ : ℝ≥0∞) := by
  unfold velocityFisherInformation
  rw [weakGradientEnergy_eq_top_of_not_exists _ _ _ _ hn]
  simp

/-- Finiteness supplies a genuine actual weighted L2 weak gradient. -/
theorem velocityFisherInformation_lt_top_iff_exists_memLp (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) :
    velocityFisherInformation U hZ g hg0 hmass < (⊤ : ℝ≥0∞) ↔
      ∃ G : P → V, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => Real.sqrt (g z)) G ∧
        MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have hμ : (gibbsMeasure volume U hZ).prod (stdGaussian V) ≪ volume := by
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    exact withDensity_absolutelyContinuous _ _
  unfold velocityFisherInformation
  rw [← weakGradientEnergy_lt_top_iff_exists_memLp ((gibbsMeasure volume U hZ).prod (stdGaussian V)) hμ
    (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z))]
  constructor
  · intro h
    by_contra hn
    have heq := not_lt_top_iff.mp hn
    rw [heq] at h
    norm_num at h
  · intro h
    exact ENNReal.mul_lt_top (by norm_num) h

/-- Both the empty derivative domain and the genuine infinite-energy
branch are retained. -/
theorem velocityFisherInformation_eq_top_iff (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) :
    velocityFisherInformation U hZ g hg0 hmass = (⊤ : ℝ≥0∞) ↔
      (¬ ∃ G : P → V, HasWeakGradientAlong (⊤ : Opens P)
        (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z)) G) ∨
      ∃ G : P → V, HasWeakGradientAlong (⊤ : Opens P)
        (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z)) G ∧
        (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2)
          ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = (⊤ : ℝ≥0∞) := by
  have hμ : (gibbsMeasure volume U hZ).prod (stdGaussian V) ≪ volume := by
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    exact withDensity_absolutelyContinuous _ _
  unfold velocityFisherInformation
  rw [← weakGradientEnergy_eq_top_iff ((gibbsMeasure volume U hZ).prod (stdGaussian V)) hμ
    (ContinuousLinearMap.inr ℝ V V) (fun z => Real.sqrt (g z))]
  simp [ENNReal.mul_eq_top]

/-- Actual Gibbs-null changes of density do not change the genuine weak
velocity derivative domain or the full extended information. -/
theorem velocityFisherInformation_congr_ae (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) (hU : ContDiff ℝ ∞ U)
    {g' : P → ℝ}
    (hg0' : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g' z)
    (hmass' : (∫ z, g' z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (heq : g =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] g') :
    velocityFisherInformation U hZ g hg0 hmass =
      velocityFisherInformation U hZ g' hg0' hmass' := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq := gibbs_prod_stdGaussian_eq_withDensity (m := d) U hZ
  have hback : volume ≪ (gibbsMeasure volume U hZ).prod (stdGaussian V) := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  unfold velocityFisherInformation
  congr 1
  apply weakGradientEnergy_congr_ae
  have hvol : g =ᵐ[volume] g' := hback.ae_le heq
  filter_upwards [hvol] with z hz
  exact congrArg Real.sqrt hz

/-- The actual equilibrium density has zero information, including in
zero dimension. -/
theorem velocityFisherInformation_one (U : V → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    velocityFisherInformation U hZ (fun _ => 1)
      (Eventually.of_forall fun _ => zero_le_one) (by simp) = 0 := by
  simp only [velocityFisherInformation, Real.sqrt_one, weakGradientEnergy_const, mul_zero]

/-- The literal ordinary score action computes the full extended
information, including infinite values. Vacuum equality is discharged by
proved weak-gradient locality, not added to the density domain. -/
theorem velocityFisherInformation_eq_score_action (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1) (hU : ContDiff ℝ ∞ U)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun z => Real.sqrt (g z)) G) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    velocityFisherInformation U hZ g hg0 hmass =
      ∫⁻ z, (‖(2 * w z * Real.sqrt (g z)) • G z‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (w z * g z) := by
  intro w
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ (gibbsMeasure volume U hZ).prod (stdGaussian V) := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have he := hG.lintegral_real_action_sqrt_eq_energy hw.measurable.aemeasurable
    (Eventually.of_forall fun z => (hw0 z).le) (hback.ae_le hg0)
  unfold velocityFisherInformation
  simpa only [← hμeq] using he.symm


/-- For a genuinely smooth strictly positive density, the literal weak
square-root definition agrees with the classical velocity-gradient quotient.
Neither a classical-to-weak identity nor finite Fisher information is an
input. The displayed equality holds in the full extended range. -/
theorem velocityFisherInformation_eq_classical_quotient (U : V → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : P → ℝ)
    (hg0 : ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g z)
    (hmass : (∫ z, g z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ z, 0 < g z) :
    velocityFisherInformation U hZ g hg0 hmass =
      ∫⁻ z, (‖gradient (fun v : V => g (z.1, v)) z.2‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g z) ∂(gibbsMeasure volume U hZ).prod (stdGaussian V) := by
  let L := ContinuousLinearMap.inr ℝ V V
  let D : P → V := fun z => (InnerProductSpace.toDual ℝ V).symm
    ((fderiv ℝ g z).comp L)
  let G : P → V := fun z => (1 / (2 * Real.sqrt (g z))) • D z
  have hD : Continuous D := (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    ((hg.continuous_fderiv (by simp)).clm_comp_const L)
  have hcoef : Continuous (fun z => (1 / (2 * Real.sqrt (g z)) : ℝ)) :=
    continuous_const.div (continuous_const.mul hg.continuous.sqrt)
      (fun z => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos z)).ne')
  have hG : Continuous G := hcoef.smul hD
  have hroot : ContDiff ℝ ∞ (fun z => Real.sqrt (g z)) :=
    hg.sqrt (fun z => (hpos z).ne')
  have hweak : HasWeakGradientAlong (⊤ : Opens P) L (fun z => Real.sqrt (g z)) G := by
    apply hasWeakGradientAlong_of_contDiff (hroot.of_le (by simp)) hG
    intro z v
    rw [fderiv_sqrt (hg.differentiable (by simp) z) (hpos z).ne']
    simp only [smul_apply, G, inner_smul_left, conj_trivial]
    congr 1
    simp only [D, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hDgrad (z : P) : D z = gradient (fun v : V => g (z.1, v)) z.2 := by
    have hslice : HasFDerivAt (fun v : V => g (z.1, v))
        ((fderiv ℝ g z).comp L) z.2 := by
      simpa only [Function.comp_def] using
        (hg.differentiable (by simp) z).hasFDerivAt.comp z.2
          (hasFDerivAt_prodMk_right z.1 z.2)
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hslice.fderiv]
    exact InnerProductSpace.toDual_symm_apply
  have hscore (z : P) : (2 * 1 * Real.sqrt (g z)) • G z = D z := by
    change (2 * 1 * Real.sqrt (g z)) • ((1 / (2 * Real.sqrt (g z))) • D z) = D z
    rw [smul_smul]
    have hs : Real.sqrt (g z) ≠ 0 := (Real.sqrt_pos.mpr (hpos z)).ne'
    have hc : (2 * 1 * Real.sqrt (g z)) * (1 / (2 * Real.sqrt (g z))) = 1 := by
      field_simp
    rw [hc, one_smul]
  rw [velocityFisherInformation_eq_lintegral U hZ g hg0 hmass hweak,
    ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards with z
  have hp := real_action_square_eq (1 : ℝ) (Real.sqrt (g z)) (G z) zero_le_one
    (fun hz => ((Real.sqrt_pos.mpr (hpos z)).ne' hz).elim)
  rw [hscore z, one_mul, Real.sq_sqrt (hpos z).le, mul_one] at hp
  calc
    _ = ENNReal.ofReal (4 * ‖G z‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    _ = (‖D z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g z) := hp.symm
    _ = _ := by rw [hDgrad z]

end SpaceTimeHWI.Probability

end
