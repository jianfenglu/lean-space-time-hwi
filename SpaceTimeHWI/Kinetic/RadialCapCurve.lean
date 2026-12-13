/-
Actual capped probability curves and uniform radial-current control.
-/
module

public import SpaceTimeHWI.Kinetic.RadialCap
public import SpaceTimeHWI.Kinetic.CompactCurrentPushforward
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial localization of the actual weak continuity equation

The extra-coordinate cap pushes an actual narrow probability curve to an
actual compactly supported curve. Its drift is the conditional mean of the
cap differential applied to the original drift; both integrability and the
weak equation are derived. The compact containing set works in dimension zero.

Bounded linear radial observables commute with conditional averaging and
contract in absolute integral. Combined with the cap radial differential
identity, this gives one radial bound independent of the cap radius. The
source denominator (1+‖z‖)² is explicitly compared with 1+‖z‖²; original
global force integrability is never assumed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ContDiff ProbabilityTheory RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The actual radial cap gives compactly supported time marginals and a
constructed, globally integrable current satisfying the genuine weak equation. -/
theorem probabilityCurve_weakContinuityEquation_radialCap
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hB : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set H), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 2 ≤ s → χ s = 0) {R : ℝ} (hR : 0 < R) :
    let ν' : C(Icc a b, ProbabilityMeasure (WithLp 2 (H × ℝ))) :=
      ⟨fun t => (ν t).map (radialCap χ R),
        (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ R).continuous).comp ν.continuous⟩
    let B' := conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, radialCap χ R z.2))
      (fun z => fderiv ℝ (radialCap χ R) z.2 (B z))
    Measurable B' ∧ Integrable B' (occupationMeasure hab ν') ∧
      HasWeakContinuityEquation
        ⟨Ioo a b ×ˢ (univ : Set (WithLp 2 (H × ℝ))), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hab ν') B' ∧
      ∃ K : Set (WithLp 2 (H × ℝ)), IsCompact K ∧
        ∀ t : Icc a b, (ν' t : Measure (WithLp 2 (H × ℝ))) Kᶜ = 0 := by
  intro ν' B'
  obtain ⟨hm, hi, heq⟩ := probabilityCurve_weakContinuityEquation_compact_pushforward
    hab ν (contDiff_radialCap hχ R) (hasCompactSupport_radialCap_sub_const hχ0 hR)
    hB hJ hweak
  refine ⟨hm, hi, heq, ?_⟩
  obtain ⟨K, hK, hmem⟩ := exists_compact_radialCap_range (H := H) hχ hχ0 hR
  refine ⟨K, hK, ?_⟩
  intro t
  change ((ν t).map (radialCap χ R) : Measure (WithLp 2 (H × ℝ))) Kᶜ = 0
  rw [ProbabilityMeasure.map_apply' _ (contDiff_radialCap hχ R).continuous.measurable.aemeasurable
    hK.measurableSet.compl]
  have he : radialCap χ R ⁻¹' Kᶜ = (∅ : Set H) := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact hmem z
  rw [he, measure_empty]

section ConditionalRadial

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {η : Measure X} [IsFiniteMeasure η] {Φ : X → ℝ × H} {G : X → H}

/-- Conditional averaging decreases the genuine radial observable. Both
radial integrals are proved integrable from the capped current's L1 property. -/
theorem conditional_radial_integral_le (hΦ : Measurable Φ) (hG : Integrable G η) :
    Integrable (fun y => |⟪conditionalCurrent η Φ G y, y.2⟫| / (1 + ‖y.2‖ ^ 2)) (η.map Φ) ∧
      Integrable (fun x => |⟪G x, (Φ x).2⟫| / (1 + ‖(Φ x).2‖ ^ 2)) η ∧
      (∫ y, |⟪conditionalCurrent η Φ G y, y.2⟫| / (1 + ‖y.2‖ ^ 2) ∂η.map Φ) ≤
        ∫ x, |⟪G x, (Φ x).2⟫| / (1 + ‖(Φ x).2‖ ^ 2) ∂η := by
  let A : ℝ × H → H →L[ℝ] ℝ := fun y => (1 + ‖y.2‖ ^ 2)⁻¹ • innerSL ℝ y.2
  have hpos (y : ℝ × H) : 0 < 1 + ‖y.2‖ ^ 2 := by positivity
  have hA : Continuous A :=
    (((continuous_const.add (continuous_snd.norm.pow 2)).inv₀
      (fun y => (hpos y).ne')).smul ((innerSL ℝ).continuous.comp continuous_snd))
  have hAb (y : ℝ × H) : ‖A y‖ ≤ 1 := by
    change ‖(1 + ‖y.2‖ ^ 2)⁻¹ • innerSL ℝ y.2‖ ≤ 1
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hpos y)]
    rw [← div_eq_inv_mul, div_le_one (hpos y)]
    nlinarith [sq_nonneg (‖y.2‖ - (1 / 2 : ℝ))]
  have heq (y : ℝ × H) (v : H) : ‖A y v‖ = |⟪v, y.2⟫| / (1 + ‖y.2‖ ^ 2) := by
    change ‖(1 + ‖y.2‖ ^ 2)⁻¹ * ⟪y.2, v⟫‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hpos y), real_inner_comm y.2 v]
    ring
  have hout : Integrable (fun y => A y (conditionalCurrent η Φ G y)) (η.map Φ) :=
    (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left 1
      hA.aestronglyMeasurable (Eventually.of_forall hAb)
      (integrable_conditionalCurrent hΦ.aemeasurable hG)
  have hin : Integrable (fun x => A (Φ x) (G x)) η :=
    (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left 1
      (hA.stronglyMeasurable.comp_measurable hΦ).aestronglyMeasurable
      (Eventually.of_forall fun x => hAb (Φ x)) hG
  refine ⟨hout.norm.congr (Eventually.of_forall fun y => heq y _),
    hin.norm.congr (Eventually.of_forall fun x => heq (Φ x) _), ?_⟩
  calc
    _ = ∫ y, ‖A y (conditionalCurrent η Φ G y)‖ ∂η.map Φ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => (heq y _).symm
    _ ≤ ∫ x, ‖A (Φ x) (G x)‖ ∂η :=
      integral_norm_conditionalCurrent_pairing_le hΦ.aemeasurable hG hA.stronglyMeasurable hAb
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => heq (Φ x) _

end ConditionalRadial


/-- The source radial denominator implies integrability for the equivalent
squared-radius denominator, with a factor-two pointwise comparison. -/
theorem integrable_radial_squared_denominator {η : Measure (ℝ × H)}
    {B : ℝ × H → H} (hB : Measurable B)
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖) ^ 2) η) :
    Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) η := by
  have hm : Measurable (fun z : ℝ × H => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) :=
    (continuous_abs.measurable.comp (hB.inner measurable_snd)).div (measurable_const.add (measurable_snd.norm.pow_const 2))
  apply (hrad.const_mul 2).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp := mul_nonneg (abs_nonneg ⟪B z, z.2⟫) (sq_nonneg (‖z.2‖ - 1))
    nlinarith only [hp]

/-- The actual conditional cap current inherits a radial integral bound with
one constant independent of the radius. Only the original radial observable
and local full-current integrability are required. -/
theorem integral_radialCap_current_le
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (hχd0 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχd : ∀ s, |deriv χ s| ≤ C)
    {R : ℝ} (hR : 0 < R) :
    let ν' : C(Icc a b, ProbabilityMeasure (WithLp 2 (H × ℝ))) :=
      ⟨fun t => (ν t).map (radialCap χ R),
        (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ R).continuous).comp ν.continuous⟩
    let B' := conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, radialCap χ R z.2))
      (fun z => fderiv ℝ (radialCap χ R) z.2 (B z))
    Integrable (fun y => |⟪B' y, y.2⟫| / (1 + ‖y.2‖ ^ 2)) (occupationMeasure hab ν') ∧
      (∫ y, |⟪B' y, y.2⟫| / (1 + ‖y.2‖ ^ 2) ∂occupationMeasure hab ν') ≤
        (4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2) ∂occupationMeasure hab ν := by
  intro ν' B'
  let Φ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCap χ R z.2)
  let G : ℝ × H → WithLp 2 (H × ℝ) := fun z => fderiv ℝ (radialCap χ R) z.2 (B z)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk ((contDiff_radialCap hχ R).continuous.measurable.comp measurable_snd)
  have hi : Integrable G (occupationMeasure hab ν) :=
    integrable_compact_differential_current hab ν (contDiff_radialCap hχ R)
      (hasCompactSupport_fderiv_radialCap hχ0 hR) hJ
  have hmap : occupationMeasure hab ν' = (occupationMeasure hab ν).map Φ :=
    occupationMeasure_map hab ν (contDiff_radialCap hχ R).continuous
  rw [hmap]
  obtain ⟨hout, hin, hle⟩ := conditional_radial_integral_le hΦ hi
  refine ⟨hout, hle.trans ?_⟩
  calc
    _ ≤ ∫ z, (4 + 24 * C) * (|⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2))
        ∂occupationMeasure hab ν := by
      apply integral_mono hin (hrad.const_mul (4 + 24 * C))
      intro z
      exact radialCap_radial_bound hχ hχb hχ1 hχ0 hχd0 hC hχd hR z.2 (B z)
    _ = _ := integral_const_mul _ _


end SpaceTimeHWI.Kinetic
end
