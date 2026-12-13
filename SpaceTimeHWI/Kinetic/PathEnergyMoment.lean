/-
Expected supremum moments of actual controlled continuous characteristics.
-/
module

public import SpaceTimeHWI.Kinetic.EnergyTrajectories
public import SpaceTimeHWI.Transport.PathAction
public import SpaceTimeHWI.Transport.PathLawContinuity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the characteristic energy estimate

An actual probability law on continuous physical phase paths is the input.
Finite control action of its actual marginals gives pathwise L2 control, so
the deterministic energy estimate yields the squared supremum moment. No
superposition-law existence or characteristic support is asserted here.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Phase" => WithLp 2 (H × H)

/-- The continuous-path supremum norm is controlled by the actual initial
energy and integrated squared control. The phase norm is the Hilbert product
norm, so it uses the physical sum of position and velocity squares. -/
theorem norm_sq_continuous_characteristic_le {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (Z : C(Icc a b, Phase)) {A : ℝ → H}
    (hZ : AbsolutelyContinuousOnInterval (fun t => (Z (projIcc a b hab t)).ofLp) a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s => (Z (projIcc a b hab s)).ofLp)
        ((Z (projIcc a b hab t)).ofLp.2,
          -gradient U (Z (projIcc a b hab t)).ofLp.1 + A t) t)
    (hA : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume a b) :
    ‖Z‖ ^ 2 ≤ 2 * Real.exp ((2 * c + 1) * (b - a)) *
      (U (Z ⟨a, le_rfl, hab⟩).ofLp.1 + c * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.1‖ ^ 2 + C₀ +
        (1 / 2 : ℝ) * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.2‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2) := by
  let R := 2 * Real.exp ((2 * c + 1) * (b - a)) *
      (U (Z ⟨a, le_rfl, hab⟩).ofLp.1 + c * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.1‖ ^ 2 + C₀ +
        (1 / 2 : ℝ) * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.2‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in a..b, ‖A s‖ ^ 2)
  have hinit : 0 ≤ U (Z ⟨a, le_rfl, hab⟩).ofLp.1 +
      c * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.1‖ ^ 2 + C₀ +
      (1 / 2 : ℝ) * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.2‖ ^ 2 :=
    (by positivity : 0 ≤ 1 + ‖(Z ⟨a, le_rfl, hab⟩).ofLp.1‖ ^ 2 +
      (1 / 2 : ℝ) * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.2‖ ^ 2).trans
        (hE (Z ⟨a, le_rfl, hab⟩).ofLp)
  have htotal : 0 ≤ ∫ s in a..b, ‖A s‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun s => sq_nonneg ‖A s‖)
  have hR : 0 ≤ R := mul_nonneg
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (add_nonneg hinit (mul_nonneg (by norm_num) htotal))
  have hpoint (t : Icc a b) : ‖Z t‖ ^ 2 ≤ R := by
    have h := phase_sq_curve_uniform_bound hU hc C₀ hE hZ hODE hA t t.2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa only [R, projIcc_val, projIcc_left, WithLp.ofLp_fst, WithLp.ofLp_snd] using h
  have hnorm : ‖Z‖ ≤ Real.sqrt R := (ContinuousMap.norm_le Z (Real.sqrt_nonneg R)).2
    (fun t => Real.le_sqrt_of_sq_le (hpoint t))
  exact (Real.le_sqrt (norm_nonneg Z) hR).1 hnorm

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace (WithLp 2 (H × H))] [BorelSpace (WithLp 2 (H × H))]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Tonelli for actual closed-interval paths, using clamping solely to
evaluate the real-time control. Its time measure is exactly restricted
Lebesgue measure, and its state laws are actual evaluation pushforwards. -/
theorem lintegral_control_clamped_path_eq {a b : ℝ} (hab : a ≤ b)
    (P : ProbabilityMeasure C(Icc a b, Phase)) {A : ℝ × Phase → H} (hA : Measurable A) :
    (∫⁻ Z : C(Icc a b, Phase), (∫⁻ t in Icc a b,
      ‖A (t, Z (projIcc a b hab t))‖ₑ ^ 2) ∂(P : Measure C(Icc a b, Phase))) =
      ∫⁻ t in Icc a b, ∫⁻ z, ‖A (t, z)‖ₑ ^ 2
        ∂(P.map (fun Z : C(Icc a b, Phase) => Z (projIcc a b hab t)) : Measure Phase) := by
  have hobs : Measurable (fun p : C(Icc a b, Phase) × ℝ =>
      ‖A (p.2, p.1 (projIcc a b hab p.2))‖ₑ ^ 2) := by
    have he : Continuous (fun p : C(Icc a b, Phase) × ℝ => p.1 (projIcc a b hab p.2)) := by
      fun_prop
    exact ((hA.comp (measurable_snd.prodMk he.measurable)).eNorm).pow_const 2
  rw [lintegral_lintegral_swap hobs.aemeasurable]
  apply lintegral_congr
  intro t
  rw [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun z : Phase => ‖A (t, z)‖ₑ ^ 2) := by fun_prop
  exact (lintegral_map hm (ContinuousMap.measurable_eval (projIcc a b hab t))).symm

/-- Finite marginal control action and actual characteristic support give
the quantitative extended supremum-moment bound. The initial energy integral
may still be infinite in this inequality; no real conversion erases it. -/
theorem lintegral_path_norm_sq_le_of_characteristics {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (P : ProbabilityMeasure C(Icc a b, Phase))
    {A : ℝ × Phase → H} (hA : Measurable A)
    (hfinite : (∫⁻ t in Icc a b, ∫⁻ z, ‖A (t, z)‖ₑ ^ 2
      ∂(P.map (fun Z : C(Icc a b, Phase) => Z (projIcc a b hab t)) : Measure Phase)) ≠ ⊤)
    (hchar : ∀ᵐ Z : C(Icc a b, Phase) ∂(P : Measure C(Icc a b, Phase)),
      AbsolutelyContinuousOnInterval (fun t => (Z (projIcc a b hab t)).ofLp) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => (Z (projIcc a b hab s)).ofLp)
          ((Z (projIcc a b hab t)).ofLp.2,
            -gradient U (Z (projIcc a b hab t)).ofLp.1 +
              A (t, Z (projIcc a b hab t))) t) :
    (∫⁻ Z : C(Icc a b, Phase), ‖Z‖ₑ ^ 2 ∂(P : Measure C(Icc a b, Phase))) ≤
      ENNReal.ofReal (2 * Real.exp ((2 * c + 1) * (b - a))) *
        ((∫⁻ z : Phase, ENNReal.ofReal
          (U z.ofLp.1 + c * ‖z.ofLp.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2)
          ∂(P.map (fun Z : C(Icc a b, Phase) => Z ⟨a, le_rfl, hab⟩) : Measure Phase)) +
        ENNReal.ofReal (1 / 2 : ℝ) *
          ∫⁻ t in Icc a b, ∫⁻ z, ‖A (t, z)‖ₑ ^ 2
            ∂(P.map (fun Z : C(Icc a b, Phase) => Z (projIcc a b hab t)) : Measure Phase)) := by
  let E (z : Phase) := U z.ofLp.1 + c * ‖z.ofLp.1‖ ^ 2 + C₀ +
    (1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2
  let K := 2 * Real.exp ((2 * c + 1) * (b - a))
  let J (Z : C(Icc a b, Phase)) := ∫⁻ t in Icc a b,
    ‖A (t, Z (projIcc a b hab t))‖ₑ ^ 2
  have hEmeas : Measurable E := by
    have hUc := hU.continuous
    fun_prop
  have hobs : Measurable (fun p : C(Icc a b, Phase) × ℝ =>
      ‖A (p.2, p.1 (projIcc a b hab p.2))‖ₑ ^ 2) := by
    have he : Continuous (fun p : C(Icc a b, Phase) × ℝ => p.1 (projIcc a b hab p.2)) := by
      fun_prop
    exact ((hA.comp (measurable_snd.prodMk he.measurable)).eNorm).pow_const 2
  have hJ : Measurable J := hobs.lintegral_prod_right
  have hJfinite : (∫⁻ Z, J Z ∂(P : Measure C(Icc a b, Phase))) ≠ ⊤ := by
    rwa [lintegral_control_clamped_path_eq hab P hA]
  have hbound : ∀ᵐ Z : C(Icc a b, Phase) ∂(P : Measure C(Icc a b, Phase)),
      ‖Z‖ₑ ^ 2 ≤ ENNReal.ofReal K *
        (ENNReal.ofReal (E (Z ⟨a, le_rfl, hab⟩)) + ENNReal.ofReal (1 / 2 : ℝ) * J Z) := by
    filter_upwards [hchar, ae_lt_top hJ hJfinite] with Z hZ hJZ
    have hm : Measurable (fun t => A (t, Z (projIcc a b hab t))) :=
      hA.comp (measurable_id.prodMk (Z.continuous.comp continuous_projIcc).measurable)
    have hLp : MemLp (fun t => A (t, Z (projIcc a b hab t))) 2
        (volume.restrict (Icc a b)) := by
      apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by norm_num) (by norm_num) hm.aestronglyMeasurable).2
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hJZ
    have hint : Integrable (fun t => ‖A (t, Z (projIcc a b hab t))‖ ^ 2)
        (volume.restrict (Icc a b)) := hLp.norm.integrable_sq
    have hinterval : IntervalIntegrable (fun t => ‖A (t, Z (projIcc a b hab t))‖ ^ 2)
        volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hint
    have hb := norm_sq_continuous_characteristic_le hU hc C₀ hE hab Z hZ.1 hZ.2 hinterval
    have hepos : 0 ≤ E (Z ⟨a, le_rfl, hab⟩) :=
      (by positivity : 0 ≤ 1 + ‖(Z ⟨a, le_rfl, hab⟩).ofLp.1‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(Z ⟨a, le_rfl, hab⟩).ofLp.2‖ ^ 2).trans
          (hE (Z ⟨a, le_rfl, hab⟩).ofLp)
    have hipos : 0 ≤ ∫ t in a..b, ‖A (t, Z (projIcc a b hab t))‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hab (fun t => sq_nonneg _)
    have hi : ENNReal.ofReal (∫ t in a..b, ‖A (t, Z (projIcc a b hab t))‖ ^ 2) = J Z := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun t => sq_nonneg _))]
      simp only [J, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hb' := ENNReal.ofReal_le_ofReal hb
    change ENNReal.ofReal (‖Z‖ ^ 2) ≤ ENNReal.ofReal
      (K * (E (Z ⟨a, le_rfl, hab⟩) + (1 / 2 : ℝ) *
        ∫ t in a..b, ‖A (t, Z (projIcc a b hab t))‖ ^ 2)) at hb'
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (show 0 ≤ K by dsimp [K]; positivity),
      ENNReal.ofReal_add hepos (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hipos),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num), hi] using hb'
  have hinit : (∫⁻ Z : C(Icc a b, Phase), ENNReal.ofReal (E (Z ⟨a, le_rfl, hab⟩))
      ∂(P : Measure C(Icc a b, Phase))) =
      ∫⁻ z : Phase, ENNReal.ofReal (E z)
        ∂(P.map (fun Z : C(Icc a b, Phase) => Z ⟨a, le_rfl, hab⟩) : Measure Phase) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hEmeas.ennreal_ofReal
      (ContinuousMap.measurable_eval (⟨a, le_rfl, hab⟩ : Icc a b))).symm
  have hEinit : Measurable (fun Z : C(Icc a b, Phase) =>
      ENNReal.ofReal (E (Z ⟨a, le_rfl, hab⟩))) :=
    hEmeas.ennreal_ofReal.comp (ContinuousMap.measurable_eval (⟨a, le_rfl, hab⟩ : Icc a b))
  calc
    (∫⁻ Z : C(Icc a b, Phase), ‖Z‖ₑ ^ 2 ∂(P : Measure C(Icc a b, Phase))) ≤
        ∫⁻ Z, ENNReal.ofReal K *
          (ENNReal.ofReal (E (Z ⟨a, le_rfl, hab⟩)) + ENNReal.ofReal (1 / 2 : ℝ) * J Z)
          ∂(P : Measure C(Icc a b, Phase)) := lintegral_mono_ae hbound
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hEinit,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinit,
        lintegral_control_clamped_path_eq hab P hA]

/-- Finite initial modified energy and finite actual control action yield
a finite squared supremum radius for the same continuous-path law. This is
the precise input required by the evaluation-law continuity providers. -/
theorem lintegral_path_norm_sq_ne_top_of_characteristics {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (P : ProbabilityMeasure C(Icc a b, Phase))
    {A : ℝ × Phase → H} (hA : Measurable A)
    (hfinite : (∫⁻ t in Icc a b, ∫⁻ z, ‖A (t, z)‖ₑ ^ 2
      ∂(P.map (fun Z : C(Icc a b, Phase) => Z (projIcc a b hab t)) : Measure Phase)) ≠ ⊤)
    (hchar : ∀ᵐ Z : C(Icc a b, Phase) ∂(P : Measure C(Icc a b, Phase)),
      AbsolutelyContinuousOnInterval (fun t => (Z (projIcc a b hab t)).ofLp) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => (Z (projIcc a b hab s)).ofLp)
          ((Z (projIcc a b hab t)).ofLp.2,
            -gradient U (Z (projIcc a b hab t)).ofLp.1 +
              A (t, Z (projIcc a b hab t))) t)
    (hinit : (∫⁻ z : Phase, ENNReal.ofReal
      (U z.ofLp.1 + c * ‖z.ofLp.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2)
      ∂(P.map (fun Z : C(Icc a b, Phase) => Z ⟨a, le_rfl, hab⟩) : Measure Phase)) ≠ ⊤) :
    (∫⁻ Z : C(Icc a b, Phase), ‖Z‖ₑ ^ 2 ∂(P : Measure C(Icc a b, Phase))) ≠ ⊤ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hinit, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite⟩))
  exact lintegral_path_norm_sq_le_of_characteristics hU hc C₀ hE hab P hA hfinite hchar

end SpaceTimeHWI.Kinetic

end
