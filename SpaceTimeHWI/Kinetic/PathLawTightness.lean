/-
Tightness of actual controlled path laws from energy and action bounds.
-/
module

public import SpaceTimeHWI.Analysis.PathCompactness
public import SpaceTimeHWI.Kinetic.PathEnergyMoment
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compactness estimates for actual controlled trajectories

These ordinary providers derive a common path modulus from the actual
absolutely continuous ODE and quadratic action. They concern laws already
constructed in an approximation argument; no rough superposition or
regularized-curve preservation is asserted.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Topology

namespace SpaceTimeHWI.Kinetic

section GeneralCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem intervalIntegral_eq_sub_of_ac_ae_hasDerivAt
    {Z D : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hD : IntervalIntegrable D volume a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t) :
    (∫ t in a..b, D t) = Z b - Z a := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  rw [← ℓ.intervalIntegral_comp_comm hD, map_sub]
  have hscalar : AbsolutelyContinuousOnInterval (ℓ ∘ Z) a b :=
    ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval hZ
  have hderiv : deriv (ℓ ∘ Z) =ᵐ[volume.restrict (uIoc a b)] (fun t => ℓ (D t)) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hODE]
      with t ht
    exact (ℓ.hasFDerivAt.comp_hasDerivAt t ht).deriv
  exact (intervalIntegral.integral_congr_ae_restrict hderiv).symm.trans
    hscalar.integral_deriv_eq_sub

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_norm_le_sqrt_sq_mul_sqrt_length
    {D : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hD : MemLp D 2 (volume.restrict (Icc s t))) :
    (∫ r in Icc s t, ‖D r‖) ≤
      Real.sqrt (∫ r in Icc s t, ‖D r‖ ^ 2) * Real.sqrt (t - s) := by
  have hnorm : MemLp (fun r => ‖D r‖) (ENNReal.ofReal 2)
      (volume.restrict (Icc s t)) := by simpa using hD.norm
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict (Icc s t)) := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun r => norm_nonneg (D r)))
    (Eventually.of_forall (fun _ => zero_le_one)) hnorm hone
  simp only [mul_one, Real.rpow_two, one_pow] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hmass : (∫ r in Icc s t, (1 : ℝ)) = t - s := by
    calc
      (∫ r in Icc s t, (1 : ℝ)) = ∫ r in s..t, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
      _ = t - s := by simp
  rwa [hmass] at h

/-- An actual absolutely continuous curve with the stated a.e. derivative
and finite quadratic derivative action has its precise common square-root
modulus on every pair of interval points, including the endpoints. -/
theorem dist_le_sqrt_l2_action_mul_sqrt
    {Z D : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hD : MemLp D 2 (volume.restrict (Icc a b)))
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (Z s) (Z t) ≤ Real.sqrt (∫ r in Icc a b, ‖D r‖ ^ 2) * Real.sqrt (dist s t) := by
  have hordered (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) : dist (Z s) (Z t) ≤
        Real.sqrt (∫ r in Icc a b, ‖D r‖ ^ 2) * Real.sqrt (dist s t) := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hDsub := hD.mono_measure (Measure.restrict_mono_set volume hsub)
    have hDi : IntervalIntegrable D volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hDsub.integrable (by norm_num))
    have hZsub : AbsolutelyContinuousOnInterval Z s t :=
      hZ.mono (by simpa only [uIcc_of_le hab, uIcc_of_le hst] using hsub)
    have hFTC := intervalIntegral_eq_sub_of_ac_ae_hasDerivAt hst hZsub hDi
      (ae_restrict_of_ae_restrict_of_subset hsub hODE)
    have hsq : (∫ r in Icc s t, ‖D r‖ ^ 2) ≤ ∫ r in Icc a b, ‖D r‖ ^ 2 :=
      integral_mono_measure (Measure.restrict_mono_set volume hsub)
        (Eventually.of_forall (fun r => sq_nonneg ‖D r‖)) hD.norm.integrable_sq
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      dist (Z s) (Z t) = ‖∫ r in s..t, D r‖ := by
        rw [dist_comm, dist_eq_norm, hFTC]
      _ ≤ ∫ r in s..t, ‖D r‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ = ∫ r in Icc s t, ‖D r‖ := by
        rw [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
      _ ≤ Real.sqrt (∫ r in Icc s t, ‖D r‖ ^ 2) * Real.sqrt (t - s) :=
        integral_norm_le_sqrt_sq_mul_sqrt_length hst hDsub
      _ ≤ Real.sqrt (∫ r in Icc a b, ‖D r‖ ^ 2) * Real.sqrt (t - s) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · simpa only [dist_comm] using hordered t ht s hs hts

end GeneralCurves

section ControlledPaths

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

local notation "Phase" => WithLp 2 (H × H)

/-- Fixed radius and quadratic control-action bounds give a common modulus
for actual controlled Hamiltonian paths. The force bound is derived on the
compact spatial ball from C1 regularity, with no global force estimate. -/
theorem exists_common_modulus_controlled_paths {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {a b : ℝ} (hab : a ≤ b) {R : ℝ} (hR : 0 ≤ R) (Q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (γ : C(Icc a b, Phase)) (A : ℝ → H),
      (∀ t, ‖γ t‖ ≤ R) →
      MemLp A 2 (volume.restrict (Icc a b)) →
      (∫ t in Icc a b, ‖A t‖ ^ 2) ≤ Q →
      AbsolutelyContinuousOnInterval (fun t => (γ (projIcc a b hab t)).ofLp) a b →
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => (γ (projIcc a b hab s)).ofLp)
          ((γ (projIcc a b hab t)).ofLp.2,
            -gradient U (γ (projIcc a b hab t)).ofLp.1 + A t) t) →
      ∀ s t : Icc a b, dist (γ s) (γ t) ≤ K * Real.sqrt (dist s t) := by
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hU.continuous_fderiv one_ne_zero)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : H) R).exists_bound_of_continuousOn
    hgrad.continuousOn
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hforce (x : H) (hx : ‖x‖ ≤ R) : ‖gradient U x‖ ≤ C :=
    (hC₀ x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_right _ _)
  let L : (H × H) →L[ℝ] Phase :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  let B := 2 * (R + C) ^ 2 * (b - a) + 2 * Q
  refine ⟨‖L‖ * Real.sqrt B, mul_nonneg L.opNorm_nonneg (Real.sqrt_nonneg _), ?_⟩
  intro γ A hγ hA hAQ hAC hODE
  let Z : ℝ → H × H := fun t => (γ (projIcc a b hab t)).ofLp
  let D : ℝ → H × H := fun t => ((Z t).2, -gradient U (Z t).1 + A t)
  have hZcont : Continuous Z :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous.comp
      (γ.continuous.comp continuous_projIcc)
  have hDmeas : AEStronglyMeasurable D (volume.restrict (Icc a b)) :=
    hZcont.snd.aestronglyMeasurable.prodMk
      ((hgrad.comp hZcont.fst).neg.aestronglyMeasurable.add hA.aestronglyMeasurable)
  have hDnorm (t : ℝ) : ‖D t‖ ≤ R + C + ‖A t‖ := by
    have hx : ‖(Z t).1‖ ≤ R :=
      (WithLp.norm_fst_le H (γ (projIcc a b hab t))).trans (hγ _)
    have hv : ‖(Z t).2‖ ≤ R :=
      (WithLp.norm_snd_le H (γ (projIcc a b hab t))).trans (hγ _)
    change max ‖(Z t).2‖ ‖-gradient U (Z t).1 + A t‖ ≤ _
    apply max_le
    · linarith [norm_nonneg (A t)]
    · calc
        ‖-gradient U (Z t).1 + A t‖ ≤ ‖gradient U (Z t).1‖ + ‖A t‖ := by
          simpa only [norm_neg] using norm_add_le (-gradient U (Z t).1) (A t)
        _ ≤ C + ‖A t‖ := add_le_add (hforce _ hx) le_rfl
        _ ≤ R + C + ‖A t‖ := by linarith
  have hmajor : MemLp (fun t => R + C + ‖A t‖) 2 (volume.restrict (Icc a b)) := by
    simpa only [Pi.add_def] using (memLp_const (R + C)).add hA.norm
  have hD : MemLp D 2 (volume.restrict (Icc a b)) :=
    hmajor.mono' hDmeas (Eventually.of_forall hDnorm)
  have hDsq (t : ℝ) : ‖D t‖ ^ 2 ≤ 2 * (R + C) ^ 2 + 2 * ‖A t‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (D t))
      (by positivity : 0 ≤ R + C + ‖A t‖)).2 (hDnorm t)
    nlinarith [sq_nonneg (R + C - ‖A t‖)]
  have htotal : (∫ t in Icc a b, ‖D t‖ ^ 2) ≤ B := by
    calc
      (∫ t in Icc a b, ‖D t‖ ^ 2) ≤
          ∫ t in Icc a b, 2 * (R + C) ^ 2 + 2 * ‖A t‖ ^ 2 :=
        integral_mono hD.norm.integrable_sq
          ((integrable_const _).add (hA.norm.integrable_sq.const_mul 2)) hDsq
      _ = 2 * (R + C) ^ 2 * (b - a) + 2 * ∫ t in Icc a b, ‖A t‖ ^ 2 := by
        rw [integral_add (integrable_const _) (hA.norm.integrable_sq.const_mul 2),
          integral_const_mul 2 (fun t : ℝ => ‖A t‖ ^ 2)]
        simp only [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul,
          mul_comm]
      _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left hAQ (by norm_num : (0 : ℝ) ≤ 2))
  have hmod := dist_le_sqrt_l2_action_mul_sqrt hab hAC hD hODE
  have hLZ (s : Icc a b) : L (Z s) = γ s := by
    change WithLp.toLp 2 ((γ (projIcc a b hab s)).ofLp) = γ s
    simp only [projIcc_val, WithLp.toLp_ofLp]
  intro s t
  calc
    dist (γ s) (γ t) = dist (L (Z s)) (L (Z t)) := by rw [hLZ, hLZ]
    _ ≤ ‖L‖ * dist (Z s) (Z t) := L.lipschitzWith.dist_le_mul _ _
    _ ≤ ‖L‖ * (Real.sqrt B * Real.sqrt (dist s t)) := by
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      exact (hmod s s.property t t.property).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htotal) (Real.sqrt_nonneg _))
    _ = (‖L‖ * Real.sqrt B) * Real.sqrt (dist s t) := (mul_assoc _ _ _).symm

variable [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (WithLp 2 (H × H))] [BorelSpace (WithLp 2 (H × H))]

/-- Actual controlled path laws with uniform finite squared supremum and
marginal-action bounds form a tight family. The compact sublevels and
their common modulus are derived from the actual pathwise equation. -/
theorem isTightMeasureSet_controlled_path_laws_of_sup_action
    {ι : Type*} {U : H → ℝ} (hU : ContDiff ℝ 1 U)
    {a b : ℝ} (hab : a ≤ b) (P : ι → ProbabilityMeasure C(Icc a b, Phase))
    {A : ι → ℝ × Phase → H} (hA : ∀ i, Measurable (A i))
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hsup : ∀ i, (∫⁻ γ, ‖γ‖ₑ ^ 2 ∂(P i : Measure C(Icc a b, Phase))) ≤ M)
    (haction : ∀ i, (∫⁻ t in Icc a b, ∫⁻ z, ‖A i (t, z)‖ₑ ^ 2
      ∂((P i).map (fun γ : C(Icc a b, Phase) => γ (projIcc a b hab t)) : Measure Phase)) ≤ N)
    (hchar : ∀ i, ∀ᵐ γ : C(Icc a b, Phase) ∂(P i : Measure C(Icc a b, Phase)),
      AbsolutelyContinuousOnInterval (fun t => (γ (projIcc a b hab t)).ofLp) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => (γ (projIcc a b hab s)).ofLp)
          ((γ (projIcc a b hab t)).ofLp.2,
            -gradient U (γ (projIcc a b hab t)).ofLp.1 +
              A i (t, γ (projIcc a b hab t))) t) :
    IsTightMeasureSet (range (fun i => (P i : Measure C(Icc a b, Phase)))) := by
  let J (i : ι) (γ : C(Icc a b, Phase)) :=
    ∫⁻ t in Icc a b, ‖A i (t, γ (projIcc a b hab t))‖ₑ ^ 2
  let F (i : ι) (γ : C(Icc a b, Phase)) := ‖γ‖ₑ ^ 2 + J i γ
  have hJ (i : ι) : Measurable (J i) := by
    have he : Continuous (fun p : C(Icc a b, Phase) × ℝ =>
        p.1 (projIcc a b hab p.2)) := by fun_prop
    exact (((hA i).comp (measurable_snd.prodMk he.measurable)).eNorm.pow_const 2).lintegral_prod_right
  have hnorm : Measurable (fun γ : C(Icc a b, Phase) => ‖γ‖ₑ ^ 2) :=
    measurable_id.eNorm.pow_const 2
  have hF (i : ι) : Measurable (F i) := hnorm.add (hJ i)
  apply SpaceTimeHWI.Analysis.isTightMeasureSet_of_uniform_lintegral_compact_sublevels
    (fun i => (P i : Measure C(Icc a b, Phase))) (fun i => (hF i).aemeasurable)
    (ENNReal.add_ne_top.mpr ⟨hM, hN⟩)
  · intro i
    change (∫⁻ γ, ‖γ‖ₑ ^ 2 + J i γ ∂(P i : Measure C(Icc a b, Phase))) ≤ M + N
    rw [lintegral_add_left hnorm, lintegral_control_clamped_path_eq hab (P i) (hA i)]
    exact add_le_add (hsup i) (haction i)
  · intro n
    obtain ⟨K, _hK, hmod⟩ := exists_common_modulus_controlled_paths hU hab
      (Real.sqrt_nonneg (n : ℝ)) (n : ℝ)
    refine ⟨{γ : C(Icc a b, Phase) | (∀ t, ‖γ t‖ ≤ Real.sqrt (n : ℝ)) ∧
      ∀ s t, dist (γ s) (γ t) ≤ K * Real.sqrt (dist s t)}, ?_, ?_⟩
    · exact SpaceTimeHWI.Analysis.isCompact_continuousMap_radius_modulus _
        (continuous_const.mul Real.continuous_sqrt).continuousAt (by simp)
    · intro i
      filter_upwards [hchar i] with γ hγ
      intro hsub
      have hradius : ‖γ‖ₑ ^ 2 ≤ (n : ℝ≥0∞) :=
        (le_add_right le_rfl).trans hsub
      have hJγ : J i γ ≤ (n : ℝ≥0∞) := (le_add_left le_rfl).trans hsub
      have hJfinite : J i γ < ⊤ := lt_of_le_of_lt hJγ (by simp)
      have hm : Measurable (fun t => A i (t, γ (projIcc a b hab t))) :=
        (hA i).comp (measurable_id.prodMk (γ.continuous.comp continuous_projIcc).measurable)
      have hLp : MemLp (fun t => A i (t, γ (projIcc a b hab t))) 2
          (volume.restrict (Icc a b)) := by
        apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (by norm_num) (by norm_num) hm.aestronglyMeasurable).2
        simpa only [J, ENNReal.toReal_ofNat, ENNReal.rpow_two] using hJfinite
      have haction_real : (∫ t in Icc a b, ‖A i (t, γ (projIcc a b hab t))‖ ^ 2) ≤
          (n : ℝ) := by
        have hi : ENNReal.ofReal (∫ t in Icc a b, ‖A i (t, γ (projIcc a b hab t))‖ ^ 2) =
            J i γ := by
          rw [ofReal_integral_eq_lintegral_ofReal hLp.norm.integrable_sq
            (Eventually.of_forall (fun t => sq_nonneg _))]
          simp only [J, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ n)).1
        simpa only [hi, ENNReal.ofReal_natCast] using hJγ
      have hnormsq : ‖γ‖ ^ 2 ≤ (n : ℝ) := by
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ n)).1
        simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ENNReal.ofReal_natCast] using hradius
      have hpoint (t : Icc a b) : ‖γ t‖ ≤ Real.sqrt (n : ℝ) :=
        (γ.norm_coe_le_norm t).trans (Real.le_sqrt_of_sq_le hnormsq)
      exact ⟨hpoint, hmod γ _ hpoint hLp haction_real hγ.1 hγ.2⟩

/-- Uniform finite initial modified energy and actual marginal control
action make the family of continuous characteristic laws tight. The
supremum-radius moment is derived from the energy estimate, and the
force is only bounded on the resulting compact spatial sublevels. -/
theorem isTightMeasureSet_controlled_path_laws
    {ι : Type*} {U : H → ℝ} (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (P : ι → ProbabilityMeasure C(Icc a b, Phase))
    {A : ι → ℝ × Phase → H} (hA : ∀ i, Measurable (A i))
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hinit : ∀ i, (∫⁻ z : Phase, ENNReal.ofReal
      (U z.ofLp.1 + c * ‖z.ofLp.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2)
      ∂((P i).map (fun γ : C(Icc a b, Phase) => γ ⟨a, le_rfl, hab⟩) : Measure Phase)) ≤ M)
    (haction : ∀ i, (∫⁻ t in Icc a b, ∫⁻ z, ‖A i (t, z)‖ₑ ^ 2
      ∂((P i).map (fun γ : C(Icc a b, Phase) => γ (projIcc a b hab t)) : Measure Phase)) ≤ N)
    (hchar : ∀ i, ∀ᵐ γ : C(Icc a b, Phase) ∂(P i : Measure C(Icc a b, Phase)),
      AbsolutelyContinuousOnInterval (fun t => (γ (projIcc a b hab t)).ofLp) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => (γ (projIcc a b hab s)).ofLp)
          ((γ (projIcc a b hab t)).ofLp.2,
            -gradient U (γ (projIcc a b hab t)).ofLp.1 +
              A i (t, γ (projIcc a b hab t))) t) :
    IsTightMeasureSet (range (fun i => (P i : Measure C(Icc a b, Phase)))) := by
  let K := ENNReal.ofReal (2 * Real.exp ((2 * c + 1) * (b - a)))
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  apply isTightMeasureSet_controlled_path_laws_of_sup_action hU hab P hA
    (M := K * (M + ENNReal.ofReal (1 / 2 : ℝ) * N)) (N := N)
    (ENNReal.mul_ne_top hK (ENNReal.add_ne_top.mpr
      ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN⟩)) hN
  · intro i
    have hfinite := ne_top_of_le_ne_top hN (haction i)
    refine (lintegral_path_norm_sq_le_of_characteristics hU hc C₀ hE hab (P i)
      (hA i) hfinite (hchar i)).trans ?_
    exact mul_le_mul' le_rfl (add_le_add (hinit i) (mul_le_mul' le_rfl (haction i)))
  · exact haction
  · exact hchar

end ControlledPaths

end SpaceTimeHWI.Kinetic

end
