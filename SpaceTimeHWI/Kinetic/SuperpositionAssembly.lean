/-
Source Lemma A.5 assembly: superposition by controlled trajectories, pathwise
moment bound, and closed-time W2 continuity.
-/
module

public import SpaceTimeHWI.Kinetic.RadialSuperposition
public import SpaceTimeHWI.Kinetic.GibbsSourceControl
public import SpaceTimeHWI.Kinetic.ControlledDrift
public import SpaceTimeHWI.Kinetic.PathEnergyMoment
public import SpaceTimeHWI.Kinetic.PathLawSupport
public import SpaceTimeHWI.Probability.EnergyIntegrabilityLiteral
public import SpaceTimeHWI.Transport.PathLawContinuity
import SpaceTimeHWI.Analysis.Semiconvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Controlled-trajectory superposition and pathwise moments

This module assembles the radial outer-localization theorem, the smooth
proper energy-graph embedding, path-law projection, pathwise energy-Gronwall
estimates, and evaluation-law Wasserstein continuity to discharge source
Lemma A.5 (`arXiv:2611.04831v2`, lines 1632–1641).

Both the general controlled-drift form and the literal Gibbs source-current
form (`F = w • W`) are proved. All time-marginal, characteristic ODE,
supremum-moment, and `W₂`-continuity conclusions hold on the full closed
interval `[0, T]`, including both endpoints and dimension zero.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Topology
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal ContDiff Distributions Topology RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section SuperpositionAssembly

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "QEmb" => WithLp 2 (Phase × ℝ)

private theorem toPhase_continuous : Continuous (WithLp.toLp 2 : P → Phase) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous

private theorem ofPhase_continuous : Continuous (WithLp.ofLp : Phase → P) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous

private theorem measurable_toPhase : Measurable (WithLp.toLp 2 : P → Phase) :=
  toPhase_continuous.measurable

private theorem measurable_ofPhase : Measurable (WithLp.ofLp : Phase → P) :=
  ofPhase_continuous.measurable

/-- Superposition by controlled Hamiltonian trajectories from a measurable
control `A` with finite occupation `L²` action and finite initial modified
energy. Produces a path law on `C(Icc 0 T, V × V)`, the `C_T` supremum-norm
moment bound, finite phase second moments at every closed time, and `W₂`
continuity on `Icc 0 T`. -/
theorem superposition_controlled_paths_of_control
    {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (c C₀ : ℝ) (hc : 0 ≤ c)
    (hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hinit : (∫⁻ z : P, ENNReal.ofReal
      (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      ∂(ν ⟨0, le_rfl, hT⟩ : Measure P)) < ⊤)
    (A : ℝ × P → V) (hA : Measurable A)
    (haction : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν) < ⊤)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν)
      (fun z => (z.2.2, -gradient U z.2.1 + A z))) :
    let ν_lp : C(Icc 0 T, ProbabilityMeasure Phase) :=
      ⟨fun t => (ν t).map (WithLp.toLp 2),
        (ProbabilityMeasure.continuous_map
          (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous).comp ν.continuous⟩
    (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0)) ∧
      ∃ Q : ProbabilityMeasure C(Icc 0 T, P),
        (∀ t : Icc 0 T, Q.map (fun Z : C(Icc 0 T, P) => Z t) = ν t) ∧
        (∀ᵐ Z : C(Icc 0 T, P) ∂(Q : Measure C(Icc 0 T, P)),
          AbsolutelyContinuousOnInterval (fun t => Z (projIcc 0 T hT t)) 0 T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T),
            HasDerivAt (fun s => Z (projIcc 0 T hT s))
              ((Z (projIcc 0 T hT t)).2,
                -gradient U (Z (projIcc 0 T hT t)).1 + A (t, Z (projIcc 0 T hT t))) t) ∧
        (∫⁻ Z : C(Icc 0 T, P),
          (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
            ∂(Q : Measure C(Icc 0 T, P))) ≤
          ENNReal.ofReal (2 * Real.exp ((2 * c + 1) * T)) *
            ((∫⁻ z : P, ENNReal.ofReal
              (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
              ∂(ν ⟨0, le_rfl, hT⟩ : Measure P)) +
            ENNReal.ofReal (1 / 2 : ℝ) *
              ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν) ∧
        (∫⁻ Z : C(Icc 0 T, P),
          (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
            ∂(Q : Measure C(Icc 0 T, P))) < ⊤ := by
  intro ν_lp
  let L_lp : P ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm
  let A_lp : ℝ × Phase → V := fun z => A (z.1, z.2.ofLp)
  have hA_lp : Measurable A_lp :=
    hA.comp (measurable_fst.prodMk (measurable_ofPhase.comp measurable_snd))
  have hmap_lp : occupationMeasure hT ν_lp =
      (occupationMeasure hT ν).map (fun z : ℝ × P => (z.1, WithLp.toLp 2 z.2)) :=
    occupationMeasure_map hT ν toPhase_continuous
  have hmap_m : Measurable (fun z : ℝ × P => (z.1, WithLp.toLp 2 z.2)) :=
    measurable_fst.prodMk (measurable_toPhase.comp measurable_snd)
  have haction_lp : (∫⁻ z, ENNReal.ofReal (‖A_lp z‖ ^ 2) ∂occupationMeasure hT ν_lp) =
      ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν := by
    rw [hmap_lp, lintegral_map ((hA_lp.norm.pow_const 2).ennreal_ofReal) hmap_m]
  have haction_lp_fin :
      (∫⁻ z, ENNReal.ofReal (‖A_lp z‖ ^ 2) ∂occupationMeasure hT ν_lp) < ⊤ := by
    rw [haction_lp]
    exact haction
  have hweak_lp : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set Phase), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν_lp)
      (fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A_lp z)) := by
    have h : HasWeakContinuityEquation
        ⟨Ioo 0 T ×ˢ (univ : Set Phase), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hT ν_lp)
        (({z : ℝ × Phase | z.2 ∈ range (L_lp : P → Phase)}).indicator
          (fun z => fderiv ℝ (L_lp : P → Phase) (L_lp.symm z.2)
            ((L_lp.symm z.2).2, -gradient U (L_lp.symm z.2).1 + A (z.1, L_lp.symm z.2)))) :=
      (probabilityCurve_weakContinuityEquation_lift hT ν L_lp.contDiff
        L_lp.toHomeomorph.isClosedEmbedding L_lp.symm.continuous L_lp.left_inv
        (measurable_snd.snd.prodMk
          (((InnerProductSpace.toDual ℝ V).symm.continuous.comp
            (hU.continuous_fderiv (by simp))).measurable.comp measurable_snd.fst |>.neg.add hA))
        hweak).2
    have hdrift : ({z : ℝ × Phase | z.2 ∈ range (L_lp : P → Phase)}).indicator
        (fun z => fderiv ℝ (L_lp : P → Phase) (L_lp.symm z.2)
          ((L_lp.symm z.2).2, -gradient U (L_lp.symm z.2).1 + A (z.1, L_lp.symm z.2))) =
        fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A_lp z) := by
      funext z
      rw [indicator_of_mem (L_lp.surjective z.2), L_lp.fderiv]
      rfl
    rw [hdrift] at h
    exact h
  let E : Phase → ℝ := fun z =>
    U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
  let ι : Phase → QEmb := fun z => WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))
  have hEnergy : ContDiff ℝ ∞ E := contDiff_modified_energy_l2 hU c C₀
  have hpos (z : Phase) : 0 < 4 * E z - ‖z‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) (modified_energy_l2_radicand_lower_bound U c C₀ z (hE z.ofLp))
  have hι : ContDiff ℝ ∞ ι := contDiff_energy_embedding hEnergy hpos
  have hι_emb : IsClosedEmbedding ι := isClosedEmbedding_energy_embedding hEnergy.continuous
  let π_emb : QEmb →L[ℝ] Phase := WithLp.fstL 2 ℝ Phase ℝ
  have hπ_emb : Function.LeftInverse π_emb ι := fun _ => rfl
  let ν_emb : C(Icc 0 T, ProbabilityMeasure QEmb) :=
    ⟨fun t => (ν_lp t).map ι,
      (ProbabilityMeasure.continuous_map hι.continuous).comp ν_lp.continuous⟩
  let b_lp : ℝ × Phase → Phase :=
    fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A_lp z)
  let b_emb : ℝ × QEmb → QEmb :=
    ({z : ℝ × QEmb | z.2 ∈ range ι}).indicator
      (fun z => fderiv ℝ ι (π_emb z.2) (b_lp (z.1, π_emb z.2)))
  have hb_lp_m : Measurable b_lp :=
    measurable_controlled_hamiltonian_drift (hU.of_le (by simp)) hA_lp
  have hlift := probabilityCurve_weakContinuityEquation_lift hT ν_lp hι hι_emb
    π_emb.continuous hπ_emb hb_lp_m hweak_lp
  have hb_emb_m : Measurable b_emb := hlift.1
  have hweak_emb : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set QEmb), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν_emb) b_emb := hlift.2
  have hmap_emb : occupationMeasure hT ν_emb =
      (occupationMeasure hT ν_lp).map (fun z : ℝ × Phase => (z.1, ι z.2)) :=
    occupationMeasure_map hT ν_lp hι.continuous
  have hJ_emb : LocallyIntegrable (fun z : ℝ × QEmb => ((1 : ℝ), b_emb z))
      (occupationMeasure hT ν_emb) := by
    rw [hmap_emb]
    exact locallyIntegrable_lifted_controlled_current hU c C₀
      (fun z => hE z.ofLp) (occupationMeasure hT ν_lp) A_lp hA_lp haction_lp_fin
  have hrad_emb_1 : Integrable (fun z : ℝ × QEmb => |⟪b_emb z, z.2⟫| / (1 + ‖z.2‖) ^ 2)
      (occupationMeasure hT ν_emb) := by
    rw [hmap_emb]
    exact integrable_lifted_radial_quotient hU hc C₀
      (fun z => hE z.ofLp) (occupationMeasure hT ν_lp) A_lp hA_lp haction_lp_fin
  obtain ⟨P_emb, hP_emb_marg, hP_emb_char⟩ :=
    exists_characteristic_law_of_radial_weak_curve hT ν_emb hb_emb_m hJ_emb hrad_emb_1 hweak_emb
  obtain ⟨_hsupp, P_lp, hP_lp_marg, hP_lp_char⟩ :=
    exists_projected_characteristic_law hT (fun t => ν_lp t)
      (hι.of_le (by simp)) hι_emb π_emb hπ_emb b_lp P_emb hP_emb_marg
      (hP_emb_char.mono fun _ hγ => hγ.2)
  have hA_lp_marg_fin :
      (∫⁻ t in Icc 0 T, ∫⁻ z, ‖A_lp (t, z)‖ₑ ^ 2
        ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z (projIcc 0 T hT t)) : Measure Phase)) ≠ ⊤ := by
    have heq : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖A_lp (t, z)‖ₑ ^ 2
        ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z (projIcc 0 T hT t)) : Measure Phase)) =
        ∫⁻ z, ENNReal.ofReal (‖A_lp z‖ ^ 2) ∂occupationMeasure hT ν_lp := by
      have hmarg_proj (t : ℝ) :
          (P_lp.map (fun Z : C(Icc 0 T, Phase) => Z (projIcc 0 T hT t)) : Measure Phase) =
            (probabilityCurveKernel hT ν_lp t) := by
        rw [hP_lp_marg (projIcc 0 T hT t)]
        rfl
      have hnorm_rw (z : ℝ × Phase) : ‖A_lp z‖ₑ ^ 2 = ENNReal.ofReal (‖A_lp z‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [hmarg_proj, ← restrict_Ioo_eq_restrict_Icc, hnorm_rw]
      exact (lintegral_occupationMeasure hT ν_lp (hA_lp.norm.pow_const 2).ennreal_ofReal).symm
    rw [heq]
    exact haction_lp_fin.ne
  have hP_lp_char' : ∀ᵐ Z : C(Icc 0 T, Phase) ∂(P_lp : Measure C(Icc 0 T, Phase)),
      AbsolutelyContinuousOnInterval (fun t => (Z (projIcc 0 T hT t)).ofLp) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s => (Z (projIcc 0 T hT s)).ofLp)
          ((Z (projIcc 0 T hT t)).ofLp.2,
            -gradient U (Z (projIcc 0 T hT t)).ofLp.1 +
              A_lp (t, Z (projIcc 0 T hT t))) t := by
    filter_upwards [hP_lp_char] with Z hZ
    refine ⟨L_lp.symm.lipschitzWith.comp_absolutelyContinuousOnInterval hZ.1, ?_⟩
    filter_upwards [hZ.2] with t ht
    exact L_lp.symm.hasFDerivAt.comp_hasDerivAt t ht
  have hinit_lp_eq : (∫⁻ z : Phase, ENNReal.ofReal (E z)
      ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z ⟨0, le_rfl, hT⟩) : Measure Phase)) =
      ∫⁻ z : P, ENNReal.ofReal
        (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        ∂(ν ⟨0, le_rfl, hT⟩ : Measure P) := by
    rw [hP_lp_marg ⟨0, le_rfl, hT⟩]
    change ∫⁻ z : Phase, ENNReal.ofReal (E z)
        ∂((ν ⟨0, le_rfl, hT⟩).map (WithLp.toLp 2) : Measure Phase) = _
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (hEnergy.continuous.measurable.ennreal_ofReal)
      measurable_toPhase]
    rfl
  have hinit_lp_ne_top : (∫⁻ z : Phase, ENNReal.ofReal
      (U z.ofLp.1 + c * ‖z.ofLp.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2)
      ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z ⟨0, le_rfl, hT⟩) : Measure Phase)) ≠ ⊤ := by
    change (∫⁻ z : Phase, ENNReal.ofReal (E z)
      ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z ⟨0, le_rfl, hT⟩) : Measure Phase)) ≠ ⊤
    rw [hinit_lp_eq]
    exact hinit.ne
  have hmom_lp := lintegral_path_norm_sq_le_of_characteristics (hU.of_le (by simp)) hc C₀ hE
    hT P_lp hA_lp hA_lp_marg_fin.lt_top.ne hP_lp_char'
  have hmom_lp_fin : (∫⁻ Z : C(Icc 0 T, Phase), ‖Z‖ₑ ^ 2
      ∂(P_lp : Measure C(Icc 0 T, Phase))) ≠ ⊤ :=
    lintegral_path_norm_sq_ne_top_of_characteristics (hU.of_le (by simp)) hc C₀ hE
      hT P_lp hA_lp hA_lp_marg_fin.lt_top.ne hP_lp_char' hinit_lp_ne_top
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hm := memLp_id_two_eval_law P_lp hmom_lp_fin t
    rw [hP_lp_marg t] at hm
    have hp := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      aestronglyMeasurable_id).1 hm.eLpNorm_lt_top
    simpa only [id_eq, ENNReal.toReal_ofNat] using hp
  · intro t
    have hcont := tendsto_wasserstein_two_eval_law P_lp hmom_lp_fin t
    simpa only [hP_lp_marg] using hcont
  · let projPath : C(Icc 0 T, Phase) → C(Icc 0 T, P) :=
      L_lp.symm.toContinuousLinearMap.compLeftContinuous ℝ (Icc 0 T)
    have hprojPath : Continuous projPath :=
      (L_lp.symm.toContinuousLinearMap.compLeftContinuous ℝ (Icc 0 T)).continuous
    let liftPath : C(Icc 0 T, P) → C(Icc 0 T, Phase) :=
      L_lp.toContinuousLinearMap.compLeftContinuous ℝ (Icc 0 T)
    have hliftPath : Continuous liftPath :=
      (L_lp.toContinuousLinearMap.compLeftContinuous ℝ (Icc 0 T)).continuous
    let Q : ProbabilityMeasure C(Icc 0 T, P) := P_lp.map projPath
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro t
      apply Subtype.ext
      have hcomp : (fun Z : C(Icc 0 T, P) => Z t) ∘ projPath =
          WithLp.ofLp ∘ (fun Z : C(Icc 0 T, Phase) => Z t) := rfl
      change ((P_lp : Measure C(Icc 0 T, Phase)).map projPath).map (fun Z : C(Icc 0 T, P) => Z t) =
        (ν t : Measure P)
      rw [Measure.map_map (ContinuousMap.measurable_eval t) hprojPath.measurable, hcomp,
        ← Measure.map_map measurable_ofPhase (ContinuousMap.measurable_eval t)]
      have heval : (P_lp : Measure C(Icc 0 T, Phase)).map (fun Z : C(Icc 0 T, Phase) => Z t) =
          (ν t : Measure P).map (WithLp.toLp 2) := congrArg Subtype.val (hP_lp_marg t)
      rw [heval, Measure.map_map measurable_ofPhase measurable_toPhase]
      have hid : WithLp.ofLp ∘ (WithLp.toLp 2 : P → Phase) = id := rfl
      rw [hid, Measure.map_id]
    · have hrec : (Q : Measure C(Icc 0 T, P)).map liftPath =
          (P_lp : Measure C(Icc 0 T, Phase)) := by
        change ((P_lp : Measure C(Icc 0 T, Phase)).map projPath).map liftPath = _
        rw [Measure.map_map hliftPath.measurable hprojPath.measurable]
        have hid : liftPath ∘ projPath = id := by
          funext Z
          apply ContinuousMap.ext
          intro t
          rfl
        rw [hid, Measure.map_id]
      have hcharQ := ae_of_ae_map hliftPath.measurable.aemeasurable
        (show ∀ᵐ Z : C(Icc 0 T, Phase) ∂(Q : Measure C(Icc 0 T, P)).map liftPath,
          AbsolutelyContinuousOnInterval (fun t => (Z (projIcc 0 T hT t)).ofLp) 0 T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T),
            HasDerivAt (fun s => (Z (projIcc 0 T hT s)).ofLp)
              ((Z (projIcc 0 T hT t)).ofLp.2,
                -gradient U (Z (projIcc 0 T hT t)).ofLp.1 +
                  A_lp (t, Z (projIcc 0 T hT t))) t by rw [hrec]; exact hP_lp_char')
      exact hcharQ
    · have hsup_eq (Z : C(Icc 0 T, P)) :
          (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2)) =
            ‖liftPath Z‖ₑ ^ 2 := by
        apply le_antisymm
        · apply iSup_le
          intro t
          have hsq : ‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2 = ‖(liftPath Z) t‖ ^ 2 := by
            change _ = ‖WithLp.toLp 2 (Z t)‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            rfl
          rw [hsq]
          have hle : ‖(liftPath Z) t‖ ^ 2 ≤ ‖liftPath Z‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((liftPath Z).norm_coe_le_norm t)
          simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
            ENNReal.ofReal_le_ofReal hle
        · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, le_rfl, hT⟩, mem_univ _⟩
            (continuous_norm.comp (liftPath Z).continuous).continuousOn
          have hnorm_le : ‖liftPath Z‖ ≤ ‖(liftPath Z) t₀‖ :=
            (ContinuousMap.norm_le (liftPath Z) (norm_nonneg _)).2 fun t => ht₀ (mem_univ t)
          have hsq : ‖(Z t₀).1‖ ^ 2 + ‖(Z t₀).2‖ ^ 2 = ‖(liftPath Z) t₀‖ ^ 2 := by
            change _ = ‖WithLp.toLp 2 (Z t₀)‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            rfl
          have hsq_le : ‖liftPath Z‖ₑ ^ 2 ≤
              ENNReal.ofReal (‖(Z t₀).1‖ ^ 2 + ‖(Z t₀).2‖ ^ 2) := by
            rw [hsq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le)
          exact hsq_le.trans
            (le_iSup (fun t : Icc 0 T => ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2)) t₀)
      simp_rw [hsup_eq]
      have hrec : (Q : Measure C(Icc 0 T, P)).map liftPath =
          (P_lp : Measure C(Icc 0 T, Phase)) := by
        change ((P_lp : Measure C(Icc 0 T, Phase)).map projPath).map liftPath = _
        rw [Measure.map_map hliftPath.measurable hprojPath.measurable]
        have hid : liftPath ∘ projPath = id := by
          funext Z
          apply ContinuousMap.ext
          intro t
          rfl
        rw [hid, Measure.map_id]
      have hm_sup : Measurable (fun Z : C(Icc 0 T, Phase) => ‖Z‖ₑ ^ 2) := by
        fun_prop
      rw [← lintegral_map hm_sup hliftPath.measurable, hrec]
      have heq_action : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖A_lp (t, z)‖ₑ ^ 2
          ∂(P_lp.map (fun Z : C(Icc 0 T, Phase) => Z (projIcc 0 T hT t)) : Measure Phase)) =
          ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν := by
        have hmarg_proj (t : ℝ) :
            (P_lp.map (fun Z : C(Icc 0 T, Phase) => Z (projIcc 0 T hT t)) : Measure Phase) =
              (probabilityCurveKernel hT ν_lp t) := by
          rw [hP_lp_marg (projIcc 0 T hT t)]
          rfl
        have hnorm_rw (z : ℝ × Phase) : ‖A_lp z‖ₑ ^ 2 = ENNReal.ofReal (‖A_lp z‖ ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        simp_rw [hmarg_proj, ← restrict_Ioo_eq_restrict_Icc, hnorm_rw]
        rw [← lintegral_occupationMeasure hT ν_lp (hA_lp.norm.pow_const 2).ennreal_ofReal,
          haction_lp]
      rw [← hinit_lp_eq, ← heq_action]
      dsimp only [E]
      rw [show (2 * c + 1) * T = (2 * c + 1) * (T - 0) by rw [sub_zero]]
      exact hmom_lp
    · have hrec : (Q : Measure C(Icc 0 T, P)).map liftPath =
          (P_lp : Measure C(Icc 0 T, Phase)) := by
        change ((P_lp : Measure C(Icc 0 T, Phase)).map projPath).map liftPath = _
        rw [Measure.map_map hliftPath.measurable hprojPath.measurable]
        have hid : liftPath ∘ projPath = id := by
          funext Z
          apply ContinuousMap.ext
          intro t
          rfl
        rw [hid, Measure.map_id]
      -- Reuse the same hsup_eq rewrite to get < ⊤ from hmom_lp_fin
      have hsup_eq (Z : C(Icc 0 T, P)) :
          (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2)) =
            ‖liftPath Z‖ₑ ^ 2 := by
        apply le_antisymm
        · apply iSup_le
          intro t
          have hsq : ‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2 = ‖(liftPath Z) t‖ ^ 2 := by
            change _ = ‖WithLp.toLp 2 (Z t)‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            rfl
          rw [hsq]
          have hle : ‖(liftPath Z) t‖ ^ 2 ≤ ‖liftPath Z‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((liftPath Z).norm_coe_le_norm t)
          simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
            ENNReal.ofReal_le_ofReal hle
        · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, le_rfl, hT⟩, mem_univ _⟩
            (continuous_norm.comp (liftPath Z).continuous).continuousOn
          have hnorm_le : ‖liftPath Z‖ ≤ ‖(liftPath Z) t₀‖ :=
            (ContinuousMap.norm_le (liftPath Z) (norm_nonneg _)).2 fun t => ht₀ (mem_univ t)
          have hsq : ‖(Z t₀).1‖ ^ 2 + ‖(Z t₀).2‖ ^ 2 = ‖(liftPath Z) t₀‖ ^ 2 := by
            change _ = ‖WithLp.toLp 2 (Z t₀)‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            rfl
          have hsq_le : ‖liftPath Z‖ₑ ^ 2 ≤
              ENNReal.ofReal (‖(Z t₀).1‖ ^ 2 + ‖(Z t₀).2‖ ^ 2) := by
            rw [hsq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le)
          exact hsq_le.trans
            (le_iSup (fun t : Icc 0 T => ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2)) t₀)
      simp_rw [hsup_eq]
      have hm_sup : Measurable (fun Z : C(Icc 0 T, Phase) => ‖Z‖ₑ ^ 2) := by fun_prop
      rw [← lintegral_map hm_sup hliftPath.measurable, hrec]
      exact hmom_lp_fin.lt_top

/-- Literal source Lemma A.5 (`arXiv:2611.04831v2`, lines 1632–1641):
superposition by controlled trajectories, pathwise supremum-moment bound, and
closed-time `W₂` continuity from the source weak PDE, initial finite second
moment, initial finite entropy, and finite source action. -/
theorem superposition_from_original_gibbs_curve
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (c C₀ : ℝ) (hc : 0 ≤ c)
    (hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :
    let μ : Measure P :=
      (volume.withDensity (fun x : V => ENNReal.ofReal
        (Real.exp (-U x) / (∫ y, Real.exp (-U y))))).prod (stdGaussian V)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (_hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (_hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤)
      (W : ℝ × P → V) (_hW : Measurable W)
      (_hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := {
      toFun := fun t => (ν (projIcc 0 T hT t) : Measure P)
      measurable' := measurable_toMeasure_of_continuous
        (ν.continuous.comp continuous_projIcc) }
    let f : ℝ × P → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
        (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
          Real.exp (-(‖z.2‖ ^ 2) / 2))
    let ρ : ℝ × P → ℝ := fun p => w p.2 * f p
    let F : ℝ × P → V := fun p => w p.2 • W p
    let Ω : Opens (ℝ × P) := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J : ℝ × P → ℝ × P := fun p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
    (LocallyIntegrableOn J Ω volume ∧
      ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2)
    (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0)) ∧
      ∃ A : ℝ × P → V, Measurable A ∧
        (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod volume, ρ p • A p = F p) ∧
        (∫⁻ t, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
          ∂(ν (projIcc 0 T hT t) : Measure P) ∂volume.restrict (Ioo 0 T)) =
          (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
            ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂volume.restrict (Ioo 0 T)) ∧
        ∃ Q : ProbabilityMeasure C(Icc 0 T, P),
          (∀ t : Icc 0 T, Q.map (fun Z : C(Icc 0 T, P) => Z t) = ν t) ∧
          (∀ᵐ Z : C(Icc 0 T, P) ∂(Q : Measure C(Icc 0 T, P)),
            AbsolutelyContinuousOnInterval (fun t => Z (projIcc 0 T hT t)) 0 T ∧
            ∀ᵐ t ∂volume.restrict (Icc 0 T),
              HasDerivAt (fun s => Z (projIcc 0 T hT s))
                ((Z (projIcc 0 T hT t)).2,
                  -gradient U (Z (projIcc 0 T hT t)).1 + A (t, Z (projIcc 0 T hT t))) t) ∧
          (∫⁻ Z : C(Icc 0 T, P),
            (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
              ∂(Q : Measure C(Icc 0 T, P))) ≤
            ENNReal.ofReal (2 * Real.exp ((2 * c + 1) * T)) *
              ((∫⁻ z : P, ENNReal.ofReal
                (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
                ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) +
              ENNReal.ofReal (1 / 2 : ℝ) *
                ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
                  ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
                  ∂volume.restrict (Ioo 0 T)) ∧
          (∫⁻ Z : C(Icc 0 T, P),
            (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
              ∂(Q : Measure C(Icc 0 T, P))) < ⊤ := by
  intro μ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol κ f w ρ F Ω J hweak ν_lp
  have hμ2_int : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) μ := by
    refine ⟨(by fun_prop : Continuous (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity)]
    exact hμ2
  have hinit2_int : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) := by
    refine ⟨(by fun_prop : Continuous (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity)]
    exact hinitial2
  have hg0_m : AEMeasurable (g ⟨0, ⟨le_rfl, hT⟩⟩) μ :=
    (integrable_of_integral_eq_one (hmass ⟨0, ⟨le_rfl, hT⟩⟩)).aemeasurable
  have hinit_energy : (∫⁻ z : P, ENNReal.ofReal
      (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤ := by
    rw [hν ⟨0, ⟨le_rfl, hT⟩⟩]
    apply SpaceTimeHWI.Probability.modified_energy_integral_finite_literal U hU hHessian hZ c C₀
      hc hE (g ⟨0, ⟨le_rfl, hT⟩⟩) hμ2_int hg0_m (hg0 ⟨0, ⟨le_rfl, hT⟩⟩)
      (hmass ⟨0, ⟨le_rfl, hT⟩⟩)
    · rw [← hν ⟨0, ⟨le_rfl, hT⟩⟩]
      exact hinit2_int
    · rw [← hν ⟨0, ⟨le_rfl, hT⟩⟩]
      exact hinitialEntropy.ne
  have hweak' : Analysis.HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))) := by
    simpa only [Analysis.HasWeakDivergenceZero, J, neg_smul] using hweak
  have hctrl := narrow_gibbs_curve_control_of_source hT U hU hZ ν g hg0 hmass hν W hW hcontrol
  have hweak_ctrl := narrow_gibbs_curve_weak_continuity_of_source hT U hU hZ ν g hg0 hmass hν
    W hW hcontrol hweak'
  let A : ℝ × P → V := fun p => (ρ p)⁻¹ • F p
  have hsup := superposition_controlled_paths_of_control hT U hU c C₀ hc hE ν hinit_energy
    A hweak_ctrl.1 hweak_ctrl.2.1 hweak_ctrl.2.2
  obtain ⟨hν_lp_2, hν_lp_cont, Q, hQ_marg, hQ_char, hQ_bound, hQ_fin⟩ := hsup
  have hact_ctrl : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) =
      ∫⁻ t in Ioo 0 T, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ := hctrl.2.2
  have hact_eq : (∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
      ∂(ν (projIcc 0 T hT t) : Measure P)) =
      ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν :=
    (lintegral_occupationMeasure hT ν (hweak_ctrl.1.norm.pow_const 2).ennreal_ofReal).symm
  refine ⟨hν_lp_2, hν_lp_cont, A, hweak_ctrl.1, hctrl.2.1, hact_eq.trans hact_ctrl,
    Q, hQ_marg, hQ_char, ?_, hQ_fin⟩
  rw [hact_ctrl] at hQ_bound
  exact hQ_bound

end SuperpositionAssembly

end SpaceTimeHWI.Kinetic

end