/-
Weak continuity equation from almost-sure characteristic curves.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Characteristic trajectories and the weak continuity equation

Provides the general derivation of `HasWeakContinuityEquation` from an actual
path probability law `Q` on `C(Icc a b, E)` whose trajectories are almost
surely absolutely continuous solutions of the characteristic ODE.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open SpaceTimeHWI.Analysis
open scoped ENNReal ContDiff Distributions Topology

namespace SpaceTimeHWI.Kinetic

/-- Product of `id` on `ℝ` and an absolutely continuous curve on `[a, b]` is
absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_time_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => (t, γ t)) a b := by
  have hId : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) => ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2)
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) :=
    tendsto_comap.mono_left inf_le_left
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hId.add hγ)
  · exact Eventually.of_forall fun s => Finset.sum_nonneg fun _ _ => dist_nonneg
  · refine Eventually.of_forall fun s => ?_
    calc
      ∑ i ∈ Finset.range s.1, dist ((s.2 i).1, γ (s.2 i).1) ((s.2 i).2, γ (s.2 i).2) ≤
          ∑ i ∈ Finset.range s.1,
            (dist (s.2 i).1 (s.2 i).2 + dist (γ (s.2 i).1) (γ (s.2 i).2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Prod.dist_eq]
        exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
      _ = (∑ i ∈ Finset.range s.1, dist (s.2 i).1 (s.2 i).2) +
            (∑ i ∈ Finset.range s.1, dist (γ (s.2 i).1) (γ (s.2 i).2)) :=
        Finset.sum_add_distrib

/-- The spacetime occupation measure of `ν` equals the pushforward of
`(volume.restrict (Ioo a b)).prod Q` under `(t, γ) ↦ (t, γ (projIcc a b hab t))`
whenever `Q` has evaluation marginals `ν`. -/
theorem occupationMeasure_eq_map_eval {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : C(Icc a b, ProbabilityMeasure E)) (Q : ProbabilityMeasure C(Icc a b, E))
    (hQ : ∀ t : Icc a b, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t) :
    occupationMeasure hab ν =
      ((volume.restrict (Ioo a b)).prod (Q : Measure C(Icc a b, E))).map
        (fun p : ℝ × C(Icc a b, E) => (p.1, p.2 (projIcc a b hab p.1))) := by
  let Φ : ℝ × C(Icc a b, E) → ℝ × E := fun p => (p.1, p.2 (projIcc a b hab p.1))
  have heval_cont : Continuous (fun p : ℝ × C(Icc a b, E) => p.2 (projIcc a b hab p.1)) :=
    continuous_eval.comp (continuous_snd.prodMk ((continuous_projIcc (a := a) (b := b) (h := hab)).comp continuous_fst))
  have hΦ_m : Measurable Φ := (continuous_fst.prodMk heval_cont).measurable
  ext s hs
  rw [occupationMeasure, Measure.compProd_apply hs, Measure.map_apply hΦ_m hs,
    ← lintegral_indicator_one (hs.preimage hΦ_m)]
  have h_prod : (∫⁻ p : ℝ × C(Icc a b, E), (Φ ⁻¹' s).indicator 1 p
      ∂(volume.restrict (Ioo a b)).prod (Q : Measure C(Icc a b, E))) =
      ∫⁻ t in Ioo a b, ∫⁻ γ : C(Icc a b, E), (Φ ⁻¹' s).indicator 1 (t, γ)
        ∂(Q : Measure C(Icc a b, E)) :=
    lintegral_prod _ (((measurable_indicator_const_iff 1).mpr (hs.preimage hΦ_m)).aemeasurable)
  rw [h_prod]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
  have hproj_m : Measurable (fun γ : C(Icc a b, E) => γ (projIcc a b hab t)) :=
    ContinuousMap.measurable_eval (projIcc a b hab t)
  have hmap : ((Q : Measure C(Icc a b, E)).map
      (fun γ : C(Icc a b, E) => γ (projIcc a b hab t))) =
      probabilityCurveKernel hab ν t := by
    change ((Q.map (fun γ : C(Icc a b, E) => γ (projIcc a b hab t)) : ProbabilityMeasure E) :
        Measure E) = (ν (projIcc a b hab t) : Measure E)
    rw [hQ (projIcc a b hab t)]
  rw [← hmap, Measure.map_apply hproj_m (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator_one ((hs.preimage measurable_prodMk_left).preimage hproj_m)]
  exact lintegral_congr fun _ => rfl

/-- Any path probability law `Q` whose trajectories are almost surely absolutely
continuous solutions of the characteristic ODE with drift `V` solves the weak
continuity equation for its evaluation marginal curve `ν`, provided `(1, V)` is
locally integrable against `occupationMeasure hab ν`. -/
theorem hasWeakContinuityEquation_of_ae_characteristics {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : C(Icc a b, ProbabilityMeasure E)) (Q : ProbabilityMeasure C(Icc a b, E))
    (hQ : ∀ t : Icc a b, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {V : ℝ × E → E}
    (hloc : LocallyIntegrableOn (fun z => ((1 : ℝ), V z))
      (⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ : Opens (ℝ × E))
      (occupationMeasure hab ν))
    (hchar : ∀ᵐ γ ∂(Q : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (V (t, γ (projIcc a b hab t))) t) :
    HasWeakContinuityEquation
      (⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ : Opens (ℝ × E))
      (occupationMeasure hab ν) V := by
  let Ω : Opens (ℝ × E) := ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
  refine ⟨hloc, fun φ => ?_⟩
  let ψ : 𝓓(Ω, (ℝ × E) →L[ℝ] ℝ) := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hψ (z : ℝ × E) : ψ z = fderiv ℝ φ z := by
    rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hint_all : Integrable (fun z => fderiv ℝ φ z ((1 : ℝ), V z)) (occupationMeasure hab ν) := by
    have hi := ψ.integrable_bilin (ContinuousLinearMap.id ℝ ((ℝ × E) →L[ℝ] ℝ)) hloc
    exact hi.congr (Eventually.of_forall fun z => by
      simp only [ContinuousLinearMap.id_apply, hψ])
  have hset_eq : (∫ z in Ω, fderiv ℝ φ z ((1 : ℝ), V z) ∂occupationMeasure hab ν) =
      ∫ z, fderiv ℝ φ z ((1 : ℝ), V z) ∂occupationMeasure hab ν := by
    change (∫ z, fderiv ℝ φ z ((1 : ℝ), V z)
      ∂((occupationMeasure hab ν).restrict (Ioo a b ×ˢ (univ : Set E)))) = _
    rw [occupationMeasure_restrict_time_interval hab ν]
  rw [hset_eq, occupationMeasure_eq_map_eval hab ν Q hQ]
  let Φ : ℝ × C(Icc a b, E) → ℝ × E := fun p => (p.1, p.2 (projIcc a b hab p.1))
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prodMk
      (continuous_eval.comp
        (continuous_snd.prodMk ((continuous_projIcc (a := a) (b := b) (h := hab)).comp continuous_fst)))
  have hΦ_m : Measurable Φ := hΦ_cont.measurable
  have hint_all' : Integrable (fun z => fderiv ℝ φ z ((1 : ℝ), V z))
      (((volume.restrict (Ioo a b)).prod (Q : Measure C(Icc a b, E))).map Φ) := by
    rwa [← occupationMeasure_eq_map_eval hab ν Q hQ]
  have hint_prod : Integrable (fun p : ℝ × C(Icc a b, E) => fderiv ℝ φ (Φ p) ((1 : ℝ), V (Φ p)))
      ((volume.restrict (Ioo a b)).prod (Q : Measure C(Icc a b, E))) :=
    (integrable_map_measure hint_all'.aestronglyMeasurable hΦ_m.aemeasurable).mp hint_all'
  rw [integral_map hΦ_m.aemeasurable hint_all'.aestronglyMeasurable,
    integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hchar] with γ ⟨hAC, hderiv⟩
  have hZ : AbsolutelyContinuousOnInterval (fun t => (t, γ (projIcc a b hab t))) a b :=
    absolutelyContinuousOnInterval_time_prod hAC
  let Z : ℝ → ℝ × E := fun t => (t, γ (projIcc a b hab t))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hZ.continuousOn)
    (((φ.contDiff.of_le (by simp)).locallyLipschitz).locallyLipschitzOn)
  have hφZ : AbsolutelyContinuousOnInterval (fun t => φ (Z t)) a b :=
    hL.comp_absolutelyContinuousOnInterval (fun t ht => ⟨t, ht, rfl⟩) hZ
  have hderiv_ae : deriv (fun t => φ (Z t)) =ᵐ[volume.restrict (uIoc a b)]
      (fun t => fderiv ℝ φ (Z t) ((1 : ℝ), V (Z t))) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv] with t ht
    have htZ : HasDerivAt Z ((1 : ℝ), V (Z t)) t := (hasDerivAt_id t).prodMk ht
    have hcomp : HasDerivAt (fun s => φ (Z s)) (fderiv ℝ φ (Z t) ((1 : ℝ), V (Z t))) t :=
      ((φ.contDiff.differentiable (by simp) (Z t)).hasFDerivAt).comp_hasDerivAt t htZ
    exact hcomp.deriv
  have hftc : (∫ t in a..b, fderiv ℝ φ (Z t) ((1 : ℝ), V (Z t))) = φ (Z b) - φ (Z a) :=
    (intervalIntegral.integral_congr_ae_restrict hderiv_ae).symm.trans hφZ.integral_deriv_eq_sub
  have ha0 : φ (Z a) = 0 := by
    by_contra hne
    have ha_in := φ.tsupport_subset (subset_tsupport _ hne)
    exact absurd ha_in.1.1 (lt_irrefl a)
  have hb0 : φ (Z b) = 0 := by
    by_contra hne
    have hb_in := φ.tsupport_subset (subset_tsupport _ hne)
    exact absurd hb_in.1.2 (lt_irrefl b)
  rw [intervalIntegral.integral_of_le hab, ha0, hb0, sub_zero] at hftc
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hftc

end SpaceTimeHWI.Kinetic

end
