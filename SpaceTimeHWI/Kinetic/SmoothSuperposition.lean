/-
Actual prescribed-marginal superposition for a smooth globally Lipschitz drift.
-/
module

public import SpaceTimeHWI.Kinetic.SmoothFlowLaw
public import SpaceTimeHWI.Kinetic.TimeDependentPushforward
import SpaceTimeHWI.Kinetic.ContinuityEquationEndpoints
import SpaceTimeHWI.Kinetic.ContinuityEquationLift
import SpaceTimeHWI.Kinetic.FlowStraightening
import SpaceTimeHWI.Analysis.SmoothMeasureDetermination
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Smooth weak equations and their actual path laws

Inverse-flow spacetime coordinates transport the genuine occupation
equation to zero drift. The derived endpoint identities and compact
smooth test determination then identify the prescribed marginal curve.
Combining this identification with the constructed smooth flow gives an
actual probability on continuous paths with precisely those marginals.

These are ordinary smooth-drift providers. Rough radial superposition
is a separate open analytic obligation; no path law, endpoint identity,
or all-time moment bound is assumed here.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ProbabilityTheory NNReal Topology

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A narrowly continuous probability curve satisfying the actual zero-drift
weak equation is constant, including both interval endpoints. -/
theorem probabilityCurve_eq_of_zero_drift {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) (fun _ => 0)) :
    ∀ s t : Icc a b, ν t = ν s := by
  have hJ : LocallyIntegrable (fun _ : ℝ × E => ((1 : ℝ), (0 : E)))
      (occupationMeasure hab ν) := (integrable_const _).locallyIntegrable
  intro s t
  apply ProbabilityMeasure.toMeasure_injective
  apply Analysis.measure_eq_of_integral_testFunction_eq
  intro φ
  apply sub_eq_zero.mp
  simpa using
    (probabilityCurve_integral_eq_sub_of_weakContinuityEquation hab ν hJ hweak φ).2
      s s.property t t.property

/-- The given weak marginal curve is the actual pushforward of its initial
law by a genuine smooth flow. Proper inverse-flow coordinates derive the
comparison; no global drift integrability is added to the weak equation. -/
theorem probabilityCurve_eq_flow_pushforward {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E)) {θ : ℝ × E → E} {V : E → E}
    (hsmooth : ContDiff ℝ ∞ θ) (hzero : ∀ x, θ (0, x) = x)
    (hODE : ∀ t x, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t)
    (hgroup : ∀ s t x, θ (s + t, x) = θ (s, θ (t, x)))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) (fun z => V z.2)) :
    ∀ t : Icc a b, ν t =
      (ν ⟨a, le_rfl, hab⟩).map (fun x => θ ((t : ℝ) - a, x)) := by
  let R : ℝ × E → E := fun z => θ (a - z.1, z.2)
  have hR : ContDiff ℝ ∞ R :=
    hsmooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  let ν' : C(Icc a b, ProbabilityMeasure E) :=
    ⟨fun t => (ν t).map (fun x => R (t, x)),
      continuous_probability_map_parameter ν.continuous
        (hR.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
  have hocc : occupationMeasure hab ν' =
      (occupationMeasure hab ν).map (fun z => (z.1, R z)) :=
    occupationMeasure_map_time hab ν hR.continuous
  have hweak' : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν') (fun _ => 0) := by
    rw [hocc]
    apply hasWeakDivergenceZero_map_current
      (contDiff_fst.prodMk hR)
      (isClosedEmbedding_flow_straightening hsmooth.continuous hzero hgroup a)
      (by rfl) hweak
    intro z _hz
    exact (fderiv_flow_straightening_current hsmooth hzero hODE hgroup a z.1 z.2).symm
  have hstation := probabilityCurve_eq_of_zero_drift hab ν' hweak'
  have hinit : ν' ⟨a, le_rfl, hab⟩ = ν ⟨a, le_rfl, hab⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν ⟨a, le_rfl, hab⟩ : Measure E).map (fun x => θ (a - a, x)) = _
    simp only [sub_self, hzero, Measure.map_id']
  intro t
  have hback : (ν t).map (fun x => R (t, x)) = ν ⟨a, le_rfl, hab⟩ :=
    (hstation ⟨a, le_rfl, hab⟩ t).trans hinit
  let S : E → E := fun x => θ ((t : ℝ) - a, x)
  have hS : Continuous S := hsmooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hRt : Measurable (fun x : E => R (t, x)) :=
    (hR.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hinv (x : E) : S (R (t, x)) = x := by
    dsimp only [S, R]
    rw [← hgroup, sub_add_sub_cancel, sub_self, hzero]
  have hrev : ((ν t).map (fun x => R (t, x))).map S = ν t := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν t : Measure E).map (fun x => R (t, x))).map S = _
    rw [Measure.map_map hS.measurable hRt]
    change (ν t : Measure E).map (fun x => S (R (t, x))) = _
    rw [show (fun x => S (R (t, x))) = id from funext hinv, Measure.map_id]
  exact hrev.symm.trans (congrArg (fun ρ : ProbabilityMeasure E => ρ.map S) hback)

/-- A genuine smooth globally Lipschitz drift and the actual spacetime
weak equation produce a path probability with exactly the given marginals
and almost-everywhere absolutely continuous ODE trajectories. -/
theorem exists_path_probability_of_smooth_weak_equation
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    {V : E → E} (hV : ContDiff ℝ ∞ V) {L : ℝ≥0} (hL : LipschitzWith L V)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) (fun z => V z.2)) :
    ∃ P : ProbabilityMeasure C(Icc a b, E),
      (∀ t : Icc a b, P.map (fun γ => γ t) = ν t) ∧
      ∀ᵐ γ ∂(P : Measure C(Icc a b, E)),
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (V (γ (projIcc a b hab t))) t := by
  obtain ⟨θ, hsmooth, hzero, hODE, hgroup, P, _hinit, heval, hae⟩ :=
    exists_path_probability_of_smooth_lipschitz_field hab (ν ⟨a, le_rfl, hab⟩) hV hL
  refine ⟨P, ?_, hae⟩
  intro t
  exact (heval t).trans
    (probabilityCurve_eq_flow_pushforward hab ν hsmooth hzero hODE hgroup hweak t).symm

/-- Adjoining the actual time to every marginal transforms the genuine
time-dependent weak equation into its autonomous spacetime equation.
The occupation pushforward and current derivative are both derived. -/
theorem hasWeakContinuityEquation_clock_lift {a c : ℝ} (hac : a ≤ c)
    (ν : C(Icc a c, ProbabilityMeasure E)) {b : ℝ × E → E}
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b) :
    let ν' : C(Icc a c, ProbabilityMeasure (ℝ × E)) :=
      ⟨fun t => (ν t).map (fun x => ((t : ℝ), x)),
        continuous_probability_map_parameter ν.continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set (ℝ × E)), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν') (fun z => (1, b z.2)) := by
  dsimp only
  have hocc := occupationMeasure_map_time hac ν (F := id) continuous_id
  simp only [id_eq] at hocc
  rw [hocc]
  let F : ℝ × E → ℝ × (ℝ × E) := fun z => (z.1, z)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk contDiff_id
  have hemb : IsClosedEmbedding F :=
    (show Function.LeftInverse Prod.snd F from fun _ => rfl).isClosedEmbedding
      continuous_snd hF.continuous
  apply hasWeakDivergenceZero_map_current hF hemb (by rfl) hweak
  intro z _hz
  let L : (ℝ × E) →L[ℝ] ℝ × (ℝ × E) :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.id ℝ (ℝ × E))
  have hd : fderiv ℝ F z = L := L.hasFDerivAt.fderiv
  rw [hd]
  rfl

/-- A jointly smooth, globally Lipschitz time-dependent field admits an
actual path law with the prescribed weak marginals. Autonomization,
its occupation equation, and the clock identity are all derived. -/
theorem exists_path_probability_of_smooth_timeDependent_weak_equation
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure E))
    {b : ℝ × E → E} (hb : ContDiff ℝ ∞ b) {L : ℝ≥0} (hL : LipschitzWith L b)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b) :
    ∃ P : ProbabilityMeasure C(Icc a c, E),
      (∀ t : Icc a c, P.map (fun γ => γ t) = ν t) ∧
      ∀ᵐ γ ∂(P : Measure C(Icc a c, E)),
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a c hac t)) a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c),
          HasDerivAt (fun s => γ (projIcc a c hac s))
            (b (t, γ (projIcc a c hac t))) t := by
  let V : ℝ × E → ℝ × E := fun z => (1, b z)
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk hb
  have hVL : LipschitzWith L V := by
    simpa only [max_eq_right (show (0 : ℝ≥0) ≤ L from zero_le)] using
      (LipschitzWith.const (1 : ℝ)).prodMk hL
  obtain ⟨θ, hsmooth, hzero, hODE, hgroup⟩ := exists_smooth_global_flow hV hVL
  let ν' : C(Icc a c, ProbabilityMeasure (ℝ × E)) :=
    ⟨fun t => (ν t).map (fun x => ((t : ℝ), x)),
      continuous_probability_map_parameter ν.continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hlift : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set (ℝ × E)), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν') (fun z => V z.2) :=
    hasWeakContinuityEquation_clock_lift hac ν hweak
  have hidentity :=
    probabilityCurve_eq_flow_pushforward hac ν' hsmooth hzero hODE hgroup hlift
  let paths : E → C(Icc a c, E) := fun x =>
    ⟨fun t => (θ ((t : ℝ) - a, (a, x))).2,
      hsmooth.continuous.snd.comp
        ((continuous_subtype_val.sub continuous_const).prodMk continuous_const)⟩
  have hpaths : Continuous paths := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hsmooth.continuous.snd.comp
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
        (continuous_const.prodMk continuous_fst))
  have hleft : Function.LeftInverse
      (fun γ : C(Icc a c, E) => γ ⟨a, le_rfl, hac⟩) paths := by
    intro x
    change (θ (a - a, (a, x))).2 = x
    simp only [sub_self, hzero]
  have hclosed : IsClosed (range paths) :=
    (hleft.isClosedEmbedding (continuous_eval_const _) hpaths).isClosed_range
  let P : ProbabilityMeasure C(Icc a c, E) := (ν ⟨a, le_rfl, hac⟩).map paths
  have heval (t : Icc a c) : P.map (fun γ => γ t) = ν t := by
    have hm := congrArg (fun ρ : ProbabilityMeasure (ℝ × E) => ρ.map Prod.snd)
      (hidentity t)
    have hmeasure := congrArg ProbabilityMeasure.toMeasure hm
    change ((ν t : Measure E).map (fun x => ((t : ℝ), x))).map Prod.snd =
      (((ν ⟨a, le_rfl, hac⟩ : Measure E).map (fun x => (a, x))).map
        (fun z => θ ((t : ℝ) - a, z))).map Prod.snd at hmeasure
    have hpt : Measurable (fun x : E => ((t : ℝ), x)) :=
      measurable_const.prodMk measurable_id
    have hpa : Measurable (fun x : E => (a, x)) := measurable_const.prodMk measurable_id
    have hθt : Measurable (fun z : ℝ × E => θ ((t : ℝ) - a, z)) :=
      (hsmooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Measure.map_map measurable_snd hpt] at hmeasure
    simp only [Function.comp_def, Measure.map_id'] at hmeasure
    rw [Measure.map_map measurable_snd hθt,
      Measure.map_map (measurable_snd.comp hθt) hpa] at hmeasure
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν ⟨a, le_rfl, hac⟩ : Measure E).map paths).map (fun γ => γ t) = _
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hpaths.measurable]
    exact hmeasure.symm
  refine ⟨P, heval, ?_⟩
  have hae : ∀ᵐ γ ∂(P : Measure C(Icc a c, E)), γ ∈ range paths :=
    ae_map_mem_range hclosed.measurableSet hpaths.measurable.aemeasurable
  filter_upwards [hae] with γ hγ
  obtain ⟨x, rfl⟩ := hγ
  let Z : ℝ → E := fun t => (θ (t - a, (a, x))).2
  have hZsmooth : ContDiff ℝ ∞ Z :=
    contDiff_snd.comp (hsmooth.comp
      ((contDiff_id.sub contDiff_const).prodMk contDiff_const))
  have hZderiv (t : ℝ) : HasDerivAt Z (b (t, Z t)) t := by
    have hfull : HasDerivAt (fun s => θ (s - a, (a, x)))
        (1, b (θ (t - a, (a, x)))) t := by
      simpa only [V, sub_eq_add_neg] using
        (hODE (t + -a) (a, x)).comp_add_const t (-a)
    have hd : HasDerivAt Z (b (θ (t - a, (a, x)))) t := by
      simpa only [Z, Function.comp_def, ContinuousLinearMap.coe_snd'] using
        (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hfull
    have hclock : (θ (t - a, (a, x))).1 = t := by
      rw [flow_time_coordinate hzero hODE]
      exact sub_add_cancel t a
    have hvalue : θ (t - a, (a, x)) = (t, Z t) := Prod.ext hclock rfl
    rwa [hvalue] at hd
  have hZeq : EqOn Z (fun t => paths x (projIcc a c hac t)) (Icc a c) := by
    intro t ht
    simp only [paths, ContinuousMap.coe_mk, projIcc_of_mem hac ht, Z]
  constructor
  · apply ((hZsmooth.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval).congr
    simpa only [uIcc_of_le hac] using hZeq
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have heq : (fun s => paths x (projIcc a c hac s)) =ᶠ[𝓝 t] Z := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hZeq (Ioo_subset_Icc_self hs)).symm
    simpa only [← hZeq (Ioo_subset_Icc_self ht)] using
      (hZderiv t).congr_of_eventuallyEq heq

/-- A smooth compactly supported time-dependent field needs no separate
global Lipschitz premise: it produces the same actual prescribed-marginal
path law from its genuine weak equation. -/
theorem exists_path_probability_of_smooth_compact_timeDependent_weak_equation
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure E))
    {b : ℝ × E → E} (hb : ContDiff ℝ ∞ b) (hsupp : HasCompactSupport b)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b) :
    ∃ P : ProbabilityMeasure C(Icc a c, E),
      (∀ t : Icc a c, P.map (fun γ => γ t) = ν t) ∧
      ∀ᵐ γ ∂(P : Measure C(Icc a c, E)),
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a c hac t)) a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c),
          HasDerivAt (fun s => γ (projIcc a c hac s))
            (b (t, γ (projIcc a c hac t))) t := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hb (by simp)
  exact exists_path_probability_of_smooth_timeDependent_weak_equation hac ν hb hL hweak

end SpaceTimeHWI.Kinetic

end
