/-
All-time closed support and projection of actual characteristic laws.
-/
module

public import SpaceTimeHWI.Kinetic.PathLawCharacteristics
public import SpaceTimeHWI.Kinetic.ContinuityEquationLift
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Closed-graph support at every time

Marginal concentration on a closed set gives one almost-sure event on which
every time lies in that set. Countable dense times and continuity prove the
simultaneous assertion; no uncountable intersection of probability-one sets
is used.

For a smooth closed embedding with a continuous linear left inverse, the
actual lifted characteristic law then projects to a law with all original
marginals and the original characteristic equation. Reconstruction of the
lifted law avoids assuming measurability of the set of absolutely continuous
solutions. These providers require a lifted law already constructed; they
do not assert rough superposition existence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ENNReal Topology ContDiff

namespace SpaceTimeHWI.Kinetic

section ClosedSupport

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- Every marginal concentrated on the same closed set implies simultaneous
all-time path concentration, on one probability-one event. -/
theorem ae_all_time_mem_closed_of_marginals
    {a b : ℝ} (P : ProbabilityMeasure C(Icc a b, E))
    {K : Set E} (hK : IsClosed K)
    (hmarg : ∀ t : Icc a b, ((P.map (fun γ => γ t)) : Measure E) Kᶜ = 0) :
    ∀ᵐ γ ∂(P : Measure C(Icc a b, E)), ∀ t : Icc a b, γ t ∈ K := by
  have htime (t : Icc a b) : ∀ᵐ γ ∂(P : Measure C(Icc a b, E)), γ t ∈ K := by
    have h := hmarg t
    rw [ProbabilityMeasure.map_apply' _ (ContinuousMap.measurable_eval t).aemeasurable
      hK.measurableSet.compl] at h
    exact (ae_iff).2 h
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  have hD : ∀ᵐ γ ∂(P : Measure C(Icc a b, E)), ∀ t ∈ D, γ t ∈ K :=
    (ae_ball_iff hDc).2 (fun t _ => htime t)
  filter_upwards [hD] with γ hγ
  have hsub : closure D ⊆ γ ⁻¹' K :=
    closure_minimal hγ (hK.preimage γ.continuous)
  rw [hDd.closure_eq] at hsub
  exact fun t => hsub (mem_univ t)

end ClosedSupport

section Projection

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A genuine lifted path law with the source marginals and actual lifted
ODE projects to the original all-time marginals and original characteristic
equation. The all-time closed-graph event is derived from those marginals. -/
theorem exists_projected_characteristic_law
    {a b : ℝ} (hab : a ≤ b) (ν : Icc a b → ProbabilityMeasure E)
    {f : E → F} (hf : ContDiff ℝ 1 f) (hemb : IsClosedEmbedding f)
    (π : F →L[ℝ] E) (hπ : Function.LeftInverse π f)
    (B : ℝ × E → E) (P : ProbabilityMeasure C(Icc a b, F))
    (hmarg : ∀ t : Icc a b, P.map (fun γ => γ t) = (ν t).map f)
    (hchar : ∀ᵐ γ ∂(P : Measure C(Icc a b, F)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (({z : ℝ × F | z.2 ∈ range f}).indicator
            (fun z => fderiv ℝ f (π z.2) (B (z.1, π z.2)))
              (t, γ (projIcc a b hab t))) t) :
    (∀ᵐ γ ∂(P : Measure C(Icc a b, F)), ∀ t : Icc a b, γ t ∈ range f) ∧
      ∃ Q : ProbabilityMeasure C(Icc a b, E),
        (∀ t : Icc a b, Q.map (fun γ => γ t) = ν t) ∧
        (∀ᵐ γ ∂(Q : Measure C(Icc a b, E)),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (B (t, γ (projIcc a b hab t))) t) := by
  have hsupport : ∀ᵐ γ ∂(P : Measure C(Icc a b, F)),
      ∀ t : Icc a b, γ t ∈ range f := by
    apply ae_all_time_mem_closed_of_marginals P hemb.isClosed_range
    intro t
    rw [hmarg t, ProbabilityMeasure.map_apply' _ hf.continuous.measurable.aemeasurable
      hemb.isClosed_range.measurableSet.compl]
    have hempty : f ⁻¹' (range f)ᶜ = (∅ : Set E) := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact mem_range_self x
    rw [hempty, measure_empty]
  let project : C(Icc a b, F) → C(Icc a b, E) := π.compLeftContinuous ℝ (Icc a b)
  have hproject : Continuous project := (π.compLeftContinuous ℝ (Icc a b)).continuous
  let lift : C(Icc a b, E) → C(Icc a b, F) := fun γ =>
    ⟨fun t => f (γ t), hf.continuous.comp γ.continuous⟩
  have hlift : Continuous lift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf.continuous.comp continuous_eval
  have hl (γ : C(Icc a b, E)) (t : Icc a b) : lift γ t = f (γ t) := rfl
  have hinv (x : E) : π (f x) = x := hπ x
  let Q : ProbabilityMeasure C(Icc a b, E) := P.map project
  have hmargQ (t : Icc a b) : Q.map (fun γ => γ t) = ν t := by
    apply Subtype.ext
    change ((P : Measure C(Icc a b, F)).map project).map (fun γ => γ t) = _
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hproject.measurable]
    have heval : (P : Measure C(Icc a b, F)).map (fun γ => γ t) =
        (ν t : Measure E).map f := congrArg Subtype.val (hmarg t)
    calc
      _ = ((P : Measure C(Icc a b, F)).map (fun γ => γ t)).map π := by
        rw [Measure.map_map π.continuous.measurable (ContinuousMap.measurable_eval t)]
        rfl
      _ = ((ν t : Measure E).map f).map π := by rw [heval]
      _ = ν t := by
        rw [Measure.map_map π.continuous.measurable hf.continuous.measurable]
        rw [show π ∘ f = id from funext hπ, Measure.map_id]
  have hrec : (Q : Measure C(Icc a b, E)).map lift = P := by
    change ((P : Measure C(Icc a b, F)).map project).map lift = P
    rw [Measure.map_map hlift.measurable hproject.measurable]
    have hid : lift ∘ project =ᵐ[(P : Measure C(Icc a b, F))] id := by
      filter_upwards [hsupport] with γ hγ
      apply ContinuousMap.ext
      intro t
      obtain ⟨x, hx⟩ := hγ t
      change f (π (γ t)) = γ t
      rw [← hx, hπ]
    rw [Measure.map_congr hid, Measure.map_id]
  have hcharQ := ae_of_ae_map hlift.measurable.aemeasurable
    (show ∀ᵐ γ ∂(Q : Measure C(Icc a b, E)).map lift,
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (({z : ℝ × F | z.2 ∈ range f}).indicator
            (fun z => fderiv ℝ f (π z.2) (B (z.1, π z.2)))
              (t, γ (projIcc a b hab t))) t by rw [hrec]; exact hchar)
  have hd (x : E) (v : E) : π (fderiv ℝ f x v) = v := by
    have hder := π.hasFDerivAt.comp x ((hf.differentiable one_ne_zero x).hasFDerivAt)
    have hid : (fun y => π (f y)) = id := funext hπ
    change HasFDerivAt (fun y => π (f y)) (π.comp (fderiv ℝ f x)) x at hder
    rw [hid] at hder
    have heq := hder.unique (hasFDerivAt_id x)
    exact congrArg (fun A : E →L[ℝ] E => A v) heq
  refine ⟨hsupport, Q, hmargQ, ?_⟩
  filter_upwards [hcharQ] with γ hγ
  constructor
  · have hc := π.lipschitzWith.comp_absolutelyContinuousOnInterval hγ.1
    simpa only [Function.comp_def, hl, hinv] using hc
  · filter_upwards [hγ.2] with t ht
    have hp := π.hasFDerivAt.comp_hasDerivAt t ht
    change HasDerivAt (fun s => π (f (γ (projIcc a b hab s))))
      (π (({z : ℝ × F | z.2 ∈ range f}).indicator
        (fun z => fderiv ℝ f (π z.2) (B (z.1, π z.2)))
          (t, f (γ (projIcc a b hab t))))) t at hp
    simp only [hinv, zero_extension_lifted_drift_on_image hπ B, hd] at hp
    exact hp

end Projection

end SpaceTimeHWI.Kinetic

end
