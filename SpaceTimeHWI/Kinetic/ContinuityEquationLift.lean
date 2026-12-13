/-
Pushforward of actual weak continuity equations under smooth proper embeddings.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Holder

/-!
# Lifting the actual distributional equation

These ordinary providers push forward a locally integrable current under a
smooth closed embedding. Properness supplies compact test pullbacks and the
local integrability of the pushed current. A continuous inverse projection
then gives an explicit Borel drift, extended by zero away from the closed
image. The occupation law is the actual pushforward of each probability law.

No endpoint test identity, trajectory law, or superposition theorem is assumed
or asserted. The source energy embedding supplies the geometric hypotheses.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped Distributions ContDiff Topology ProbabilityTheory

namespace SpaceTimeHWI.Kinetic

section ClosedEmbedding

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Local integrability of a pushed current is derived from properness and
the bounded derivative on each compact preimage. -/
theorem locallyIntegrableOn_map_current {Ω : Opens X} {Ω' : Opens Y}
    {μ : Measure X} {J : X → X} {J' : Y → Y} {f : X → Y}
    (hf : ContDiff ℝ 1 f) (hemb : IsClosedEmbedding f)
    (hΩ : f ⁻¹' (Ω' : Set Y) = (Ω : Set X))
    (hJ : LocallyIntegrableOn J Ω μ)
    (hpush : ∀ x ∈ Ω, J' (f x) = fderiv ℝ f x (J x)) :
    LocallyIntegrableOn J' Ω' (μ.map f) := by
  rw [locallyIntegrableOn_iff Ω'.isOpen.isLocallyClosed]
  intro k hkΩ hk
  rw [hemb.measurableEmbedding.integrableOn_map_iff]
  have hpre : IsCompact (f ⁻¹' k) := hemb.isProperMap.isCompact_preimage hk
  have hpreΩ : f ⁻¹' k ⊆ (Ω : Set X) := by
    intro x hx
    rw [← hΩ]
    exact hkΩ hx
  have hi : IntegrableOn J (f ⁻¹' k) μ := hJ.integrableOn_compact_subset hpreΩ hpre
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hpre.exists_bound_of_continuousOn hdf.continuousOn
  have hpre_meas : MeasurableSet (f ⁻¹' k) := hpre.measurableSet
  have hbound : ∀ᵐ x ∂μ.restrict (f ⁻¹' k), ‖fderiv ℝ f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hpre_meas] with x hx
    exact hC x hx
  have hderivJ : IntegrableOn (fun x => fderiv ℝ f x (J x)) (f ⁻¹' k) μ :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).integrable_of_bilin_of_bdd_left C
      hdf.aestronglyMeasurable hbound hi
  apply hderivJ.congr
  filter_upwards [ae_restrict_mem hpre_meas] with x hx
  exact (hpush x (hpreΩ hx)).symm

/-- A smooth closed embedding transports the true compact-test divergence
identity. The target local integrability is proved, not assumed. -/
theorem hasWeakDivergenceZero_map_current {Ω : Opens X} {Ω' : Opens Y}
    {μ : Measure X} {J : X → X} {J' : Y → Y} {f : X → Y}
    (hf : ContDiff ℝ ∞ f) (hemb : IsClosedEmbedding f)
    (hΩ : f ⁻¹' (Ω' : Set Y) = (Ω : Set X))
    (h : Analysis.HasWeakDivergenceZero Ω μ J)
    (hpush : ∀ x ∈ Ω, J' (f x) = fderiv ℝ f x (J x)) :
    Analysis.HasWeakDivergenceZero Ω' (μ.map f) J' := by
  refine ⟨locallyIntegrableOn_map_current (hf.of_le (by simp)) hemb hΩ h.1 hpush, ?_⟩
  intro φ
  let ψ : 𝓓(Ω, ℝ) :=
    { toFun := fun x => φ (f x)
      contDiff' := φ.contDiff.comp hf
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (hemb.isProperMap.isCompact_preimage φ.hasCompactSupport)
        (fun x hx => subset_tsupport φ hx)
      tsupport_subset' := by
        intro x hx
        rw [← hΩ]
        exact φ.tsupport_subset (tsupport_comp_subset_preimage φ hf.continuous hx) }
  have hchain (x : X) : fderiv ℝ ψ x (J x) =
      fderiv ℝ φ (f x) (fderiv ℝ f x (J x)) := by
    change fderiv ℝ ((φ : Y → ℝ) ∘ f) x (J x) = _
    rw [fderiv_comp x (φ.contDiff.differentiable (by simp)).differentiableAt
      (hf.differentiable (by simp)).differentiableAt]
    rfl
  rw [hemb.setIntegral_map (Ω' : Set Y), hΩ]
  calc
    (∫ x in Ω, fderiv ℝ φ (f x) (J' (f x)) ∂μ) =
        ∫ x in Ω, fderiv ℝ ψ x (J x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [hpush x hx, hchain]
    _ = 0 := h.2 ψ

end ClosedEmbedding

section ProbabilityCurves

variable {X Y : Type*}
  [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward of every actual time law commutes with the actual occupation
measure. Narrow continuity of the target curve is supplied by the continuous map. -/
theorem occupationMeasure_map {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {f : X → Y} (hf : Continuous f) :
    let ν' : C(Icc a b, ProbabilityMeasure Y) :=
      ⟨fun t => (ν t).map f, (ProbabilityMeasure.continuous_map hf).comp ν.continuous⟩
    occupationMeasure hab ν' =
      (occupationMeasure hab ν).map (fun z => (z.1, f z.2)) := by
  dsimp only
  ext s hs
  have hm : Measurable (fun z : ℝ × X => (z.1, f z.2)) :=
    measurable_fst.prodMk (hf.measurable.comp measurable_snd)
  rw [occupationMeasure, Measure.compProd_apply hs,
    Measure.map_apply hm hs, occupationMeasure, Measure.compProd_apply (hs.preimage hm)]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun t => by
    change ((ν (projIcc a b hab t) : Measure X).map f) {y | (t, y) ∈ s} = _
    have hst : MeasurableSet {y : Y | (t, y) ∈ s} := measurable_prodMk_left hs
    rw [Measure.map_apply hf.measurable hst]
    rfl

end ProbabilityCurves

section ZeroExtension

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The literal lifted drift, extended by zero away from a closed image, is
jointly Borel. No measurable selection of an inverse is needed. -/
theorem measurable_zero_extension_lifted_drift {f : X → Y} {π : Y → X}
    {b : ℝ × X → X} (hf : ContDiff ℝ 1 f) (hemb : IsClosedEmbedding f)
    (hπ : Continuous π) (hb : Measurable b) :
    Measurable (({z : ℝ × Y | z.2 ∈ range f}).indicator
      (fun z => fderiv ℝ f (π z.2) (b (z.1, π z.2)))) := by
  have hp : Measurable (fun z : ℝ × Y => (π z.2, b (z.1, π z.2))) :=
    (hπ.measurable.comp measurable_snd).prodMk
      (hb.comp (measurable_fst.prodMk (hπ.measurable.comp measurable_snd)))
  exact ((hf.continuous_fderiv_apply one_ne_zero).measurable.comp hp).indicator
    (hemb.isClosed_range.measurableSet.preimage measurable_snd)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] in
/-- On the embedded image the zero extension is exactly the derivative applied
to the original drift, using the literal inverse projection. -/
theorem zero_extension_lifted_drift_on_image {f : X → Y} {π : Y → X}
    (hπ : Function.LeftInverse π f) (b : ℝ × X → X) (t : ℝ) (x : X) :
    ({z : ℝ × Y | z.2 ∈ range f}).indicator
      (fun z => fderiv ℝ f (π z.2) (b (z.1, π z.2))) (t, f x) =
      fderiv ℝ f x (b (t, x)) := by
  rw [indicator_of_mem (show (t, f x) ∈ {z : ℝ × Y | z.2 ∈ range f} from
    mem_range_self x)]
  simp only [hπ x]

end ZeroExtension

section ContinuityEquation

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The literal zero-extended lifted drift solves the continuity equation on
the same open time interval. Local integrability follows from the original
equation and properness; no endpoint identity is used. -/
theorem hasWeakContinuityEquation_lift (a c : ℝ)
    {η : Measure (ℝ × X)} {b : ℝ × X → X} {f : X → Y} {π : Y → X}
    (hf : ContDiff ℝ ∞ f) (hemb : IsClosedEmbedding f)
    (hπ : Function.LeftInverse π f)
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩ η b) :
    HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set Y), isOpen_Ioo.prod isOpen_univ⟩
      (η.map (fun z => (z.1, f z.2)))
      (({z : ℝ × Y | z.2 ∈ range f}).indicator
        (fun z => fderiv ℝ f (π z.2) (b (z.1, π z.2)))) := by
  have hF : ContDiff ℝ ∞ (fun z : ℝ × X => (z.1, f z.2)) :=
    contDiff_fst.prodMk (hf.comp contDiff_snd)
  have hFemb : IsClosedEmbedding (fun z : ℝ × X => (z.1, f z.2)) :=
    (show IsClosedEmbedding (id : ℝ → ℝ) from .id).prodMap hemb
  apply hasWeakDivergenceZero_map_current hF hFemb rfl h
  rintro ⟨t, x⟩ _htx
  change (1, ({z : ℝ × Y | z.2 ∈ range f}).indicator
      (fun z => fderiv ℝ f (π z.2) (b (z.1, π z.2))) (t, f x)) = _
  rw [zero_extension_lifted_drift_on_image hπ b t x]
  have hd : HasFDerivAt (fun z : ℝ × X => (z.1, f z.2))
      ((ContinuousLinearMap.fst ℝ ℝ X).prod
        ((fderiv ℝ f x).comp (ContinuousLinearMap.snd ℝ ℝ X))) (t, x) :=
    hasFDerivAt_fst.prodMk
      ((hf.differentiable (by simp) x).hasFDerivAt.comp (t, x) hasFDerivAt_snd)
  rw [hd.fderiv]
  rfl

/-- For an actual narrow probability curve, the lifted occupation equation
uses the actual time marginals pushed forward by the embedding. Its drift is
jointly Borel and is zero off the closed image. -/
theorem probabilityCurve_weakContinuityEquation_lift {a c : ℝ} (hac : a ≤ c)
    (ν : C(Icc a c, ProbabilityMeasure X))
    {b : ℝ × X → X} {f : X → Y} {π : Y → X}
    (hf : ContDiff ℝ ∞ f) (hemb : IsClosedEmbedding f)
    (hπ_cont : Continuous π) (hπ : Function.LeftInverse π f) (hb : Measurable b)
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩ (occupationMeasure hac ν) b) :
    let ν' : C(Icc a c, ProbabilityMeasure Y) :=
      ⟨fun t => (ν t).map f, (ProbabilityMeasure.continuous_map hf.continuous).comp ν.continuous⟩
    let b' := ({z : ℝ × Y | z.2 ∈ range f}).indicator
      (fun z => fderiv ℝ f (π z.2) (b (z.1, π z.2)))
    Measurable b' ∧ HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set Y), isOpen_Ioo.prod isOpen_univ⟩ (occupationMeasure hac ν') b' := by
  dsimp only
  refine ⟨measurable_zero_extension_lifted_drift (hf.of_le (by simp)) hemb hπ_cont hb, ?_⟩
  rw [occupationMeasure_map hac ν hf.continuous]
  exact hasWeakContinuityEquation_lift a c hf hemb hπ h

end ContinuityEquation

end SpaceTimeHWI.Kinetic

end
