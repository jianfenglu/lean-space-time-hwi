/-
Time-dependent pushforward of actual narrowly continuous probability curves.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Time-dependent occupation pushforward

These ordinary providers use actual Dirac-product laws to derive narrow
continuity under a jointly continuous time-dependent map, then identify
the actual spacetime occupation pushforward. No endpoint identity or path
law is assumed.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ProbabilityTheory Topology

namespace SpaceTimeHWI.Kinetic

section ContinuousMap

variable {S X Y : Type*}
  [TopologicalSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]
  [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Jointly continuous time-dependent maps preserve narrow continuity of
actual probability laws. The product with a Dirac mass makes the varying
map a single continuous pushforward on the product carrier. -/
theorem continuous_probability_map_parameter {ν : S → ProbabilityMeasure X}
    (hν : Continuous ν) {F : S × X → Y} (hF : Continuous F) :
    Continuous (fun t => (ν t).map (fun x => F (t, x))) := by
  have hc : Continuous (fun t => ((diracProba t).prod (ν t)).map F) :=
    (ProbabilityMeasure.continuous_map hF).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk hν))
  have heq (t : S) : ((diracProba t).prod (ν t)).map F =
      (ν t).map (fun x => F (t, x)) := by
    apply Subtype.ext
    change ((Measure.dirac t).prod (ν t : Measure X)).map F =
      (ν t : Measure X).map (fun x => F (t, x))
    rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left]
    rfl
  simpa only [heq] using hc

end ContinuousMap

variable {X Y : Type*}
  [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Time-dependent pushforward of each closed-interval marginal commutes
with the actual occupation measure. The formula uses the genuine time on
the open strip; equality with the clamped kernel time is proved there. -/
theorem occupationMeasure_map_time {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {F : ℝ × X → Y} (hF : Continuous F) :
    let ν' : C(Icc a b, ProbabilityMeasure Y) :=
      ⟨fun t => (ν t).map (fun x => F (t, x)),
        continuous_probability_map_parameter ν.continuous
          (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
    occupationMeasure hab ν' =
      (occupationMeasure hab ν).map (fun z => (z.1, F z)) := by
  dsimp only
  ext s hs
  have hm : Measurable (fun z : ℝ × X => (z.1, F z)) :=
    measurable_fst.prodMk hF.measurable
  rw [occupationMeasure, Measure.compProd_apply hs,
    Measure.map_apply hm hs, occupationMeasure, Measure.compProd_apply (hs.preimage hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  change ((ν (projIcc a b hab t) : Measure X).map
    (fun x => F ((projIcc a b hab t : ℝ), x))) {y | (t, y) ∈ s} = _
  have hFt : Measurable (fun x : X => F ((projIcc a b hab t : ℝ), x)) :=
    hF.measurable.comp (measurable_const.prodMk measurable_id)
  have hst : MeasurableSet {y : Y | (t, y) ∈ s} :=
    hs.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hFt hst]
  simp only [projIcc_of_mem hab ht']
  rw [probabilityCurveKernel_of_mem hab ν ht']
  rfl

end SpaceTimeHWI.Kinetic

end
