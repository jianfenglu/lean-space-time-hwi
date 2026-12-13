/-
Actual action along continuous trajectories and their evaluation marginals.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Transferring finite action to almost every path

Tonelli's identity equates the expected path integral with the time integral
against the actual evaluation marginals. Finite marginal action then yields
square-integrable controls along almost every continuous path. The probability
law is real input data; its existence is not asserted by this packet.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Transport

variable {I E : Type*} [TopologicalSpace I] [LocallyCompactSpace I]
  [SecondCountableTopology I]
  [MeasurableSpace I] [BorelSpace I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Evaluation along a continuous path is jointly measurable with time.
The observable may be only Borel measurable in time and state. -/
theorem measurable_path_observable {F : Type*} [MeasurableSpace F]
    {A : I × E → F} (hA : Measurable A) :
    Measurable (fun p : C(I, E) × I => A (p.2, p.1 p.2)) := by
  have he : Continuous (fun p : C(I, E) × I => p.1 p.2) := by fun_prop
  exact hA.comp (measurable_snd.prodMk he.measurable)

/-- Expected nonnegative path integrals equal integrals against the actual
evaluation laws. Infinite values are retained on both sides. -/
theorem lintegral_path_eq_lintegral_eval_law (τ : Measure I) [SFinite τ]
    (P : ProbabilityMeasure C(I, E)) {A : I × E → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ Z : C(I, E), ∫⁻ t, A (t, Z t) ∂τ ∂(P : Measure C(I, E))) =
      ∫⁻ t, ∫⁻ z, A (t, z) ∂(P.map (fun Z : C(I, E) => Z t) : Measure E) ∂τ := by
  rw [lintegral_lintegral_swap (measurable_path_observable hA).aemeasurable]
  apply lintegral_congr
  intro t
  rw [ProbabilityMeasure.toMeasure_map]
  have hAt : Measurable (fun z : E => A (t, z)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_map hAt (ContinuousMap.measurable_eval t)).symm

/-- Finite time-integrated marginal action gives finite path action almost
surely, without assuming the conclusion as a pathwise hypothesis. -/
theorem ae_lintegral_path_lt_top (τ : Measure I) [SFinite τ]
    (P : ProbabilityMeasure C(I, E)) {A : I × E → ℝ≥0∞} (hA : Measurable A)
    (hfinite : (∫⁻ t, ∫⁻ z, A (t, z)
      ∂(P.map (fun Z : C(I, E) => Z t) : Measure E) ∂τ) ≠ ⊤) :
    ∀ᵐ Z : C(I, E) ∂(P : Measure C(I, E)), (∫⁻ t, A (t, Z t) ∂τ) < ⊤ := by
  apply ae_lt_top (measurable_path_observable hA).lintegral_prod_right
  rwa [lintegral_path_eq_lintegral_eval_law τ P hA]

/-- Finite actual quadratic action yields L2 control on almost every path.
The control itself can be merely Borel measurable. -/
theorem ae_memLp_two_path_control {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (τ : Measure I) [SFinite τ] (P : ProbabilityMeasure C(I, E))
    {A : I × E → V} (hA : Measurable A)
    (hfinite : (∫⁻ t, ∫⁻ z, ‖A (t, z)‖ₑ ^ 2
      ∂(P.map (fun Z : C(I, E) => Z t) : Measure E) ∂τ) ≠ ⊤) :
    ∀ᵐ Z : C(I, E) ∂(P : Measure C(I, E)), MemLp (fun t => A (t, Z t)) 2 τ := by
  have hq : Measurable (fun p => ‖A p‖ₑ ^ 2) := by fun_prop
  filter_upwards [ae_lintegral_path_lt_top τ P hq hfinite] with Z hZ
  have hm : Measurable (fun t => A (t, Z t)) :=
    hA.comp (measurable_id.prodMk Z.continuous.measurable)
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hm.aestronglyMeasurable).2
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hZ

end SpaceTimeHWI.Transport

end
