/-
Wasserstein continuity of actual continuous-path marginals.
-/
module

public import SpaceTimeHWI.Transport.PushforwardL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Marginals of a continuous-path law

For an actual probability law on continuous paths on a compact time space,
an integrable squared supremum radius gives finite second moments and full
Wasserstein continuity of the evaluation laws. The proof constructs the
common-trajectory coupling and applies dominated convergence.

A closed interval is a permitted time space, so its endpoints are included.
These ordinary theorems do not construct a superposition law or assume that
the prescribed solution curve already has the asserted Wasserstein continuity.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {I E : Type*} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The actual evaluation variable has finite quadratic moment, dominated
by the squared supremum norm on continuous paths. -/
theorem memLp_two_eval_of_path_radius (P : ProbabilityMeasure C(I, E))
    (hP : (∫⁻ Z, ‖Z‖ₑ ^ 2 ∂(P : Measure C(I, E))) ≠ ⊤) (t : I) :
    MemLp (fun Z : C(I, E) => Z t) 2 (P : Measure C(I, E)) := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) (ContinuousMap.measurable_eval t).aestronglyMeasurable).2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply lt_of_le_of_lt (lintegral_mono fun Z => ?_) (lt_top_iff_ne_top.mpr hP)
  exact pow_le_pow_left' (eNorm_le_iff_norm_le.mpr (Z.norm_coe_le_norm t)) 2

/-- Every evaluation marginal has a genuine finite second moment. -/
theorem memLp_id_two_eval_law (P : ProbabilityMeasure C(I, E))
    (hP : (∫⁻ Z, ‖Z‖ₑ ^ 2 ∂(P : Measure C(I, E))) ≠ ⊤) (t : I) :
    MemLp id 2 (P.map (fun Z : C(I, E) => Z t) : Measure E) :=
  memLp_id_map_two P (ContinuousMap.measurable_eval t)
    (memLp_two_eval_of_path_radius P hP t)

variable [FirstCountableTopology I]

/-- Evaluation of continuous paths is continuous in actual L2 whenever
the squared supremum radius is integrable under the path law. -/
theorem tendsto_eLpNorm_two_eval_sub (P : ProbabilityMeasure C(I, E))
    (hP : (∫⁻ Z, ‖Z‖ₑ ^ 2 ∂(P : Measure C(I, E))) ≠ ⊤) (t : I) :
    Tendsto (fun s => eLpNorm (fun Z : C(I, E) => Z s - Z t)
      2 (P : Measure C(I, E))) (𝓝 t) (𝓝 0) := by
  have hdom (s : I) (Z : C(I, E)) :
      ‖Z s - Z t‖ₑ ^ 2 ≤ 4 * ‖Z‖ₑ ^ 2 := by
    have h : ‖Z s - Z t‖ ≤ 2 * ‖Z‖ := by
      simpa only [dist_eq_norm] using Z.dist_le_two_norm s t
    have he : ‖Z s - Z t‖ₑ ≤ 2 * ‖Z‖ₑ := by
      simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
        ofReal_norm] using ENNReal.ofReal_le_ofReal h
    simpa only [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using
      pow_le_pow_left' he 2
  have hb : (∫⁻ Z : C(I, E), 4 * ‖Z‖ₑ ^ 2 ∂(P : Measure C(I, E))) ≠ ⊤ := by
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_ne_top (by norm_num) hP
  have hlim : Tendsto (fun s => ∫⁻ Z : C(I, E), ‖Z s - Z t‖ₑ ^ 2
      ∂(P : Measure C(I, E))) (𝓝 t) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (fun Z : C(I, E) => 4 * ‖Z‖ₑ ^ 2)
      (Eventually.of_forall fun s => by fun_prop)
      (Eventually.of_forall fun s => Eventually.of_forall (hdom s)) hb
      (Eventually.of_forall fun Z : C(I, E) => by
        have hc : Continuous (fun s => ‖Z s - Z t‖ₑ ^ 2) := by fun_prop
        simpa using hc.tendsto t)
    simpa using h
  have hnorm (s : I) : eLpNorm (fun Z : C(I, E) => Z s - Z t)
      2 (P : Measure C(I, E)) =
      (∫⁻ Z : C(I, E), ‖Z s - Z t‖ₑ ^ 2 ∂(P : Measure C(I, E))) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun Z : C(I, E) => Z s - Z t)
      (p := 2)
      (by norm_num) (by norm_num)
      (((ContinuousMap.measurable_eval s).sub
        (ContinuousMap.measurable_eval t)).aestronglyMeasurable)]
    norm_num
  simpa only [hnorm, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    hlim.ennrpow_const (1 / 2)

/-- Marginals of the actual path law are Wasserstein continuous at every
time in the compact time space, including endpoints of a closed interval. -/
theorem tendsto_wasserstein_two_eval_law (P : ProbabilityMeasure C(I, E))
    (hP : (∫⁻ Z, ‖Z‖ₑ ^ 2 ∂(P : Measure C(I, E))) ≠ ⊤) (t : I) :
    Tendsto (fun s => wasserstein 2
      (P.map (fun Z : C(I, E) => Z s)) (P.map (fun Z : C(I, E) => Z t)))
      (𝓝 t) (𝓝 0) :=
  tendsto_wasserstein_two_map_of_eLpNorm P
    (fun s => ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval t)
    (tendsto_eLpNorm_two_eval_sub P hP t)

end SpaceTimeHWI.Transport

end
