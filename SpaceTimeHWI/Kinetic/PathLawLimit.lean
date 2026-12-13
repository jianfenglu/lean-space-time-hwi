/-
Weak limits of actual continuous-path laws and their endpoint defects.
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Linarith

/-!
# Compactness and bounded endpoint-defect limits

These ordinary providers extract an actual path-law subsequence and identify
its prescribed marginal at every closed-interval time. Bounded continuous
spacetime fields then give genuine continuous bounded defect observables.
No rough characteristic support or source superposition existence is assumed
or asserted here. The occupation error estimates needed to identify a rough
drift are separate obligations.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- A tight sequence of actual path laws has a narrowly convergent subsequence. -/
theorem exists_subsequence_continuous_path_law
    {a b : ℝ} (P : ℕ → ProbabilityMeasure C(Icc a b, E))
    (htight : IsTightMeasureSet (range (fun n => (P n : Measure C(Icc a b, E))))) :
    ∃ Q : ProbabilityMeasure C(Icc a b, E), ∃ f : ℕ → ℕ,
      StrictMono f ∧ Tendsto (P ∘ f) atTop (𝓝 Q) := by
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext m
    simp
  obtain ⟨Q, _hQ, f, hf, hlim⟩ := hc.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  exact ⟨Q, f, hf, hlim⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- Weak path-law convergence preserves every prescribed limiting evaluation law. -/
theorem eval_law_eq_of_path_law_limit
    {a b : ℝ} {P : ℕ → ProbabilityMeasure C(Icc a b, E)}
    {Q : ProbabilityMeasure C(Icc a b, E)} (hP : Tendsto P atTop (𝓝 Q))
    (ν : Icc a b → ProbabilityMeasure E)
    (hν : ∀ t, Tendsto (fun n => (P n).map (fun γ : C(Icc a b, E) => γ t))
      atTop (𝓝 (ν t))) :
    ∀ t, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t := by
  intro t
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hP
      (continuous_eval_const t)) (hν t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Prokhorov extraction and actual evaluation convergence construct a limiting
path law with the exact marginal at every time, including both endpoints. -/
theorem exists_subsequence_continuous_path_law_with_marginals
    {a b : ℝ} (P : ℕ → ProbabilityMeasure C(Icc a b, E))
    (htight : IsTightMeasureSet (range (fun n => (P n : Measure C(Icc a b, E)))))
    (ν : Icc a b → ProbabilityMeasure E)
    (hν : ∀ t, Tendsto (fun n => (P n).map (fun γ : C(Icc a b, E) => γ t))
      atTop (𝓝 (ν t))) :
    ∃ Q : ProbabilityMeasure C(Icc a b, E), ∃ f : ℕ → ℕ,
      StrictMono f ∧ Tendsto (P ∘ f) atTop (𝓝 Q) ∧
      ∀ t, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t := by
  obtain ⟨Q, f, hf, hlim⟩ := exists_subsequence_continuous_path_law P htight
  exact ⟨Q, f, hf, hlim, eval_law_eq_of_path_law_limit hlim ν
    (fun t => (hν t).comp hf.tendsto_atTop)⟩

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Integrating a bounded continuous spacetime field along the actual clamped
path is a continuous path observable. -/
theorem continuous_path_integral_boundedContinuous
    {a b : ℝ} (hab : a ≤ b) (B : (ℝ × E) →ᵇ E) (s t : ℝ) :
    Continuous (fun γ : C(Icc a b, E) =>
      ∫ r in s..t, B (r, γ (projIcc a b hab r))) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => ‖B‖)
  · intro γ
    exact (B.continuous.comp
      (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))).aestronglyMeasurable
  · intro γ
    exact Eventually.of_forall fun r _ => B.norm_coe_le_norm _
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun r _ =>
      B.continuous.comp (continuous_const.prodMk (continuous_eval_const _))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The bounded endpoint defect for a bounded continuous field has converging
expectations under an actual weak path-law limit. -/
theorem tendsto_integral_bounded_path_defect
    {a b : ℝ} (hab : a ≤ b) (B : (ℝ × E) →ᵇ E) (s t : Icc a b)
    {P : ℕ → ProbabilityMeasure C(Icc a b, E)} {Q : ProbabilityMeasure C(Icc a b, E)}
    (hP : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => ∫ γ : C(Icc a b, E),
      min 1 ‖γ t - γ s - ∫ r in (s : ℝ)..(t : ℝ), B (r, γ (projIcc a b hab r))‖
      ∂(P n : Measure C(Icc a b, E))) atTop
      (𝓝 (∫ γ : C(Icc a b, E),
        min 1 ‖γ t - γ s - ∫ r in (s : ℝ)..(t : ℝ), B (r, γ (projIcc a b hab r))‖
        ∂(Q : Measure C(Icc a b, E)))) := by
  let F : C(C(Icc a b, E), ℝ) :=
    ⟨fun γ => min 1 ‖γ t - γ s - ∫ r in (s : ℝ)..(t : ℝ),
        B (r, γ (projIcc a b hab r))‖,
      continuous_const.min (((continuous_eval_const t).sub (continuous_eval_const s)).sub
        (continuous_path_integral_boundedContinuous hab B s t)).norm⟩
  have hnonneg (γ : C(Icc a b, E)) : 0 ≤ F γ :=
    le_min zero_le_one (norm_nonneg _)
  have hone (γ : C(Icc a b, E)) : F γ ≤ 1 := min_le_left _ _
  let G : C(Icc a b, E) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound F 1 (by
    intro γ δ
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hnonneg γ, hnonneg δ, hone γ, hone δ])
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).continuousAt.tendsto.comp hP

end SpaceTimeHWI.Kinetic

end
