/-
Narrowly continuous laws tested against genuinely moving compact tests.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-!
# Moving observables under narrow continuity

Integration is jointly continuous when the actual probability law varies
narrowly and the bounded continuous observable varies in its uniform norm.
Smooth compact spacetime tests supply such families automatically, by a
proved global Lipschitz bound and actual time sections.

This gives the time-continuity input for a compact moving-test weak
derivative argument. It does not assume an endpoint identity, a path law, or
pointwise time regularity of an original density.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff Distributions BoundedContinuousFunction NNReal

namespace SpaceTimeHWI.Analysis

/-- Narrow variation of the law and uniform-norm variation of an actual
bounded continuous test imply continuity of its actual integral. -/
theorem continuous_integral_moving_boundedContinuousFunction
    {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : I → ProbabilityMeasure X} (hν : Continuous ν)
    {f : I → X →ᵇ ℝ} (hf : Continuous f) :
    Continuous (fun i => ∫ x, f i x ∂(ν i : Measure X)) := by
  rw [continuous_iff_continuousAt]
  intro i
  change Tendsto (fun j => ∫ x, f j x ∂(ν j : Measure X))
    (𝓝 i) (𝓝 (∫ x, f i x ∂(ν i : Measure X)))
  have hnorm : Tendsto (fun j => ‖f j - f i‖) (𝓝 i) (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_self, norm_zero] using
      ((hf.sub (continuous_const : Continuous (fun _ : I => f i))).norm.tendsto i)
  have herr : Tendsto (fun j => ∫ x, (f j - f i) x ∂(ν j : Measure X))
      (𝓝 i) (𝓝 0) :=
    squeeze_zero_norm (fun j => (f j - f i).norm_integral_le_norm (ν j)) hnorm
  have hfixed : Tendsto (fun j => ∫ x, f i x ∂(ν j : Measure X))
      (𝓝 i) (𝓝 (∫ x, f i x ∂(ν i : Measure X))) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f i)).comp hν).tendsto i
  have hsum := herr.add hfixed
  simp only [zero_add] at hsum
  convert hsum using 1
  ext j
  change (∫ x, f j x ∂(ν j : Measure X)) =
    (∫ x, f j x - f i x ∂(ν j : Measure X)) + ∫ x, f i x ∂(ν j : Measure X)
  rw [integral_sub ((f j).integrable (ν j)) ((f i).integrable (ν j))]
  ring

/-- Actual smooth compact spacetime tests can move with time under a narrowly
continuous probability curve. The uniform-norm continuity of their time
sections is proved, not required as an extra premise. -/
theorem continuous_integral_moving_test
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {ν : ℝ → ProbabilityMeasure X} (hν : Continuous ν)
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ)) :
    Continuous (fun t => ∫ x, Φ (t, x) ∂(ν t : Measure X)) := by
  let f (t : ℝ) : X →ᵇ ℝ :=
    (Φ : (ℝ × X) →ᵇ ℝ).compContinuous
      ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    Φ.hasCompactSupport Φ.contDiff (by simp)
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (BoundedContinuousFunction.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).2
    intro x
    change dist (Φ (s, x)) (Φ (t, x)) ≤ (K : ℝ) * dist s t
    simpa only [dist_prod_same_right] using hK.dist_le_mul (s, x) (t, x)
  exact continuous_integral_moving_boundedContinuousFunction hν hf.continuous

end SpaceTimeHWI.Analysis

end
