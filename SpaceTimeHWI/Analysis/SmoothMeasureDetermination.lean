/-
Probability measures are determined by genuine compact smooth tests.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Determination by compact smooth tests

This ordinary provider derives equality of actual probability measures
from equality on the exact compact smooth tests used by the weak equation.
Support-preserving smooth approximation supplies the full compact
continuous test class.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace SpaceTimeHWI.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual probability measures agreeing on every compact smooth real test
agree as measures. No density or absolute-continuity assumption is needed. -/
theorem measure_eq_of_integral_testFunction_eq
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ φ : 𝓓(⊤, ℝ), (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨g, hg, happrox, hsupp⟩ :=
    f.continuous.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε / 2)
      continuous_const (fun _ => half_pos hε)
  have hgsupp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
      (hsupp.trans (subset_tsupport f))
  let φ : 𝓓(⊤, ℝ) :=
    { toFun := g
      contDiff' := hg
      hasCompactSupport' := hgsupp
      tsupport_subset' := subset_univ _ }
  have hμf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hνf : Integrable f ν := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hμg : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hgsupp
  have hνg : Integrable g ν := hg.continuous.integrable_of_hasCompactSupport hgsupp
  have hμerr : dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub hμf hμg]
    have hb : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε / 2 := by
      filter_upwards with x
      rw [← dist_eq_norm, dist_comm]
      exact (happrox x).le
    simpa using norm_integral_le_of_norm_le_const hb
  have hνerr : dist (∫ x, g x ∂ν) (∫ x, f x ∂ν) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub hνg hνf]
    have hb : ∀ᵐ x ∂ν, ‖g x - f x‖ ≤ ε / 2 := by
      filter_upwards with x
      rw [← dist_eq_norm]
      exact (happrox x).le
    simpa using norm_integral_le_of_norm_le_const hb
  have hg_eq : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := heq φ
  calc
    dist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤
        dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) +
          dist (∫ x, g x ∂μ) (∫ x, f x ∂ν) := dist_triangle _ _ _
    _ = dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) +
          dist (∫ x, g x ∂ν) (∫ x, f x ∂ν) := by rw [hg_eq]
    _ ≤ ε / 2 + ε / 2 := add_le_add hμerr hνerr
    _ = ε := add_halves ε

end SpaceTimeHWI.Analysis

end
