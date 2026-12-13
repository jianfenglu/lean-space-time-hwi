/-
Actual L2 convergence of normalized convolution kernels.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import SpaceTimeHWI.Analysis.MeasurePreservingAverageL2

/-!
# Strong L2 approximation by actual convolutions

The convolution is the literal kernel integral of translated representatives.
Normalized positive kernels give actual L2 membership, and shrinking support
gives strong convergence. The final theorem applies this to Mathlib's genuine
normalized smooth bump functions, for use in weak-gradient approximation.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Positive normalized convolution kernels preserve actual L2 membership. -/
theorem memLp_convolution_two {k : X → ℝ} {f : X → F}
    (hk : Integrable k) (hkn : ∀ x, 0 ≤ k x) (hmass : ∫ x, k x = 1)
    (hf : MemLp f 2) : MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) 2 := by
  change MemLp (fun x => ∫ y, k y • f (x - y)) 2
  exact memLp_weighted_average (by fun_prop)
    (fun y => measurePreserving_sub_right volume y) hk hkn hmass hf

/-- Shrinking normalized kernels converge strongly to the original actual
L2 function under the ordinary convolution. -/
theorem tendsto_toLp_two_convolution_of_support_tendsto
    {ι : Type*} {l : Filter ι} {k : ι → X → ℝ} {f : X → F}
    (hk : ∀ i, Integrable (k i)) (hf : MemLp f 2)
    (hkn : ∀ i x, 0 ≤ k i x) (hmass : ∀ i, ∫ x, k i x = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 (0 : X)).smallSets) :
    Tendsto (fun i => (memLp_convolution_two (hk i) (hkn i) (hmass i) hf).toLp
      (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) l (𝓝 (hf.toLp f)) := by
  exact tendsto_toLp_two_weighted_average_of_support_tendsto
    (by fun_prop) (fun y => measurePreserving_sub_right volume y)
    (fun x => sub_zero x) hk hf hkn hmass hsupport

/-- Genuine normalized smooth bump functions with shrinking radii give
strong L2 approximation. No smoothness of the original function is assumed. -/
theorem tendsto_toLp_two_bump_convolution
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : X)} {f : X → F}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hf : MemLp f 2) :
    Tendsto (fun i => (memLp_convolution_two (φ i).integrable_normed
        (φ i).nonneg_normed (φ i).integral_normed hf).toLp
      ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) l (𝓝 (hf.toLp f)) :=
  tendsto_toLp_two_convolution_of_support_tendsto
    (fun i => (φ i).integrable_normed) hf (fun i => (φ i).nonneg_normed)
    (fun i => (φ i).integral_normed) (ContDiffBump.tendsto_support_normed_smallSets hφ)

end SpaceTimeHWI.Analysis

end
