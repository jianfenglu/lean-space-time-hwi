/-
Actual spatial current pairing supplied by finite occupation control action.
-/
module

public import SpaceTimeHWI.Analysis.GalileanCurrentPairing
public import SpaceTimeHWI.Kinetic.ControlledDrift
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Spatial pairing on one full-measure set of source times

Finite actual occupation action first gives an integrable control. Kernel
Fubini then gives a single full-measure set of times whose original control
slice is integrable. Continuity of the potential gradient supplies the
remaining local force integrability at each such time.

The actual compact kernel adjoint identity therefore holds for every compact
C1 spatial test on this same set of times. This permits the test to depend
on the genuinely smoothed density later; no uncountable intersection of
exceptional time sets is used.

This ordinary provider identifies the raw moving-kernel expression. The
actual weak continuity equation supplies its role as a time derivative in
a separate theorem. No time-slice PDE or nonlinear renormalization identity
is included as a premise or claimed as a conclusion here.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ContDiff Distributions

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Finite actual occupation action gives a single full-measure set of
times on which every compact spatial test has the genuine raw-kernel
current identity. The acceleration is derived as `A-gradient U`, and only
local force integrability is used. This is the spatial identity to combine
with the already proved time chain from the actual weak equation. -/
theorem ae_galilean_kernel_spatial_current_of_action
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {U : V → ℝ} (hU : ContDiff ℝ 1 U)
    {A : Z → V} (hA : Measurable A)
    (hfinite : (∫⁻ q, ENNReal.ofReal (‖A q‖ ^ 2)
      ∂occupationMeasure hac ν) < ⊤)
    {k : P → ℝ} (hk : ContDiff ℝ 1 k) (hck : HasCompactSupport k) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ φ : P → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      let R : P → ℝ := fun z => ∫ y,
        k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
          ∂probabilityCurveKernel hac ν t
      let M : P → V := fun z => ∫ y,
        k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) •
          (-gradient U y.1 + A (t, y)) ∂probabilityCurveKernel hac ν t
      Integrable (fun z : P => φ z * ∫ y,
        fderiv ℝ (fun q : Z =>
          k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
          (t, y) (1, (y.2, -gradient U y.1 + A (t, y)))
            ∂probabilityCurveKernel hac ν t) volume ∧
      Integrable (fun z : P => R z * fderiv ℝ φ z (z.2, 0) +
        fderiv ℝ φ z (0, M z)) volume ∧
      (∫ z, φ z * ∫ y,
        fderiv ℝ (fun q : Z =>
          k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
          (t, y) (1, (y.2, -gradient U y.1 + A (t, y)))
            ∂probabilityCurveKernel hac ν t) =
        ∫ z, R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z) := by
  have hi : Integrable A (occupationMeasure hac ν) :=
    integrable_of_quadratic_action hA hfinite
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo a c),
      Integrable (fun y => A (t, y)) (probabilityCurveKernel hac ν t) :=
    (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv one_ne_zero)
  filter_upwards [hslice] with t ht
  have hB : LocallyIntegrable (fun y : P => -gradient U y.1 + A (t, y))
      (probabilityCurveKernel hac ν t) :=
    (hgrad.comp continuous_fst).neg.locallyIntegrable.add ht.locallyIntegrable
  intro φ hφ hcφ
  exact Analysis.integral_galilean_kernel_time_derivative_eq_averaged_current
    hB hk hck hφ hcφ t

end SpaceTimeHWI.Kinetic

end
