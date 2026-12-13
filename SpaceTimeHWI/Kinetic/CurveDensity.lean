/-
Actual joint density of a dominated narrowly continuous probability curve.
-/
module

public import SpaceTimeHWI.Probability.KernelDensity
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation

/-!
# Joint density without a joint-representative assumption

The actual probability curve is extended by the interval projection. Its
kernel Radon–Nikodym derivative against the constant reference law gives
a jointly measurable nonnegative density, with genuine integrability,
normalization, and equality of laws at every extended time. Every supplied
original normalized density is recovered almost everywhere at its own
prescribed time, including both endpoints.

The input density family need not itself be jointly measurable. This is
an ordinary representative theorem, not a definition of source Fisher
information or a finite-energy assertion.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace SpaceTimeHWI.Kinetic

/-- A dominated narrow probability curve with prescribed nonnegative
normalized densities has a literal jointly measurable RN density agreeing
with every original density, including both endpoints. No joint
measurability of the originally supplied density family is assumed. -/
theorem narrow_curve_joint_density
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure X))
    (μ : Measure X) [IsFiniteMeasure μ]
    (g : Icc a b → X → ℝ)
    (hg0 : ∀ s, ∀ᵐ x ∂μ, 0 ≤ g s x)
    (hmass : ∀ s, (∫ x, g s x ∂μ) = 1)
    (hν : ∀ s, (ν s : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (g s x))) :
    let κ := probabilityCurveKernel hab ν
    let f : ℝ × X → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    Measurable f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ t, Integrable (fun x => f (t, x)) μ ∧ (∫ x, f (t, x) ∂μ) = 1 ∧
        μ.withDensity (fun x => ENNReal.ofReal (f (t, x))) = κ t) ∧
      ∀ s : Icc a b, (fun x => f (s.1, x)) =ᵐ[μ] g s := by
  intro κ f
  have hκ (t : ℝ) : κ t ≪ μ := by
    change (ν (projIcc a b hab t) : Measure X) ≪ μ
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨Probability.measurable_toReal_kernel_rnDeriv_const κ μ,
    fun _ => ENNReal.toReal_nonneg,
    Probability.kernel_density_integrable_mass_withDensity κ μ hκ, ?_⟩
  intro s
  apply Probability.kernel_density_ae_eq_of_withDensity κ μ s.1
    (integrable_of_integral_eq_one (hmass s)).aemeasurable (hg0 s)
  rw [probabilityCurveKernel_of_mem hab ν s.2]
  exact hν s

end SpaceTimeHWI.Kinetic

end
