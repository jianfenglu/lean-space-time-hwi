/-
Literal jointly measurable densities of dominated probability kernels.
-/
module

public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SpaceTimeHWI.Probability.Entropy
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Actual joint Radon–Nikodym density

The real-valued density is the literal `toReal` of Mathlib's jointly
measurable kernel Radon–Nikodym derivative. Slice finiteness is proved
before real conversion is used to recover a measure. Dominated probability
slices give actual integrability, mass one, and equality of measures.

A supplied density is identified separately at every time. These ordinary
providers do not require a jointly measurable supplied representative,
finite entropy, a weak derivative, or finite gradient energy.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountableOrCountablyGenerated T X]

/-- The literal real RN density of a kernel relative to a constant
reference kernel is jointly measurable. Its actual slice identity and
finiteness are proved separately below. -/
theorem measurable_toReal_kernel_rnDeriv_const (κ : Kernel T X) (μ : Measure X) :
    Measurable (fun p : T × X => (κ.rnDeriv (Kernel.const T μ) p.1 p.2).toReal) :=
  (κ.measurable_rnDeriv (Kernel.const T μ)).ennreal_toReal

/-- Per-slice kernel RN finiteness precedes real conversion, and the real
density is exactly the ordinary measure RN density almost everywhere. -/
theorem toReal_kernel_rnDeriv_const_ae_eq
    (κ : Kernel T X) [IsFiniteKernel κ] (μ : Measure X) [IsFiniteMeasure μ] (t : T) :
    (∀ᵐ x ∂μ, κ.rnDeriv (Kernel.const T μ) t x ≠ ∞) ∧
      ((fun x => (κ.rnDeriv (Kernel.const T μ) t x).toReal) =ᵐ[μ]
        fun x => ((κ t).rnDeriv μ x).toReal) := by
  constructor
  · simpa only [Kernel.const_apply] using κ.rnDeriv_ne_top (Kernel.const T μ) (a := t)
  · have heq := κ.rnDeriv_eq_rnDeriv_measure (η := Kernel.const T μ) (a := t)
    simpa only [Kernel.const_apply, Function.comp_def] using heq.fun_comp ENNReal.toReal

/-- Every dominated probability-kernel slice is represented by the
jointly measurable real density. Genuine integrability, mass one, and the
actual measure identity are conclusions, including at every endpoint slice. -/
theorem kernel_density_integrable_mass_withDensity
    (κ : Kernel T X) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (hκ : ∀ t, κ t ≪ μ) (t : T) :
    Integrable (fun x => (κ.rnDeriv (Kernel.const T μ) t x).toReal) μ ∧
      (∫ x, (κ.rnDeriv (Kernel.const T μ) t x).toReal ∂μ) = 1 ∧
      μ.withDensity (fun x => ENNReal.ofReal
        (κ.rnDeriv (Kernel.const T μ) t x).toReal) = κ t := by
  have hfinite := (toReal_kernel_rnDeriv_const_ae_eq κ μ t).1
  have heq := (toReal_kernel_rnDeriv_const_ae_eq κ μ t).2
  have hi : Integrable (fun x => ((κ t).rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  refine ⟨hi.congr heq.symm, ?_, ?_⟩
  · rw [integral_congr_ae heq, Measure.integral_toReal_rnDeriv (hκ t)]
    simp
  · have hr : μ.withDensity (fun x => κ.rnDeriv (Kernel.const T μ) t x) = κ t := by
      simpa only [Kernel.withDensity_apply _ (κ.measurable_rnDeriv (Kernel.const T μ)),
        Kernel.const_apply] using
          (Kernel.withDensity_rnDeriv_eq (κ := κ) (η := Kernel.const T μ) (a := t) (hκ t))
    apply (withDensity_congr_ae ?_).trans hr
    filter_upwards [hfinite] with x hx
    exact ENNReal.ofReal_toReal hx

/-- Every supplied nonnegative real density of a slice agrees with the
literal joint RN representative at that time. No joint measurability of the
supplied family is required for this pointwise-in-time agreement. -/
theorem kernel_density_ae_eq_of_withDensity
    (κ : Kernel T X) [IsFiniteKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (t : T) {g : X → ℝ} (hg : AEMeasurable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hκ : κ t = μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    (fun x => (κ.rnDeriv (Kernel.const T μ) t x).toReal) =ᵐ[μ] g := by
  apply ((toReal_kernel_rnDeriv_const_ae_eq κ μ t).2).trans
  rw [hκ]
  exact toReal_rnDeriv_withDensity_ofReal hg hg0

end SpaceTimeHWI.Probability

end
