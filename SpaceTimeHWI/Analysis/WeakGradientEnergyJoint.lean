/-
A genuine joint weighted L2 gradient from finite integrated weak energy.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradientEnergyLSC
import SpaceTimeHWI.Analysis.WeakGradientJoint
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Finite integrated energy constructs the joint gradient

The full extended weak-gradient carrier is first proved measurable using
its genuine weighted L2 domain. Finiteness of its time integral then gives
actual weak derivatives at almost every time. The scalar-input construction
provides one jointly strongly measurable representative of these derivatives.
Tonelli and the actual carrier identity prove its product L2 membership and
the exact equality of joint squared norm with integrated energy.

No jointly measurable choice of original gradients, slice weak-derivative
existence, or energy-measurability premise is assumed. Values on exceptional
times do not redefine the full extended carrier. Positive continuity of the
reference weight is an explicit ordinary analytic domain, to be derived
from the actual Gibbs data in source applications.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {T X V : Type*} [MeasurableSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V]

/-- A finite integral of the full extended carrier constructs a genuine
jointly strongly measurable gradient with finite product L2 norm. Its joint
squared norm equals the integral of the carrier. Slice existence, energy
measurability, and measurable gradient selection are all proved rather than
assumed. No finite total time measure or reference mass is required. -/
theorem exists_joint_memLp_weakGradient_of_finite_energy
    {w : X → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (L : V →L[ℝ] X) {τ : Measure T} {u : T × X → ℝ}
    (hu : AEStronglyMeasurable u
      (τ.prod (volume.withDensity (fun x => ENNReal.ofReal (w x)))))
    (hmem : ∀ t, MemLp (fun x => u (t, x)) 2
      (volume.withDensity (fun x => ENNReal.ofReal (w x))))
    (hfinite : (∫⁻ t, weakGradientEnergy
      (volume.withDensity (fun x => ENNReal.ofReal (w x)))
      (withDensity_absolutelyContinuous volume _) L (fun x => u (t, x)) ∂τ) < ∞) :
    ∃ H : T × X → V, StronglyMeasurable H ∧
      (∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens X) L
        (fun x => u (t, x)) (fun x => H (t, x))) ∧
      MemLp H 2 (τ.prod (volume.withDensity (fun x => ENNReal.ofReal (w x)))) ∧
      (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2)
        ∂τ.prod (volume.withDensity (fun x => ENNReal.ofReal (w x)))) =
        ∫⁻ t, weakGradientEnergy
          (volume.withDensity (fun x => ENNReal.ofReal (w x)))
          (withDensity_absolutelyContinuous volume _) L (fun x => u (t, x)) ∂τ := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hback : volume ≪ μ := withDensity_absolutelyContinuous'
    hw.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw0 x)).ne')
  have hemeas := aemeasurable_weakGradientEnergy_sections τ hw hw0 L hu hmem
  have hefinite : ∀ᵐ t ∂τ, weakGradientEnergy μ hμ L (fun x => u (t, x)) < ∞ :=
    ae_lt_top' hemeas hfinite.ne
  have hex : ∀ᵐ t ∂τ, ∃ G : X → V,
      HasWeakGradientAlong (⊤ : Opens X) L (fun x => u (t, x)) G := by
    filter_upwards [hefinite] with t ht
    obtain ⟨G, hG, _⟩ := (weakGradientEnergy_lt_top_iff μ hμ L _).mp ht
    exact ⟨G, hG⟩
  have huvol : AEStronglyMeasurable u (τ.prod volume) :=
    hu.mono_ac (Measure.AbsolutelyContinuous.rfl.prod hback)
  obtain ⟨H, hH, hweak⟩ := exists_joint_weakGradient_of_slice_exists L huvol hex
  have hHm : AEStronglyMeasurable H (τ.prod μ) := hH.aestronglyMeasurable
  have hnorm : AEMeasurable (fun p => ENNReal.ofReal (‖H p‖ ^ 2)) (τ.prod μ) :=
    (hHm.norm.pow 2).aemeasurable.ennreal_ofReal
  have heq : (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ) =
      ∫⁻ t, weakGradientEnergy μ hμ L (fun x => u (t, x)) ∂τ := by
    rw [lintegral_prod _ hnorm]
    apply lintegral_congr_ae
    filter_upwards [hweak] with t ht
    exact (weakGradientEnergy_eq_lintegral μ hμ ht).symm
  refine ⟨H, hH, hweak, ?_, heq⟩
  apply (memLp_two_iff_integrable_sq_norm hHm).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hHm.norm.pow 2)
    (Eventually.of_forall fun p => sq_nonneg ‖H p‖)).mp
  change (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ) ≠ ∞
  rw [heq]
  exact hfinite.ne

end SpaceTimeHWI.Analysis

end
