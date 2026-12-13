/-
Jointly measurable representatives extracted from actual graph kernels.
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Joint representatives of measurable graph-law families

A conditional law of an actual graph measure is the Dirac mass at its graph
map almost everywhere for the first marginal. Applying this fact to the
uniform conditional kernel of a measurable family of graph measures gives
one jointly strongly measurable representative of all the graph maps.

The conditional mean is used only through that proved Dirac identification.
No joint measurability of a preselected map family, moment bound, or
integrability premise is imposed. The representative may be arbitrary on
null sets, as required for almost-everywhere unique optimal maps.

These are ordinary measurable-kernel providers, not a source transport
stability statement or a claim of strong space-time convergence.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory Topology

namespace SpaceTimeHWI.Transport

/-- An actual graph measure has Dirac conditional laws at its graph map,
with equality only almost everywhere for the actual first marginal. -/
theorem condKernel_eq_dirac_of_graph {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    {S : X → Y} (hS : Measurable S)
    (hgraph : ρ = ρ.fst.map (fun x => (x, S x))) :
    (fun x => ρ.condKernel x) =ᵐ[ρ.fst] (fun x => Measure.dirac (S x)) := by
  have hdis : ρ = ρ.fst ⊗ₘ Kernel.deterministic S hS := by
    rw [Measure.compProd_deterministic]
    exact hgraph
  have h := eq_condKernel_of_measure_eq_compProd (Kernel.deterministic S hS) hdis
  filter_upwards [h] with x hx
  simpa only [Kernel.deterministic_apply] using hx.symm

/-- A measurable family of actual graph laws supplies a jointly strongly
measurable representative. No joint measurability of a preselected family
of graph maps is assumed, and no moment bound is needed. -/
theorem exists_stronglyMeasurable_graph_representative {T X E : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated T X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel T (X × E)) [IsFiniteKernel κ] :
    ∃ H : T × X → E, StronglyMeasurable H ∧
      ∀ (t : T) (S : X → E), Measurable S →
        κ t = (κ t).fst.map (fun x => (x, S x)) →
        (fun x => H (t, x)) =ᵐ[(κ t).fst] S := by
  refine ⟨fun tx => ∫ y, y ∂Kernel.condKernel κ tx,
    stronglyMeasurable_id.integral_kernel, ?_⟩
  intro t S hS hgraph
  have h₁ := Kernel.condKernel_apply_eq_condKernel κ t
  rw [Kernel.fst_apply] at h₁
  have h₂ := condKernel_eq_dirac_of_graph (κ t) hS hgraph
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂, integral_dirac]

end SpaceTimeHWI.Transport

end
