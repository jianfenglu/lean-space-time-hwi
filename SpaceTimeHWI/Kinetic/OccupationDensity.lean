/-
Actual occupation measures with prescribed density marginals.
-/
module

public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Density representation of the actual occupation measure

The first provider identifies an actual measure-kernel composition product
through its nonnegative integrals. The second applies it to the kernel
constructed from a narrowly continuous probability curve. Marginal density
identities are required only almost everywhere in the actual time measure;
no density finiteness or identity outside the source interval is imposed.

These are ordinary measure-theoretic providers. They construct no path law
and assert no superposition theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace SpaceTimeHWI.Kinetic

/-- A kernel whose laws have the given densities almost everywhere yields
exactly the corresponding joint density measure. No pointwise finiteness of
the extended density is needed. -/
theorem compProd_eq_withDensity_prod_of_ae_eq
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {τ : Measure S} [SFinite τ] {σ : Measure X} [SFinite σ]
    {κ : Kernel S X} [IsSFiniteKernel κ] {q : S × X → ℝ≥0∞}
    (hq : Measurable q)
    (hκ : ∀ᵐ t ∂τ, κ t = σ.withDensity (fun x => q (t, x))) :
    τ ⊗ₘ κ = (τ.prod σ).withDensity q := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf,
    lintegral_withDensity_eq_lintegral_mul _ hq hf,
    lintegral_prod _ (hq.mul hf).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hκ] with t ht
  have hqt : Measurable (fun x : X => q (t, x)) :=
    hq.comp (measurable_const.prodMk measurable_id)
  have hft : Measurable (fun x : X => f (t, x)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [ht]
  exact lintegral_withDensity_eq_lintegral_mul σ hqt hft

/-- The occupation measure of an actual compact-interval probability curve
equals the joint density measure when its interior-time marginals do. -/
theorem occupationMeasure_eq_withDensity_prod
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure X))
    (σ : Measure X) [SFinite σ] {q : ℝ × X → ℝ≥0∞}
    (hq : Measurable q)
    (hν : ∀ᵐ t ∂volume.restrict (Ioo a b),
      probabilityCurveKernel hab ν t = σ.withDensity (fun x => q (t, x))) :
    occupationMeasure hab ν =
      ((volume.restrict (Ioo a b)).prod σ).withDensity q := by
  exact compProd_eq_withDensity_prod_of_ae_eq hq hν

end SpaceTimeHWI.Kinetic

end
