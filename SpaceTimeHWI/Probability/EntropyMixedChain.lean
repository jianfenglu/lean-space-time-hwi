module

public import SpaceTimeHWI.Probability.EntropyChainLimit
public import SpaceTimeHWI.Analysis.EntropyCutoffProduct
public import SpaceTimeHWI.Analysis.FiberIntegralL1

/-!
# Entropy chain limits from actual normalized fields

The L2 fields produce the integrable mixed rate, entropy coefficient removal,
and actual time-rate convergence by Fubini. The conditional input is the
truncated endpoint identity; its kinetic proof remains a separate obligation.
No finite positive-time entropy is assumed.
-/

public section

set_option autoImplicit false

open MeasureTheory InformationTheory Filter Set
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal Topology RealInnerProductSpace

namespace SpaceTimeHWI.Probability

/-- Actual normalized L2 fields and a positive reference density supply the
integrability and rate limit for entropy truncation. Only the initial entropy
is assumed finite. The actual kinetic truncated identities are explicitly an
input to this ordinary limit provider, not a source-theorem conclusion. -/
theorem finite_entropy_and_absolute_continuity_of_normalized_truncated_chain
    {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Y} [IsProbabilityMeasure μ] {ζ : Measure X} [SFinite ζ]
    {T : ℝ} (hT : 0 ≤ T) (g : ℝ → Y → ℝ)
    (hg0 : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂μ, 0 ≤ g t y)
    (hmass : ∀ t ∈ Icc 0 T, (∫ y, g t y ∂μ) = 1)
    (hinit : klDiv (μ.withDensity (fun y => ENNReal.ofReal (g 0 y))) μ < ⊤)
    {r : ℝ × X → ℝ} {w : X → ℝ} {B S : ℝ × X → H}
    (hr : AEMeasurable r ((volume.restrict (Ioo 0 T)).prod ζ))
    (hr0 : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod ζ, 0 ≤ r p)
    (hw : Measurable w) (hw0 : ∀ x, 0 < w x)
    (hB : MemLp (fun p => (Real.sqrt (r p))⁻¹ • B p) 2
      ((volume.restrict (Ioo 0 T)).prod ζ))
    (hS : MemLp (fun p => (Real.sqrt (r p))⁻¹ • S p) 2
      ((volume.restrict (Ioo 0 T)).prod ζ)) :
    let J : ℝ × X → ℝ := fun p =>
      inner ℝ ((Real.sqrt (r p))⁻¹ • B p) ((Real.sqrt (r p))⁻¹ • S p)
    (∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (∫ y, entropyTruncation n (g t y) ∂μ) -
        (∫ y, entropyTruncation n (g 0 y) ∂μ) =
          ∫ u in 0..t, ∫ x, entropyCutoff n (r (u, x) / w x) * J (u, x) ∂ζ) →
    let Hent : ℝ → ℝ := fun t =>
      (klDiv (μ.withDensity (fun y => ENNReal.ofReal (g t y))) μ).toReal
    Integrable J ((volume.restrict (Ioo 0 T)).prod ζ) ∧
      IntervalIntegrable (fun u => ∫ x, J (u, x) ∂ζ) volume 0 T ∧
      (∀ t ∈ Icc 0 T,
        klDiv (μ.withDensity (fun y => ENNReal.ofReal (g t y))) μ < ⊤ ∧
        Integrable (fun y => g t y * Real.log (g t y)) μ) ∧
      AbsolutelyContinuousOnInterval Hent 0 T ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        Hent t - Hent s = ∫ u in s..t, ∫ x, J (u, x) ∂ζ := by
  intro J hchain Hent
  have hcut := tendsto_l1_entropy_cutoff_density_ratio_inner hr hr0
    (hw.comp measurable_snd).aemeasurable
    (Eventually.of_forall fun p => hw0 p.2) hB hS
  have hfib := tendsto_integral_norm_fiber_integral_sub hcut.1 hcut.2.1 hcut.2.2
  have hR : IntervalIntegrable (fun u => ∫ x, J (u, x) ∂ζ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hfib.1
  have hRn (n : ℕ) : IntervalIntegrable
      (fun u => ∫ x, entropyCutoff n (r (u, x) / w x) * J (u, x) ∂ζ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hfib.2.1 n)
  exact ⟨hcut.1, hR, finite_entropy_and_absolute_continuity_of_truncated_chain
    hT g hg0 hmass hinit hRn hR hfib.2.2 hchain⟩

end SpaceTimeHWI.Probability
