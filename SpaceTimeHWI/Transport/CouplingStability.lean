/-
Weak limits and tightness of actual couplings with varying marginals.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Existence
import Mathlib.Topology.Sequences

/-!
# Varying marginal couplings

The marginal identities pass to weak limits. Tight families of both
marginals give a tight family of actual couplings, so convergent marginal
sequences give compactness of their coupling sequence. The tightness proof
generalizes the compact-product argument in the pinned Atlas
`isTightMeasureSet_setOf_isCoupling` to varying marginal laws.

These ordinary providers supply the compactness step in transport stability.
They make no optimality or transport-map stability assumption.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
  (IsCoupling isCoupling_iff_map)

namespace SpaceTimeHWI.Transport

variable {X Y : Type*}
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [CompleteSpace X] [SecondCountableTopology X] [CompleteSpace Y] in
/-- Weak limits of actual couplings have the actual limiting marginals. -/
theorem isCoupling_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → ProbabilityMeasure X} {νs : ι → ProbabilityMeasure Y}
    {πs : ι → ProbabilityMeasure (X × Y)}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hπ : Tendsto πs l (𝓝 π))
    (hc : ∀ᶠ i in l, IsCoupling (μs i) (νs i) (πs i)) :
    IsCoupling μ ν π := by
  rw [isCoupling_iff_map]
  have hf := (ProbabilityMeasure.continuous_map continuous_fst).tendsto π |>.comp hπ
  have hs := (ProbabilityMeasure.continuous_map continuous_snd).tendsto π |>.comp hπ
  have hef : (fun i => (πs i).map Prod.fst) =ᶠ[l] μs :=
    hc.mono fun i hi => ((isCoupling_iff_map _ _ _).1 hi).1
  have hes : (fun i => (πs i).map Prod.snd) =ᶠ[l] νs :=
    hc.mono fun i hi => ((isCoupling_iff_map _ _ _).1 hi).2
  exact ⟨tendsto_nhds_unique hf (hμ.congr' hef.symm),
    tendsto_nhds_unique hs (hν.congr' hes.symm)⟩

omit [CompleteSpace X] [SecondCountableTopology X] [CompleteSpace Y]
  [SecondCountableTopology Y] in
/-- Tightness of both varying marginal families implies tightness of any
family of their genuine couplings. -/
theorem isTightMeasureSet_coupling_range {ι : Type*}
    (μ : ι → ProbabilityMeasure X) (ν : ι → ProbabilityMeasure Y)
    (π : ι → ProbabilityMeasure (X × Y))
    (hμ : IsTightMeasureSet (range fun i => (μ i : Measure X)))
    (hν : IsTightMeasureSet (range fun i => (ν i : Measure Y)))
    (hc : ∀ i, IsCoupling (μ i) (ν i) (π i)) :
    IsTightMeasureSet (range fun i => (π i : Measure (X × Y))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ hν ⊢
  intro ε hε
  obtain ⟨K, hK, hμK⟩ := hμ (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, hνL⟩ := hν (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hsub : (K ×ˢ L)ᶜ ⊆ Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    intro z hz
    simpa only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_preimage] using hz
  have hfst : (π i : Measure (X × Y)) (Prod.fst ⁻¹' Kᶜ) = (μ i : Measure X) Kᶜ := by
    rw [(hc i).1, Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl]
  have hsnd : (π i : Measure (X × Y)) (Prod.snd ⁻¹' Lᶜ) = (ν i : Measure Y) Lᶜ := by
    rw [(hc i).2, Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl]
  calc
    (π i : Measure (X × Y)) (K ×ˢ L)ᶜ ≤
        (π i : Measure (X × Y)) (Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ) := measure_mono hsub
    _ ≤ (π i : Measure (X × Y)) (Prod.fst ⁻¹' Kᶜ) +
        (π i : Measure (X × Y)) (Prod.snd ⁻¹' Lᶜ) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
      rw [hfst, hsnd]
      exact add_le_add (hμK _ ⟨i, rfl⟩) (hνL _ ⟨i, rfl⟩)
    _ = ε := ENNReal.add_halves ε

omit [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The actual laws in a weakly convergent sequence form a tight family. -/
theorem isTightMeasureSet_range_of_tendsto
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun i => (μs i : Measure X)) := by
  have hc : IsCompact (closure (range μs)) :=
    hμ.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hμ.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  convert ht using 1
  ext m
  simp

/-- Couplings of weakly converging marginal sequences have compact weak
closure. No density, optimality, or moment hypothesis is needed here. -/
theorem isCompact_closure_coupling_range
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    {πs : ℕ → ProbabilityMeasure (X × Y)}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hc : ∀ i, IsCoupling (μs i) (νs i) (πs i)) :
    IsCompact (closure (range πs)) := by
  apply isCompact_closure_of_isTightMeasureSet
  have ht := isTightMeasureSet_coupling_range μs νs πs
    (isTightMeasureSet_range_of_tendsto hμ) (isTightMeasureSet_range_of_tendsto hν) hc
  convert ht using 1
  ext m
  simp

/-- Every subsequence of the actual coupling sequence has a further weak
limit which is a coupling of the prescribed limit marginals. -/
theorem exists_subsequence_tendsto_coupling
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    {πs : ℕ → ProbabilityMeasure (X × Y)}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hc : ∀ i, IsCoupling (μs i) (νs i) (πs i))
    {u : ℕ → ℕ} (hu : StrictMono u) :
    ∃ (π : ProbabilityMeasure (X × Y)) (v : ℕ → ℕ),
      StrictMono v ∧ IsCoupling μ ν π ∧ Tendsto (πs ∘ u ∘ v) atTop (𝓝 π) := by
  obtain ⟨π, _hπ, v, hv, hlim⟩ :=
    (isCompact_closure_coupling_range hμ hν hc).tendsto_subseq
      (fun n => subset_closure (mem_range_self (u n)))
  refine ⟨π, v, hv, ?_, hlim⟩
  exact isCoupling_of_tendsto (hμ.comp (hu.comp hv).tendsto_atTop)
    (hν.comp (hu.comp hv).tendsto_atTop) hlim (Eventually.of_forall fun n => hc (u (v n)))

end SpaceTimeHWI.Transport

end
