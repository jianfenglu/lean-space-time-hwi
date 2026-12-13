/-
Joint integrability of actual compact Galilean kernel derivatives.
-/
module

public import SpaceTimeHWI.Analysis.GalileanKernelTest
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Joint integrability on compact observation regions

A continuous family of linear pairings, supported in one compact input
region, is genuinely integrable against a locally integrable current when
observations range over a compact region. The operator bound comes from the
actual compact product; the current is integrated only on that input region.

For a jointly C1 scalar kernel family, this applies to its actual partial
Fréchet derivative. The literal common-cutoff Galilean family supplies both
joint smoothness and the required compact support. No global force bound,
global current integrability, or density time derivative is assumed.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

section CompactFamily

variable {P X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  {ν : Measure P} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
  {μ : Measure X} [SFinite μ]

omit [NormedSpace ℝ P] in
/-- A continuous linear-pairing family with a common compact input support
is genuinely product-integrable against a locally integrable current.
The observation measure is restricted to the actual compact set. -/
theorem integrable_compact_family_clm_apply
    {A : P × X → X →L[ℝ] ℝ} (hA : Continuous A)
    {Q : Set P} (hQ : IsCompact Q) {L : Set X} (hL : IsCompact L)
    (hsupp : ∀ p ∈ Q, ∀ x ∉ L, A (p, x) = 0)
    {J : X → X} (hJ : LocallyIntegrable J μ) :
    Integrable (fun p : P × X => A p (J p.2)) ((ν.restrict Q).prod μ) := by
  let : IsFiniteMeasure (ν.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQ.measure_lt_top (μ := ν)⟩
  obtain ⟨C, hC⟩ := (hQ.prod hL).exists_bound_of_continuousOn hA.continuousOn
  have hiJ : Integrable (fun p : P × X => J p.2)
      ((ν.restrict Q).prod (μ.restrict L)) :=
    (hJ.integrableOn_isCompact hL).comp_snd (ν.restrict Q)
  have hbound : ∀ᵐ p : P × X ∂(ν.restrict Q).prod (μ.restrict L), ‖A p‖ ≤ C := by
    filter_upwards
      [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hQ.measurableSet),
       Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hL.measurableSet)] with p hp hq
    exact hC p ⟨hp, hq⟩
  have hpair : Integrable (fun p : P × X => A p (J p.2))
      ((ν.restrict Q).prod (μ.restrict L)) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      hA.aestronglyMeasurable hbound hiJ
  have hpair' : IntegrableOn (fun p : P × X => A p (J p.2)) (univ ×ˢ L)
      ((ν.restrict Q).prod μ) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hpair
  apply hpair'.integrable_of_ae_notMem_eq_zero
  filter_upwards
    [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hQ.measurableSet)] with p hp hn
  have hx : p.2 ∉ L := fun hx => hn ⟨mem_univ _, hx⟩
  rw [hsupp p.1 hp p.2 hx, zero_apply]

/-- The actual partial derivative of a jointly C1 scalar family is jointly
integrable against the current when the original kernels have one compact
input support over the compact observation region. -/
theorem integrable_compact_family_fderiv_apply
    {Ψ : P × X → ℝ} (hΨ : ContDiff ℝ 1 Ψ)
    {Q : Set P} (hQ : IsCompact Q) {L : Set X} (hL : IsCompact L)
    (hsupp : ∀ p ∈ Q, tsupport (fun x => Ψ (p, x)) ⊆ L)
    {J : X → X} (hJ : LocallyIntegrable J μ) :
    Integrable (fun p : P × X => fderiv ℝ (fun x => Ψ (p.1, x)) p.2 (J p.2))
      ((ν.restrict Q).prod μ) := by
  have hD : Continuous (fun p : P × X => fderiv ℝ (fun x => Ψ (p.1, x)) p.2) :=
    Continuous.fderiv_one
      (hΨ.comp (contDiff_fst.fst.prodMk contDiff_snd)) continuous_snd
  apply integrable_compact_family_clm_apply hD hQ hL ?_ hJ
  intro p hp x hx
  exact fderiv_of_notMem_tsupport ℝ (fun hs => hx (hsupp p hp hs))

end CompactFamily

section Galilean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Literal common-cutoff Galilean derivatives are genuinely integrable in
both the compact observation variable and the original spacetime current.
All compact support and operator bounds are derived from the actual kernels. -/
theorem integrable_galilean_kernel_fderiv_current
    {μ : Measure Z} [SFinite μ] {J : Z → Z} (hJ : LocallyIntegrable J μ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k)
    {Q : Set P} (hQ : IsCompact Q) :
    Integrable (fun p : P × Z =>
      fderiv ℝ (fun q : Z => χ q.1 *
        k (p.1.1 - q.2.1 - q.1 • (p.1.2 - q.2.2), p.1.2 - q.2.2)) p.2 (J p.2))
      ((volume.restrict Q).prod μ) := by
  obtain ⟨L, hL, hsupp⟩ := exists_compact_galilean_kernel_input_support hcχ hck hQ
  have hΨ : ContDiff ℝ ∞ (fun p : P × Z => χ p.2.1 *
      k (p.1.1 - p.2.2.1 - p.2.1 • (p.1.2 - p.2.2.2), p.1.2 - p.2.2.2)) :=
    (hχ.comp contDiff_snd.fst).mul (hk.comp
      (((contDiff_fst.fst.sub contDiff_snd.snd.fst).sub
        (contDiff_snd.fst.smul (contDiff_fst.snd.sub contDiff_snd.snd.snd))).prodMk
        (contDiff_fst.snd.sub contDiff_snd.snd.snd)))
  exact integrable_compact_family_fderiv_apply (hΨ.of_le (by simp)) hQ hL hsupp hJ

end Galilean

end SpaceTimeHWI.Analysis

end
