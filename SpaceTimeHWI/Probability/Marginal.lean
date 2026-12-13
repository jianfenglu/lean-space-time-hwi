/-
Actual spatial marginals and a measure-level entropy decomposition.
-/
module

public import SpaceTimeHWI.Probability.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marginal probability measures and entropy

The density marginal is the actual integral over the second variable. Its
normalization and its agreement with `Measure.fst` are proved below. The
extended-valued chain rule is expressed at the measure level using the
product of the first marginal with the reference second-variable law.

This does not yet identify the last KL term with the source's integral of
fiber entropies. In particular, no conditional density or conditional Fisher
information is defined by an unproved replacement formula.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Marginalization of an extended-valued density is integration over the fiber. -/
theorem fst_withDensity_eq_withDensity_lintegral {μ : Measure α} {κ : Measure β}
    [SFinite μ] [SFinite κ] {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod κ).withDensity f).fst = μ.withDensity (fun x => ∫⁻ y, f (x, y) ∂κ) := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext p; simp
  rw [hset, setLIntegral_prod f hf.aemeasurable.restrict]
  simp only [Measure.restrict_univ]

/-- The real integral marginal of a normalized nonnegative density has the
correct mass and represents the actual first marginal measure. -/
theorem density_marginal_properties {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {g : α × β → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p) (hm : ∫ p, g p ∂μ.prod κ = 1) :
    Integrable (fun x => ∫ y, g (x, y) ∂κ) μ ∧
      (∀ x, 0 ≤ ∫ y, g (x, y) ∂κ) ∧
      (∫ x, ∫ y, g (x, y) ∂κ ∂μ) = 1 ∧
      ((μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))).fst =
        μ.withDensity (fun x => ENNReal.ofReal (∫ y, g (x, y) ∂κ)) := by
  have hi := integrable_of_integral_eq_one hm
  refine ⟨hi.integral_prod_left, fun x => integral_nonneg (fun y => hn (x, y)),
    (integral_prod g hi).symm.trans hm, ?_⟩
  rw [fst_withDensity_eq_withDensity_lintegral hg.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx
    (Filter.Eventually.of_forall (fun y => hn (x, y)))).symm

variable [StandardBorelSpace β] [Nonempty β]

/-- The exact extended entropy splitting against a product reference law. -/
theorem klDiv_prod_eq_fst_add {ν : Measure (α × β)} {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] :
    klDiv ν (μ.prod κ) = klDiv ν.fst μ + klDiv ν (ν.fst.prod κ) := by
  simpa only [Measure.disintegrate, Measure.compProd_const] using
    klDiv_compProd_eq_add ν.fst μ ν.condKernel (Kernel.const α κ)

/-- Each term in the product entropy decomposition is bounded by the total. -/
theorem klDiv_marginal_and_conditional_le {ν : Measure (α × β)} {μ : Measure α}
    {κ : Measure β} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] :
    klDiv ν.fst μ ≤ klDiv ν (μ.prod κ) ∧
      klDiv ν (ν.fst.prod κ) ≤ klDiv ν (μ.prod κ) := by
  rw [klDiv_prod_eq_fst_add]
  exact ⟨le_self_add, le_add_self⟩

/-- Finite total entropy is equivalent to finiteness of both terms, with no
subtraction of potentially infinite quantities. -/
theorem klDiv_prod_ne_top_iff {ν : Measure (α × β)} {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] :
    klDiv ν (μ.prod κ) ≠ ∞ ↔
      klDiv ν.fst μ ≠ ∞ ∧ klDiv ν (ν.fst.prod κ) ≠ ∞ := by
  rw [klDiv_prod_eq_fst_add, ENNReal.add_ne_top]

/-- The real entropy decomposition is used only after total finiteness is known. -/
theorem toReal_klDiv_prod_eq_fst_add {ν : Measure (α × β)} {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (h : klDiv ν (μ.prod κ) ≠ ∞) :
    (klDiv ν (μ.prod κ)).toReal =
      (klDiv ν.fst μ).toReal + (klDiv ν (ν.fst.prod κ)).toReal := by
  have hh := klDiv_prod_ne_top_iff.mp h
  rw [klDiv_prod_eq_fst_add, ENNReal.toReal_add hh.1 hh.2]

end SpaceTimeHWI.Probability

end
