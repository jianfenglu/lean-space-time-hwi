/-
Normalized Gibbs measures on their integrable domain.
-/
module

public import SpaceTimeHWI.Probability.Entropy

/-!
# Gibbs normalization and null sets

The reference measure is nonzero and the Boltzmann weight is integrable. These
hypotheses make its partition function strictly positive and finite. Thus the
literal normalized density defines a probability law on the whole declared
domain. There is no arbitrary default for a divergent partition function.

For the paper's spatial Gibbs law the reference measure is Euclidean Lebesgue
measure and the weight is `exp (-U)`. Smoothness, semiconvexity, and moment
estimates are separate obligations; they are not included in a result bundle.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {α : Type*} [MeasurableSpace α]

/-- The literal Gibbs measure, restricted to potentials with an integrable
Boltzmann weight over a nonzero reference measure. -/
@[expose] noncomputable def gibbsMeasure (μ : Measure α) [NeZero μ] (U : α → ℝ)
    (_h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal
    (Real.exp (-U x) / ∫ y, Real.exp (-U y) ∂μ))

variable {μ : Measure α} [NeZero μ] {U : α → ℝ}

/-- The partition function is strictly positive on the declared Gibbs domain. -/
theorem gibbs_partition_pos (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    0 < ∫ x, Real.exp (-U x) ∂μ :=
  integral_exp_pos h_integrable

/-- The normalized Gibbs density is positive at every point. -/
theorem gibbs_density_pos (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ)
    (x : α) :
    0 < Real.exp (-U x) / ∫ y, Real.exp (-U y) ∂μ :=
  div_pos (Real.exp_pos _) (gibbs_partition_pos h_integrable)

omit [NeZero μ] in
/-- The normalized Gibbs density is integrable. -/
theorem integrable_gibbs_density
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    Integrable (fun x ↦ Real.exp (-U x) / ∫ y, Real.exp (-U y) ∂μ) μ :=
  h_integrable.div_const _

/-- The literal normalization has integral one. -/
theorem integral_gibbs_density
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    (∫ x, Real.exp (-U x) / (∫ y, Real.exp (-U y) ∂μ) ∂μ) = 1 := by
  rw [integral_div]
  exact div_self (gibbs_partition_pos h_integrable).ne'

/-- The Gibbs construction is a probability law. -/
instance isProbabilityMeasure_gibbsMeasure
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    IsProbabilityMeasure (gibbsMeasure μ U h_integrable) :=
  isProbabilityMeasure_withDensity_ofReal
    (Eventually.of_forall (fun x ↦ (gibbs_density_pos h_integrable x).le))
    (integral_gibbs_density h_integrable)

/-- A Gibbs law is absolutely continuous with respect to its reference. -/
theorem gibbsMeasure_absolutelyContinuous
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    gibbsMeasure μ U h_integrable ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- Strict positivity also gives absolute continuity in the reverse direction. -/
theorem absolutelyContinuous_gibbsMeasure
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    μ ≪ gibbsMeasure μ U h_integrable := by
  apply withDensity_absolutelyContinuous'
    (integrable_gibbs_density h_integrable).aemeasurable.ennreal_ofReal
  exact Eventually.of_forall (fun x ↦
    (ENNReal.ofReal_pos.mpr (gibbs_density_pos h_integrable x)).ne')

/-- The Gibbs and reference measures have exactly the same almost-everywhere
equalities. -/
theorem gibbsMeasure_ae_eq_iff {β : Type*} {f g : α → β}
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    f =ᵐ[gibbsMeasure μ U h_integrable] g ↔ f =ᵐ[μ] g :=
  ⟨(absolutelyContinuous_gibbsMeasure h_integrable).ae_eq,
    (gibbsMeasure_absolutelyContinuous h_integrable).ae_eq⟩

/-- The actual Radon–Nikodym derivative recovers the normalized Gibbs density. -/
theorem toReal_rnDeriv_gibbsMeasure [SigmaFinite μ]
    (h_integrable : Integrable (fun x ↦ Real.exp (-U x)) μ) :
    (fun x ↦ ((gibbsMeasure μ U h_integrable).rnDeriv μ x).toReal) =ᵐ[μ]
      fun x ↦ Real.exp (-U x) / ∫ y, Real.exp (-U y) ∂μ :=
  toReal_rnDeriv_withDensity_ofReal
    (integrable_gibbs_density h_integrable).aemeasurable
    (Eventually.of_forall (fun x ↦ (gibbs_density_pos h_integrable x).le))

end SpaceTimeHWI.Probability

end
