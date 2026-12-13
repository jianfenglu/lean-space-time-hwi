/-
Occupation density laws from natural almost-everywhere measurability.
-/
module

public import SpaceTimeHWI.Kinetic.OccupationDensity

/-!
# Almost-everywhere measurable occupation densities

The original density family in a space-time L1 hypothesis need not have a
jointly measurable chosen representative. A measurable replacement and
product Fubini transfer the actual slice laws to the kernel-density identity,
then return to the original supplied function almost everywhere. This is
valid for any s-finite reference measure, including phase Lebesgue volume.
The closed-time density identities remain inputs; no identity outside the
source interval or finite reference volume is imposed.
-/

public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace SpaceTimeHWI.Kinetic

/-- An almost-everywhere measurable density suffices to identify the
actual kernel composition product, including infinite reference volume. -/
theorem compProd_eq_withDensity_prod_of_aemeasurable
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {τ : Measure S} [SFinite τ] {σ : Measure X} [SFinite σ]
    {κ : Kernel S X} [IsSFiniteKernel κ] {q : S × X → ℝ≥0∞}
    (hq : AEMeasurable q (τ.prod σ))
    (hκ : ∀ᵐ t ∂τ, κ t = σ.withDensity (fun x => q (t, x))) :
    τ ⊗ₘ κ = (τ.prod σ).withDensity q := by
  have heq : ∀ᵐ t ∂τ, (fun x => q (t, x)) =ᵐ[σ] fun x => hq.mk q (t, x) :=
    Measure.ae_ae_of_ae_prod hq.ae_eq_mk
  have hκ' : ∀ᵐ t ∂τ, κ t = σ.withDensity (fun x => hq.mk q (t, x)) := by
    filter_upwards [hκ, heq] with t ht he
    exact ht.trans (withDensity_congr_ae he)
  rw [compProd_eq_withDensity_prod_of_ae_eq hq.measurable_mk hκ']
  exact (withDensity_congr_ae hq.ae_eq_mk).symm

/-- Almost-everywhere nonnegativity on almost every slice lifts to the
product measure for an actually almost-everywhere measurable function. -/
theorem ae_nonneg_prod_of_slices
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {τ : Measure S} {σ : Measure X} [SFinite σ] {ρ : S × X → ℝ}
    (hρ : AEMeasurable ρ (τ.prod σ))
    (h0 : ∀ᵐ t ∂τ, ∀ᵐ x ∂σ, 0 ≤ ρ (t, x)) :
    ∀ᵐ p ∂τ.prod σ, 0 ≤ ρ p := by
  have heq := Measure.ae_ae_of_ae_prod hρ.ae_eq_mk
  have hm : ∀ᵐ p ∂τ.prod σ, 0 ≤ hρ.mk ρ p := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const hρ.measurable_mk)).mpr
    filter_upwards [heq, h0] with t he ht
    filter_upwards [he, ht] with x hx hxt
    rwa [← hx]
  filter_upwards [hρ.ae_eq_mk, hm] with p hp hnp
  rwa [hp]

/-- The actual occupation measure has the supplied joint real density.
Only its natural almost-everywhere measurability is required. -/
theorem occupationMeasure_eq_withDensity_prod_of_aemeasurable
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure X))
    (σ : Measure X) [SFinite σ] {ρ : ℝ × X → ℝ}
    (hρ : AEMeasurable ρ ((volume.restrict (Ioo a b)).prod σ))
    (hν : ∀ t : Icc a b, (ν t : Measure X) =
      σ.withDensity (fun x => ENNReal.ofReal (ρ (t, x)))) :
    occupationMeasure hab ν =
      ((volume.restrict (Ioo a b)).prod σ).withDensity (fun q => ENNReal.ofReal (ρ q)) := by
  apply compProd_eq_withDensity_prod_of_aemeasurable hρ.ennreal_ofReal
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [probabilityCurveKernel_of_mem hab ν (Ioo_subset_Icc_self ht)]
  exact hν ⟨t, Ioo_subset_Icc_self ht⟩

end SpaceTimeHWI.Kinetic
end
