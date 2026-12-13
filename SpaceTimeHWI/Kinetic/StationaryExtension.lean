/-
Stationary extension of an actual weak probability curve.
-/
module

public import SpaceTimeHWI.Kinetic.MovingTestEndpoints
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stationary extension and exact endpoint cancellation

Clamping the prescribed narrowly continuous curve to a larger compact time
interval gives an actual occupation measure with three explicit pieces:
the left stationary law, the original occupation, and the right stationary
law. The original full current needs only local integrability, including
neighborhoods of its endpoint times. No global force integrability is added.

The two stationary derivative integrals and the already derived moving-test
endpoint identity cancel their boundary terms. Consequently the extended
curve solves the genuine distributional equation for the original drift
restricted to the original open time interval and zero outside. This is an
ordinary preparation for time regularization; it constructs no path law or
regularized equation. Coincident endpoints are allowed throughout.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal ProbabilityTheory BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

private theorem restrict_volume_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Ioo a c) =
      volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  simp_rw [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

section Occupation

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The actual clamped curve's occupation measure splits into its two
stationary endpoint pieces and the original occupation measure. -/
theorem occupationMeasure_stationary_extension
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure X)) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure X) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    occupationMeasure hcd ν' =
      ((volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X) +
        occupationMeasure hab ν) +
          (volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X) := by
  intro hcd ν'
  have hleft : (volume.restrict (Ioo c a)) ⊗ₘ probabilityCurveKernel hcd ν' =
      (volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X) := by
    rw [← Measure.compProd_const]
    apply Measure.compProd_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (ν (projIcc a b hab (projIcc c d hcd t)) : Measure X) = _
    rw [projIcc_of_mem hcd ⟨ht.1.le, ht.2.le.trans (hab.trans hbd)⟩]
    rw [projIcc_of_le_left hab ht.2.le]
    rfl
  have hmiddle : (volume.restrict (Ioo a b)) ⊗ₘ probabilityCurveKernel hcd ν' =
      occupationMeasure hab ν := by
    unfold occupationMeasure
    apply Measure.compProd_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (ν (projIcc a b hab (projIcc c d hcd t)) : Measure X) =
      (ν (projIcc a b hab t) : Measure X)
    rw [projIcc_of_mem hcd ⟨hca.trans ht.1.le, ht.2.le.trans hbd⟩]
  have hright : (volume.restrict (Ioo b d)) ⊗ₘ probabilityCurveKernel hcd ν' =
      (volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X) := by
    rw [← Measure.compProd_const]
    apply Measure.compProd_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (ν (projIcc a b hab (projIcc c d hcd t)) : Measure X) = _
    rw [projIcc_of_mem hcd ⟨(hca.trans hab).trans ht.1.le, ht.2.le⟩]
    rw [projIcc_of_right_le hab ht.1.le]
    rfl
  unfold occupationMeasure
  rw [restrict_volume_Ioo_split (hca.trans hab) hbd,
    restrict_volume_Ioo_split hca hab, Measure.compProd_add_left,
    Measure.compProd_add_left, hleft, hmiddle, hright]
  rfl

end Occupation

section Equation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
private theorem ae_time_mem_interval_prod (σ : ProbabilityMeasure X) (a b : ℝ) :
    ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (σ : Measure X), z.1 ∈ Ioo a b := by
  rw [← Measure.compProd_const]
  exact Measure.ae_compProd_of_ae_fst (Kernel.const ℝ (σ : Measure X))
    measurableSet_Ioo (ae_restrict_mem measurableSet_Ioo)

omit [BorelSpace X] in
private theorem locallyIntegrable_add_measure
    {f : ℝ × X → ℝ × X} {μ₁ μ₂ : Measure (ℝ × X)}
    (h₁ : LocallyIntegrable f μ₁) (h₂ : LocallyIntegrable f μ₂) :
    LocallyIntegrable f (μ₁ + μ₂) := by
  rw [locallyIntegrable_iff]
  intro k hk
  exact (h₁.integrableOn_isCompact hk).add_measure (h₂.integrableOn_isCompact hk)

/-- Local integrability of the original actual current suffices for the
extended actual current. The stationary pieces contribute only time current. -/
theorem locallyIntegrable_stationary_extension_current
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure X)) {B : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν)) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure X) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    LocallyIntegrable
      (fun z => ((1 : ℝ), ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B z))
      (occupationMeasure hcd ν') := by
  intro hcd ν'
  rw [occupationMeasure_stationary_extension hca hab hbd ν]
  have hleft : LocallyIntegrable
      (fun z => ((1 : ℝ), ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B z))
      ((volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X)) := by
    apply (integrable_const ((1 : ℝ), (0 : X))).locallyIntegrable.congr
    filter_upwards [ae_time_mem_interval_prod (ν ⟨a, le_rfl, hab⟩) c a] with z hz
    rw [indicator_of_notMem (show z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} from
      fun h => (lt_asymm hz.2 h.1))]
  have hmiddle : LocallyIntegrable
      (fun z => ((1 : ℝ), ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B z))
      (occupationMeasure hab ν) := by
    apply hJ.congr
    filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
    rw [indicator_of_mem (show z ∈ {z : ℝ × X | z.1 ∈ Ioo a b} from hz)]
  have hright : LocallyIntegrable
      (fun z => ((1 : ℝ), ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B z))
      ((volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X)) := by
    apply (integrable_const ((1 : ℝ), (0 : X))).locallyIntegrable.congr
    filter_upwards [ae_time_mem_interval_prod (ν ⟨b, hab, le_rfl⟩) b d] with z hz
    rw [indicator_of_notMem (show z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} from
      fun h => (lt_asymm hz.1 h.2))]
  exact locallyIntegrable_add_measure (locallyIntegrable_add_measure hleft hmiddle) hright

/-- Restricting an actual nonnegative observable to the original time strip
preserves its full extended integral under stationary extension. Thus finite
control action or radial integrability is not strengthened by the extension. -/
theorem lintegral_indicator_stationary_extension
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure X)) (q : ℝ × X → ℝ≥0∞) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure X) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    (∫⁻ z, ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q z ∂occupationMeasure hcd ν') =
      ∫⁻ z, q z ∂occupationMeasure hab ν := by
  intro hcd ν'
  have hleft : (∫⁻ z, ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q z
      ∂(volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X)) = 0 := by
    have heq : ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q =ᵐ[
        (volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X)] fun _ => 0 := by
      filter_upwards [ae_time_mem_interval_prod (ν ⟨a, le_rfl, hab⟩) c a] with z hz
      exact indicator_of_notMem (show z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} from
        fun h => lt_asymm hz.2 h.1) q
    simpa only [lintegral_zero] using lintegral_congr_ae heq
  have hmiddle : (∫⁻ z, ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q z
      ∂occupationMeasure hab ν) = ∫⁻ z, q z ∂occupationMeasure hab ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
    exact indicator_of_mem (show z ∈ {z : ℝ × X | z.1 ∈ Ioo a b} from hz) q
  have hright : (∫⁻ z, ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q z
      ∂(volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X)) = 0 := by
    have heq : ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator q =ᵐ[
        (volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X)] fun _ => 0 := by
      filter_upwards [ae_time_mem_interval_prod (ν ⟨b, hab, le_rfl⟩) b d] with z hz
      exact indicator_of_notMem (show z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} from
        fun h => lt_asymm hz.1 h.2) q
    simpa only [lintegral_zero] using lintegral_congr_ae heq
  rw [occupationMeasure_stationary_extension hca hab hbd ν, lintegral_add_measure,
    lintegral_add_measure, hleft, hmiddle, hright, zero_add, add_zero]

private theorem integrable_stationary_test_current
    (σ : ProbabilityMeasure X) (a b : ℝ)
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ)) :
    Integrable (fun z => fderiv ℝ Φ z ((1 : ℝ), (0 : X)))
      ((volume.restrict (Ioo a b)).prod (σ : Measure X)) := by
  let D : 𝓓((⊤ : Opens (ℝ × X)), (ℝ × X) →L[ℝ] ℝ) :=
    TestFunction.fderivCLM ℝ ⊤ ⊤ Φ
  have hD (z : ℝ × X) : D z = fderiv ℝ Φ z := by
    rw [TestFunction.fderivCLM_apply_of_le Φ (by simp)]
  have hconst : Integrable (fun _ : ℝ × X => ((1 : ℝ), (0 : X)))
      ((volume.restrict (Ioo a b)).prod (σ : Measure X)) := integrable_const _
  have hi := D.integrable_bilin (ContinuousLinearMap.id ℝ ((ℝ × X) →L[ℝ] ℝ))
    (hconst.locallyIntegrable.locallyIntegrableOn univ)
  simpa only [ContinuousLinearMap.id_apply, hD, Measure.restrict_univ] using hi

/-- A stationary probability law has the literal moving-test boundary
integral, derived by genuine Fubini and the scalar fundamental theorem. -/
theorem integral_stationary_test_current_eq_sub
    (σ : ProbabilityMeasure X) {a b : ℝ} (hab : a ≤ b)
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ)) :
    (∫ z, fderiv ℝ Φ z ((1 : ℝ), (0 : X))
      ∂(volume.restrict (Ioo a b)).prod (σ : Measure X)) =
      (∫ x, Φ (b, x) ∂(σ : Measure X)) -
        (∫ x, Φ (a, x) ∂(σ : Measure X)) := by
  have hi := integrable_stationary_test_current σ a b Φ
  rw [integral_prod_symm _ hi]
  have hbound (t : ℝ) : Integrable (fun x => Φ (t, x)) (σ : Measure X) := by
    apply (integrable_const ‖(Φ : (ℝ × X) →ᵇ ℝ)‖).mono'
      (Φ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Φ : (ℝ × X) →ᵇ ℝ).norm_coe_le_norm (t, x)
  rw [← integral_sub (hbound b) (hbound a)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ t in Ioo a b, fderiv ℝ Φ (t, x) ((1 : ℝ), (0 : X))) =
      Φ (b, x) - Φ (a, x)
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _ht
      exact ((Φ.contDiff.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    · exact (((Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

/-- The clamped curve satisfies the genuine weak equation with the
indicator-restricted original drift. Both original endpoint terms cancel
against the stationary pieces; no endpoint identity is assumed. -/
theorem hasWeakContinuityEquation_stationary_extension
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure X)) {B : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) B) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure X) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν')
      (({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B) := by
  intro hcd ν'
  let B' : ℝ × X → X := ({z : ℝ × X | z.1 ∈ Ioo a b}).indicator B
  have hJ' : LocallyIntegrable (fun z => ((1 : ℝ), B' z))
      (occupationMeasure hcd ν') :=
    locallyIntegrable_stationary_extension_current hca hab hbd ν hJ
  refine ⟨hJ'.locallyIntegrableOn _, ?_⟩
  intro Φ
  let Ψ : 𝓓((⊤ : Opens (ℝ × X)), ℝ) :=
    { toFun := Φ
      contDiff' := Φ.contDiff
      hasCompactSupport' := Φ.hasCompactSupport
      tsupport_subset' := subset_univ _ }
  have hD' := integrable_moving_test_fderiv_current_occupationMeasure hcd ν' hJ' Ψ
  have hη := occupationMeasure_stationary_extension hca hab hbd ν
  change occupationMeasure hcd ν' = _ at hη
  have hi := hD'
  rw [hη, integrable_add_measure, integrable_add_measure] at hi
  have hzero_left (x : X) : Ψ (c, x) = 0 := by
    change Φ (c, x) = 0
    by_contra hx
    have hmem := Φ.tsupport_subset (subset_tsupport Φ hx)
    exact (lt_irrefl c) hmem.1.1
  have hzero_right (x : X) : Ψ (d, x) = 0 := by
    change Φ (d, x) = 0
    by_contra hx
    have hmem := Φ.tsupport_subset (subset_tsupport Φ hx)
    exact (lt_irrefl d) hmem.1.2
  have hleft : (∫ z, fderiv ℝ Ψ z (1, B' z)
      ∂(volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X)) =
      ∫ x, Ψ (a, x) ∂(ν ⟨a, le_rfl, hab⟩ : Measure X) := by
    calc
      _ = ∫ z, fderiv ℝ Ψ z ((1 : ℝ), (0 : X))
          ∂(volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure X) := by
        apply integral_congr_ae
        filter_upwards [ae_time_mem_interval_prod (ν ⟨a, le_rfl, hab⟩) c a] with z hz
        have hz' : z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} := fun h => lt_asymm hz.2 h.1
        simp only [B', indicator_of_notMem hz']
      _ = _ := by
        rw [integral_stationary_test_current_eq_sub (ν ⟨a, le_rfl, hab⟩) hca Ψ]
        simp only [hzero_left, integral_zero, sub_zero]
  have hright : (∫ z, fderiv ℝ Ψ z (1, B' z)
      ∂(volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X)) =
      -(∫ x, Ψ (b, x) ∂(ν ⟨b, hab, le_rfl⟩ : Measure X)) := by
    calc
      _ = ∫ z, fderiv ℝ Ψ z ((1 : ℝ), (0 : X))
          ∂(volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure X) := by
        apply integral_congr_ae
        filter_upwards [ae_time_mem_interval_prod (ν ⟨b, hab, le_rfl⟩) b d] with z hz
        have hz' : z ∉ {z : ℝ × X | z.1 ∈ Ioo a b} := fun h => lt_asymm hz.1 h.2
        simp only [B', indicator_of_notMem hz']
      _ = _ := by
        rw [integral_stationary_test_current_eq_sub (ν ⟨b, hab, le_rfl⟩) hbd Ψ]
        simp only [hzero_right, integral_zero, zero_sub]
  have hmiddle : (∫ z, fderiv ℝ Ψ z (1, B' z) ∂occupationMeasure hab ν) =
      (∫ x, Ψ (b, x) ∂(ν ⟨b, hab, le_rfl⟩ : Measure X)) -
        (∫ x, Ψ (a, x) ∂(ν ⟨a, le_rfl, hab⟩ : Measure X)) := by
    have hD := integrable_moving_test_fderiv_current_occupationMeasure hab ν hJ Ψ
    have hFTC := (probabilityCurve_moving_test_integral_eq_sub_of_weakContinuityEquation
      hab ν hJ hweak Ψ).2 a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    calc
      _ = ∫ z, fderiv ℝ Ψ z (1, B z) ∂occupationMeasure hab ν := by
        apply integral_congr_ae
        filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
        simp only [B', indicator_of_mem (show z ∈ {z : ℝ × X | z.1 ∈ Ioo a b} from hz)]
      _ = ∫ t in a..b, ∫ x, fderiv ℝ Ψ (t, x) (1, B (t, x))
          ∂probabilityCurveKernel hab ν t := by
        rw [integral_occupationMeasure hab ν hD, intervalIntegral.integral_of_le hab,
          restrict_Ioo_eq_restrict_Ioc]
      _ = _ := hFTC.symm
  change (∫ z, fderiv ℝ Φ z (1, B' z)
    ∂(occupationMeasure hcd ν').restrict (Ioo c d ×ˢ (univ : Set X))) = 0
  rw [occupationMeasure_restrict_time_interval hcd ν']
  change (∫ z, fderiv ℝ Ψ z (1, B' z) ∂occupationMeasure hcd ν') = 0
  rw [hη, integral_add_measure (hi.1.1.add_measure hi.1.2) hi.2,
    integral_add_measure hi.1.1 hi.1.2, hleft, hmiddle, hright]
  ring

end Equation

end SpaceTimeHWI.Kinetic

end
