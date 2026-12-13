/-
Literal conditional densities and the extended fiber-entropy formula.
-/
module

public import SpaceTimeHWI.Probability.Marginal
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Conditional velocity densities and extended entropy

These ordinary density theorems provide the explicit disintegration and
entropy bridge used in equations (2.1) and (2.3) of Li--Lu,
arXiv:2611.04831v2 (TeX labels `eq:moments` and `eq:conditional-entropy`).

The conditional density is the literal source expression: its value is one
where the real marginal is zero and `g / q` elsewhere. The real marginal is
the actual fiber integral. Integrability of those original fibers is derived
almost everywhere from global normalization; no all-fibers-finite or entropy
finiteness premise is imposed. All disintegration identities hold for the
actual measures, and the entropy identities retain values in `ℝ≥0∞`.
The normalization of the chosen conditional density holds for every x;
identification with the original fibers is asserted only a.e., after proving
their integrability. Thus the real integral's exceptional zero representatives
do not change the joint measure.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Classical

namespace SpaceTimeHWI.Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The source's literal conditional density is jointly measurable. -/
theorem conditional_density_measurable {κ : Measure β} [SFinite κ]
    {g : α × β → ℝ} (hg : Measurable g) :
    Measurable (fun p : α × β =>
      if (∫ y, g (p.1, y) ∂κ) = 0 then 1 else g p / ∫ y, g (p.1, y) ∂κ) := by
  have hq : Measurable (fun x => ∫ y, g (x, y) ∂κ) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite
    (measurableSet_eq_fun (hq.comp measurable_fst) measurable_const)
    measurable_const (hg.div (hq.comp measurable_fst))

omit [MeasurableSpace α] in
/-- Nonnegativity is preserved, including the prescribed value one on vacuum. -/
theorem conditional_density_nonneg {κ : Measure β} {g : α × β → ℝ}
    (hn : ∀ p, 0 ≤ g p) (p : α × β) :
    0 ≤ (if (∫ y, g (p.1, y) ∂κ) = 0 then 1
      else g p / ∫ y, g (p.1, y) ∂κ) := by
  by_cases hq : (∫ y, g (p.1, y) ∂κ) = 0
  · rw [ite_eq_left hq]
    exact zero_le_one
  · rw [ite_eq_right hq]
    exact div_nonneg (hn p) (integral_nonneg fun y => hn (p.1, y))

omit [MeasurableSpace α] in
/-- The literal conditional density has mass one. The zero-marginal branch
is precisely the reference density one specified by the source. -/
theorem integral_conditional_density {κ : Measure β} [IsProbabilityMeasure κ]
    {g : α × β → ℝ} (x : α) :
    (∫ y, (if (∫ z, g (x, z) ∂κ) = 0 then 1
      else g (x, y) / ∫ z, g (x, z) ∂κ) ∂κ) = 1 := by
  by_cases hq : (∫ z, g (x, z) ∂κ) = 0
  · simp only [hq, ite_true, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · simp only [hq, ite_false, integral_div, div_self hq]

/-- For a.e. original fiber, a zero marginal forces the original nonnegative
density to vanish a.e. This uses the derived finite original fiber integral. -/
theorem ae_fiber_eq_zero_of_marginal_zero {μ : Measure α} {κ : Measure β}
    [SFinite μ] [SFinite κ] {g : α × β → ℝ}
    (hg : Integrable g (μ.prod κ)) (hn : ∀ p, 0 ≤ g p) :
    ∀ᵐ x ∂μ, (∫ y, g (x, y) ∂κ) = 0 → ∀ᵐ y ∂κ, g (x, y) = 0 := by
  filter_upwards [hg.prod_right_ae] with x hx
  intro hq
  exact (integral_eq_zero_iff_of_nonneg (fun y => hn (x, y)) hx).mp hq

/-- On a.e. vacuum fiber, the literal current integral is genuinely integrable
and zero. This includes the source current obtained by taking the velocity
as the vector weight. -/
theorem ae_current_integrable_and_zero_of_marginal_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {κ : Measure β} [SFinite μ] [SFinite κ]
    {g : α × β → ℝ} (hg : Integrable g (μ.prod κ))
    (hn : ∀ p, 0 ≤ g p) (v : β → F) :
    ∀ᵐ x ∂μ, (∫ y, g (x, y) ∂κ) = 0 →
      Integrable (fun y => g (x, y) • v y) κ ∧
        (∫ y, g (x, y) • v y ∂κ) = 0 := by
  filter_upwards [ae_fiber_eq_zero_of_marginal_zero hg hn] with x hx
  intro hq
  have hz : (fun y => g (x, y) • v y) =ᵐ[κ] (fun _ => (0 : F)) := by
    filter_upwards [hx hq] with y hy
    rw [hy, zero_smul]
  have hi0 : Integrable (fun _ : β => (0 : F)) κ := by simp
  refine ⟨hi0.congr hz.symm, ?_⟩
  simpa only [integral_zero] using integral_congr_ae hz

/-- The marginal times the literal conditional density recovers the original
density a.e. No assumption that every original fiber is integrable is made. -/
theorem ae_density_eq_marginal_mul_conditional {μ : Measure α} {κ : Measure β}
    [SFinite μ] [SFinite κ] {g : α × β → ℝ}
    (hg : Measurable g) (hi : Integrable g (μ.prod κ)) (hn : ∀ p, 0 ≤ g p) :
    (fun p : α × β => (∫ y, g (p.1, y) ∂κ) *
      (if (∫ y, g (p.1, y) ∂κ) = 0 then 1 else g p / ∫ y, g (p.1, y) ∂κ))
      =ᵐ[μ.prod κ] g := by
  have hq : Measurable (fun x => ∫ y, g (x, y) ∂κ) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun ((hq.comp measurable_fst).mul
      (conditional_density_measurable hg)) hg)).mpr
  change ∀ᵐ x ∂μ, ∀ᵐ y ∂κ, (∫ z, g (x, z) ∂κ) *
    (if (∫ z, g (x, z) ∂κ) = 0 then 1 else g (x, y) / ∫ z, g (x, z) ∂κ) = g (x, y)
  filter_upwards [ae_fiber_eq_zero_of_marginal_zero hi hn] with x hx
  by_cases hqzero : (∫ y, g (x, y) ∂κ) = 0
  · filter_upwards [hx hqzero] with y hy
    simp only [hqzero, ite_true, zero_mul, hy]
  · filter_upwards with y
    simp only [hqzero, ite_false]
    rw [mul_comm, div_mul_cancel₀ _ hqzero]

/-- Actual density disintegration against the marginal product reference. -/
theorem conditional_density_disintegration {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {g : α × β → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p) (hm : ∫ p, g p ∂μ.prod κ = 1) :
    let q := fun x => ∫ y, g (x, y) ∂κ
    let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
    ((μ.withDensity (fun x => ENNReal.ofReal (q x))).prod κ).withDensity
      (fun p => ENNReal.ofReal (h p)) =
      (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p)) := by
  let q := fun x => ∫ y, g (x, y) ∂κ
  let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
  have hqm : Measurable q := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hhm : Measurable h := conditional_density_measurable hg
  have hrecon := ae_density_eq_marginal_mul_conditional hg
    (integrable_of_integral_eq_one hm) hn
  change ((μ.withDensity (fun x => ENNReal.ofReal (q x))).prod κ).withDensity
    (fun p => ENNReal.ofReal (h p)) = _
  have hqf : Measurable (fun p : α × β => ENNReal.ofReal (q p.1)) :=
    hqm.ennreal_ofReal.comp measurable_fst
  rw [prod_withDensity_left hqm.ennreal_ofReal,
    ← withDensity_mul _ hqf hhm.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hrecon] with p hp
  change ENNReal.ofReal (q p.1) * ENNReal.ofReal (h p) = ENNReal.ofReal (g p)
  rw [← ENNReal.ofReal_mul (integral_nonneg fun y => hn (p.1, y)), hp]

/-- The literal conditional measures form a genuine Markov kernel and
disintegrate the original probability measure over its actual first marginal. -/
theorem conditional_density_markov_disintegration {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {g : α × β → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p) (hm : ∫ p, g p ∂μ.prod κ = 1) :
    let q := fun x => ∫ y, g (x, y) ∂κ
    let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
    let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
    let K := (Kernel.const α κ).withDensity (fun x y => ENNReal.ofReal (h (x, y)))
    IsMarkovKernel K ∧ ν.fst ⊗ₘ K = ν := by
  let q := fun x => ∫ y, g (x, y) ∂κ
  let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  let K := (Kernel.const α κ).withDensity (fun x y => ENNReal.ofReal (h (x, y)))
  change IsMarkovKernel K ∧ ν.fst ⊗ₘ K = ν
  have hhm : Measurable h := conditional_density_measurable hg
  have hK : IsMarkovKernel K := by
    constructor
    intro x
    change IsProbabilityMeasure
      (((Kernel.const α κ).withDensity (fun x y => ENNReal.ofReal (h (x, y)))) x)
    rw [Kernel.withDensity_apply _ hhm.ennreal_ofReal, Kernel.const_apply]
    exact isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall fun y => conditional_density_nonneg hn (x, y))
      (integral_conditional_density x)
  let := hK
  let : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hn) hm
  refine ⟨hK, ?_⟩
  have hqprops := density_marginal_properties hg hn hm
  let : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (q x))) :=
    isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall hqprops.2.1) hqprops.2.2.1
  have hmarg : ν.fst = μ.withDensity (fun x => ENNReal.ofReal (q x)) :=
    hqprops.2.2.2
  rw [hmarg]
  change (μ.withDensity (fun x => ENNReal.ofReal (q x))) ⊗ₘ
    (Kernel.const α κ).withDensity (fun x y => ENNReal.ofReal (h (x, y))) = ν
  rw [Measure.compProd_withDensity hhm.ennreal_ofReal, Measure.compProd_const]
  exact conditional_density_disintegration hg hn hm

/-- In a jointly measurable normalized density family, fiber KL is measurable.
Its nonnegative-integrand representation includes infinite fiber entropy. -/
theorem measurable_fiber_klDiv_of_normalized_density {κ : Measure β}
    [IsProbabilityMeasure κ] {f : α × β → ℝ}
    (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hm : ∀ x, ∫ y, f (x, y) ∂κ = 1) :
    Measurable (fun x => klDiv
      (κ.withDensity (fun y => ENNReal.ofReal (f (x, y)))) κ) := by
  have heq (x : α) : klDiv (κ.withDensity (fun y => ENNReal.ofReal (f (x, y)))) κ =
      ∫⁻ y, ENNReal.ofReal (klFun (f (x, y))) ∂κ :=
    klDiv_withDensity_ofReal_eq_lintegral_klFun
      (hf.comp measurable_prodMk_left).aemeasurable
      (Eventually.of_forall fun y => hn (x, y)) (hm x)
  simp_rw [heq]
  exact (measurable_klFun.comp hf).ennreal_ofReal.lintegral_prod_right'

/-- KL of a jointly normalized family over a product reference equals the
integral of its fiber KL divergences, with no entropy-finiteness hypothesis. -/
theorem klDiv_prod_withDensity_eq_lintegral_fiber {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {f : α × β → ℝ}
    (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hm : ∀ x, ∫ y, f (x, y) ∂κ = 1) :
    klDiv ((μ.prod κ).withDensity (fun p => ENNReal.ofReal (f p))) (μ.prod κ) =
      ∫⁻ x, klDiv (κ.withDensity (fun y => ENNReal.ofReal (f (x, y)))) κ ∂μ := by
  let : IsProbabilityMeasure
      ((μ.prod κ).withDensity (fun p => ENNReal.ofReal (f p))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
    have hmass (x : α) : (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂κ) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_of_integral_eq_one (hm x))
        (Eventually.of_forall fun y => hn (x, y)), hm x, ENNReal.ofReal_one]
    simp_rw [hmass]
    simp
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous (μ.prod κ) _)]
  calc
    (∫⁻ p, ENNReal.ofReal (klFun
      (((μ.prod κ).withDensity (fun z => ENNReal.ofReal (f z))).rnDeriv (μ.prod κ) p).toReal)
      ∂μ.prod κ) = ∫⁻ p, ENNReal.ofReal (klFun (f p)) ∂μ.prod κ := by
        apply lintegral_congr_ae
        filter_upwards [toReal_rnDeriv_withDensity_ofReal hf.aemeasurable
          (Eventually.of_forall hn)] with p hp
        rw [hp]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (f (x, y))) ∂κ ∂μ :=
      lintegral_prod _ (measurable_klFun.comp hf).ennreal_ofReal.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      exact (klDiv_withDensity_ofReal_eq_lintegral_klFun
        (hf.comp measurable_prodMk_left).aemeasurable
        (Eventually.of_forall fun y => hn (x, y)) (hm x)).symm

/-- The actual measure-level conditional KL is the marginal-weighted integral
of the literal conditional fiber entropies, including infinite values. -/
theorem klDiv_conditional_eq_lintegral_fiber {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {g : α × β → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p) (hm : ∫ p, g p ∂μ.prod κ = 1) :
    let q := fun x => ∫ y, g (x, y) ∂κ
    let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
    let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
    klDiv ν (ν.fst.prod κ) = ∫⁻ x, ENNReal.ofReal (q x) *
      klDiv (κ.withDensity (fun y => ENNReal.ofReal (h (x, y)))) κ ∂μ := by
  let q := fun x => ∫ y, g (x, y) ∂κ
  let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  let η := μ.withDensity (fun x => ENNReal.ofReal (q x))
  have hqm : Measurable q := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hhm : Measurable h := conditional_density_measurable hg
  have hhn : ∀ p, 0 ≤ h p := conditional_density_nonneg hn
  have hh1 : ∀ x, ∫ y, h (x, y) ∂κ = 1 := integral_conditional_density
  have hqprops := density_marginal_properties hg hn hm
  let : IsProbabilityMeasure η :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hqprops.2.1) hqprops.2.2.1
  have hmarg : ν.fst = η := hqprops.2.2.2
  have hdis : (η.prod κ).withDensity (fun p => ENNReal.ofReal (h p)) = ν :=
    conditional_density_disintegration hg hn hm
  change klDiv ν (ν.fst.prod κ) = _
  rw [hmarg, ← hdis]
  rw [klDiv_prod_withDensity_eq_lintegral_fiber hhm hhn hh1]
  exact lintegral_withDensity_eq_lintegral_mul μ hqm.ennreal_ofReal
    (measurable_fiber_klDiv_of_normalized_density hhm hhn hh1)

/-- The extended entropy splitting with the paper's actual conditional
density and its prescribed vacuum value. -/
theorem klDiv_density_eq_marginal_add_lintegral_fiber {μ : Measure α} {κ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    [StandardBorelSpace β] [Nonempty β] {g : α × β → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p) (hm : ∫ p, g p ∂μ.prod κ = 1) :
    let q := fun x => ∫ y, g (x, y) ∂κ
    let h := fun p : α × β => if q p.1 = 0 then 1 else g p / q p.1
    klDiv ((μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))) (μ.prod κ) =
      klDiv (μ.withDensity (fun x => ENNReal.ofReal (q x))) μ +
      ∫⁻ x, ENNReal.ofReal (q x) *
        klDiv (κ.withDensity (fun y => ENNReal.ofReal (h (x, y)))) κ ∂μ := by
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  let : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hn) hm
  have hmarg := (density_marginal_properties hg hn hm).2.2.2
  change klDiv ν (μ.prod κ) = _
  rw [klDiv_prod_eq_fst_add, klDiv_conditional_eq_lintegral_fiber hg hn hm, hmarg]

end SpaceTimeHWI.Probability

end
