/-
Actual Gaussian mean and conditional-mean entropy bounds.
-/
module

public import SpaceTimeHWI.Probability.ConditionalEntropy
public import SpaceTimeHWI.Probability.GaussianEntropy
import MathlibExt.InformationTheory.VectorGaussianKL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Gaussian means

These ordinary measure-theoretic results provide the Gaussian mean/entropy
part of equation `eq:mean-entropy` in Li--Lu, arXiv:2611.04831v2. They use the
actual first moment and the actual Gaussian with that mean and identity
covariance. The conditional density keeps the source's value one on vacuum;
the standard Gaussian's zero mean then gives the prescribed zero velocity.

The Fisher-information bound and score-mean identity require the weak
velocity derivative of the square root. They are not asserted here, and no
classical differentiability or score identity is inserted as a substitute
premise for those weak results.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Matrix WithLp Filter
open scoped ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact change to a Gaussian with the actual mean and identity
covariance. Its KL divergence is proved finite before taking real values. -/
theorem gaussian_mean_entropy_decomposition
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : Integrable (fun x => x) η)
    (hfinite : klDiv η (stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) :
    let m := ∫ x, x ∂η
    klDiv η (multivariateGaussian m (1 : Matrix ι ι ℝ)) ≠ ∞ ∧
      (klDiv η (stdGaussian (EuclideanSpace ℝ ι))).toReal =
        ‖m‖ ^ 2 / 2 +
          (klDiv η (multivariateGaussian m (1 : Matrix ι ι ℝ))).toReal := by
  let m := ∫ x, x ∂η
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let G := multivariateGaussian m (1 : Matrix ι ι ℝ)
  have hηκ : η ≪ κ := (klDiv_ne_top_iff.mp hfinite).1
  have hκG : κ ≪ G := by
    simpa only [multivariateGaussian_zero_one] using
      MathlibExt.InformationTheory.VectorGaussianKL.multivariateGaussian_absolutelyContinuous
        0 m (1 : Matrix ι ι ℝ) 1 Matrix.PosDef.one Matrix.PosDef.one
  have hGκ : G ≪ κ := by
    simpa only [multivariateGaussian_zero_one] using
      MathlibExt.InformationTheory.VectorGaussianKL.multivariateGaussian_absolutelyContinuous
        m 0 (1 : Matrix ι ι ℝ) 1 Matrix.PosDef.one Matrix.PosDef.one
  have hηG := hηκ.trans hκG
  have hdot (x : EuclideanSpace ℝ ι) : ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hformula : llr G κ =ᵐ[η] fun x => ⟪m, x⟫ - ‖m‖ ^ 2 / 2 := by
    have h := hηG.ae_le
      (MathlibExt.InformationTheory.VectorGaussianKL.llr_multivariateGaussian_ae
        m 0 (1 : Matrix ι ι ℝ) 1 Matrix.PosDef.one Matrix.PosDef.one)
    filter_upwards [h] with x hx
    simp only [multivariateGaussian_zero_one, det_one, div_self one_ne_zero,
      Real.log_one, inv_one, one_mulVec, sub_zero, hdot] at hx
    rw [hx, norm_sub_sq_real, real_inner_comm x m]
    ring
  have hreference : Integrable (llr G κ) η :=
    ((hη.const_inner m).sub (integrable_const (‖m‖ ^ 2 / 2))).congr hformula.symm
  have hrefint : ∫ x, llr G κ x ∂η = ‖m‖ ^ 2 / 2 := by
    rw [integral_congr_ae hformula,
      integral_sub (hη.const_inner m) (integrable_const (‖m‖ ^ 2 / 2)),
      integral_inner hη, integral_const, probReal_univ, one_smul]
    change ⟪m, m⟫ - ‖m‖ ^ 2 / 2 = ‖m‖ ^ 2 / 2
    rw [real_inner_self_eq_norm_sq]
    ring
  obtain ⟨hnew, hchange⟩ := klDiv_change_reference hηG hGκ hfinite hreference
  refine ⟨hnew, ?_⟩
  change (klDiv η κ).toReal = ‖m‖ ^ 2 / 2 + (klDiv η G).toReal
  rw [hrefint] at hchange
  linarith only [hchange]

/-- The Gaussian mean/entropy bound retains extended values and therefore
requires no finite-entropy hypothesis. The first moment is genuinely integrable. -/
theorem ofReal_norm_mean_sq_le_two_mul_klDiv
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : Integrable (fun x => x) η) :
    ENNReal.ofReal (‖∫ x, x ∂η‖ ^ 2) ≤
      2 * klDiv η (stdGaussian (EuclideanSpace ℝ ι)) := by
  by_cases hfinite : klDiv η (stdGaussian (EuclideanSpace ℝ ι)) = ∞
  · simp only [hfinite, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0), le_top]
  · have h := (gaussian_mean_entropy_decomposition hη hfinite).2
    have hn := ENNReal.toReal_nonneg
      (a := klDiv η (multivariateGaussian (∫ x, x ∂η) (1 : Matrix ι ι ℝ)))
    apply (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top (by norm_num) hfinite)).mpr
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    linarith only [h, hn]

omit [DecidableEq ι] in
/-- The literal conditional velocity has mean `j / q`. On vacuum its density
is one, so this identity uses the standard Gaussian's actual zero mean. -/
theorem integral_conditional_velocity_eq_inv_marginal_smul_current
    {α : Type*} {g : α × EuclideanSpace ℝ ι → ℝ} (x : α) :
    let κ := stdGaussian (EuclideanSpace ℝ ι)
    let q := ∫ v, g (x, v) ∂κ
    (∫ v, (if q = 0 then 1 else g (x, v) / q) • v ∂κ) =
      q⁻¹ • ∫ v, g (x, v) • v ∂κ := by
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let q := ∫ v, g (x, v) ∂κ
  change (∫ v, (if q = 0 then 1 else g (x, v) / q) • v ∂κ) =
    q⁻¹ • ∫ v, g (x, v) • v ∂κ
  by_cases hq : q = 0
  · simp only [hq, ite_true, one_smul, _root_.inv_zero, zero_smul]
    exact integral_id_stdGaussian
  · simp only [hq, ite_false]
    calc
      (∫ v, (g (x, v) / q) • v ∂κ) = ∫ v, q⁻¹ • (g (x, v) • v) ∂κ := by
        apply integral_congr_ae
        filter_upwards with v
        rw [div_eq_mul_inv, mul_comm, mul_smul]
      _ = _ := integral_smul _ _

omit [DecidableEq ι] in
/-- A genuine integrable joint velocity current gives integrable conditional
velocity moments for a.e. spatial point, including the reference law on vacuum. -/
theorem ae_integrable_conditional_velocity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {g : α × EuclideanSpace ℝ ι → ℝ}
    (hcurrent : Integrable (fun p => g p • p.2)
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι)))) :
    let κ := stdGaussian (EuclideanSpace ℝ ι)
    ∀ᵐ x ∂μ, Integrable (fun v =>
      (if (∫ w, g (x, w) ∂κ) = 0 then 1 else g (x, v) / ∫ w, g (x, w) ∂κ) • v) κ := by
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  change ∀ᵐ x ∂μ, Integrable (fun v =>
    (if (∫ w, g (x, w) ∂κ) = 0 then 1 else g (x, v) / ∫ w, g (x, w) ∂κ) • v) κ
  filter_upwards [hcurrent.prod_right_ae] with x hx
  have hx' : Integrable (fun v => g (x, v) • v) κ := hx
  by_cases hq : (∫ w, g (x, w) ∂κ) = 0
  · simpa only [hq, ite_true, one_smul] using
      (IsGaussian.integrable_fun_id (μ := κ))
  · refine (hx'.smul (∫ w, g (x, w) ∂κ)⁻¹).congr (Eventually.of_forall fun v => ?_)
    change (∫ w, g (x, w) ∂κ)⁻¹ • (g (x, v) • v) =
      (if (∫ w, g (x, w) ∂κ) = 0 then 1 else g (x, v) / ∫ w, g (x, w) ∂κ) • v
    rw [ite_eq_right hq, div_eq_mul_inv, mul_comm, mul_smul]

omit [DecidableEq ι] in
/-- The source's velocity second moment supplies the actual joint current
integrability. It is a conclusion, not an additional current-integrability premise. -/
theorem integrable_current_of_velocity_second_moment
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α × EuclideanSpace ℝ ι → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p)
    (hm : ∫ p, g p ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι)) = 1)
    (hsecond : Integrable (fun p => ‖p.2‖ ^ 2)
      ((μ.prod (stdGaussian (EuclideanSpace ℝ ι))).withDensity
        (fun p => ENNReal.ofReal (g p)))) :
    Integrable (fun p => g p • p.2) (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  let : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hn) hm
  have hv : MemLp (fun p : α × EuclideanSpace ℝ ι => p.2) 2 ν :=
    (memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).mpr hsecond
  have hi : Integrable (fun p : α × EuclideanSpace ℝ ι => p.2) ν :=
    hv.integrable (by norm_num)
  have hw := (integrable_withDensity_iff_integrable_smul₀'
    hg.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun p => ENNReal.ofReal_lt_top (r := g p))).mp hi
  exact hw.congr (Eventually.of_forall fun p => by
    change (ENNReal.ofReal (g p)).toReal • p.2 = g p • p.2
    rw [ENNReal.toReal_ofReal (hn p)])

/-- The conditional mean has squared norm bounded by twice the actual
conditional KL divergence. The identity retains infinite entropy values. -/
theorem lintegral_conditional_mean_sq_le_two_mul_klDiv
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α × EuclideanSpace ℝ ι → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p)
    (hm : ∫ p, g p ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι)) = 1)
    (hsecond : Integrable (fun p => ‖p.2‖ ^ 2)
      ((μ.prod (stdGaussian (EuclideanSpace ℝ ι))).withDensity
        (fun p => ENNReal.ofReal (g p)))) :
    let κ := stdGaussian (EuclideanSpace ℝ ι)
    let q := fun x => ∫ v, g (x, v) ∂κ
    let j := fun x => ∫ v, g (x, v) • v ∂κ
    let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
    (∫⁻ x, ENNReal.ofReal (q x * ‖(q x)⁻¹ • j x‖ ^ 2) ∂μ) ≤
      2 * klDiv ν (ν.fst.prod κ) := by
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let q := fun x => ∫ v, g (x, v) ∂κ
  let j := fun x => ∫ v, g (x, v) • v ∂κ
  let h := fun p : α × EuclideanSpace ℝ ι => if q p.1 = 0 then 1 else g p / q p.1
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  have hhm : Measurable h := conditional_density_measurable hg
  have hhn : ∀ p, 0 ≤ h p := conditional_density_nonneg hn
  have hqnonneg : ∀ x, 0 ≤ q x := fun x => integral_nonneg fun v => hn (x, v)
  have hcurrent := integrable_current_of_velocity_second_moment hg hn hm hsecond
  have hfiber : ∀ᵐ x ∂μ, ENNReal.ofReal (‖(q x)⁻¹ • j x‖ ^ 2) ≤
      2 * klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ := by
    filter_upwards [ae_integrable_conditional_velocity hcurrent] with x hx
    let η := κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))
    have hhx : Measurable (fun v => h (x, v)) := hhm.comp measurable_prodMk_left
    let : IsProbabilityMeasure η :=
      isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall fun v => hhn (x, v))
        (integral_conditional_density x)
    have hi : Integrable (fun v => v) η := by
      apply (integrable_withDensity_iff_integrable_smul₀'
        hhx.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun v => ENNReal.ofReal_lt_top (r := h (x, v)))).mpr
      have hx' : Integrable (fun v => h (x, v) • v) κ := hx
      exact hx'.congr (Eventually.of_forall fun v => by
        change h (x, v) • v = (ENNReal.ofReal (h (x, v))).toReal • v
        rw [ENNReal.toReal_ofReal (hhn (x, v))])
    have hmean : (∫ v, v ∂η) = (q x)⁻¹ • j x := by
      calc
        (∫ v, v ∂η) = ∫ v, h (x, v) • v ∂κ := by
          rw [integral_withDensity_eq_integral_toReal_smul hhx.ennreal_ofReal
            (Eventually.of_forall fun v => ENNReal.ofReal_lt_top (r := h (x, v)))]
          apply integral_congr_ae
          filter_upwards with v
          rw [ENNReal.toReal_ofReal (hhn (x, v))]
        _ = _ := integral_conditional_velocity_eq_inv_marginal_smul_current x
    simpa only [hmean] using ofReal_norm_mean_sq_le_two_mul_klDiv hi
  change (∫⁻ x, ENNReal.ofReal (q x * ‖(q x)⁻¹ • j x‖ ^ 2) ∂μ) ≤ _
  calc
    (∫⁻ x, ENNReal.ofReal (q x * ‖(q x)⁻¹ • j x‖ ^ 2) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (q x) *
          (2 * klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfiber] with x hx
      rw [ENNReal.ofReal_mul (hqnonneg x)]
      exact mul_le_mul_right hx _
    _ = ∫⁻ x, 2 * (ENNReal.ofReal (q x) *
        klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ) ∂μ := by
      apply lintegral_congr
      intro x
      ac_rfl
    _ = 2 * ∫⁻ x, ENNReal.ofReal (q x) *
        klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ ∂μ :=
      lintegral_const_mul' 2 _ (by norm_num)
    _ = 2 * klDiv ν (ν.fst.prod κ) := by
      rw [klDiv_conditional_eq_lintegral_fiber hg hn hm]

/-- Finite total entropy gives genuine integrability and the real conditional
mean/entropy estimate. Conditional entropy is proved finite before `toReal`. -/
theorem conditional_mean_integrable_and_entropy_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α × EuclideanSpace ℝ ι → ℝ}
    (hg : Measurable g) (hn : ∀ p, 0 ≤ g p)
    (hm : ∫ p, g p ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι)) = 1)
    (hsecond : Integrable (fun p => ‖p.2‖ ^ 2)
      ((μ.prod (stdGaussian (EuclideanSpace ℝ ι))).withDensity
        (fun p => ENNReal.ofReal (g p))))
    (hfinite : klDiv
      ((μ.prod (stdGaussian (EuclideanSpace ℝ ι))).withDensity
        (fun p => ENNReal.ofReal (g p)))
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≠ ∞) :
    let κ := stdGaussian (EuclideanSpace ℝ ι)
    let q := fun x => ∫ v, g (x, v) ∂κ
    let j := fun x => ∫ v, g (x, v) • v ∂κ
    let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
    Integrable (fun x => q x * ‖(q x)⁻¹ • j x‖ ^ 2) μ ∧
      (∫ x, q x * ‖(q x)⁻¹ • j x‖ ^ 2 ∂μ) ≤
        2 * (klDiv ν (ν.fst.prod κ)).toReal := by
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let q := fun x => ∫ v, g (x, v) ∂κ
  let j := fun x => ∫ v, g (x, v) • v ∂κ
  let ν := (μ.prod κ).withDensity (fun p => ENNReal.ofReal (g p))
  let f := fun x => q x * ‖(q x)⁻¹ • j x‖ ^ 2
  let : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hn) hm
  have hcond : klDiv ν (ν.fst.prod κ) ≠ ∞ := (klDiv_prod_ne_top_iff.mp hfinite).2
  have hright : 2 * klDiv ν (ν.fst.prod κ) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) hcond
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ 2 * klDiv ν (ν.fst.prod κ) :=
    lintegral_conditional_mean_sq_le_two_mul_klDiv hg hn hm hsecond
  have hleft : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hright hbound
  have hqm : Measurable q := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hjm : Measurable j :=
    (hg.smul (measurable_snd : Measurable (fun p : α × EuclideanSpace ℝ ι => p.2)))
      |>.stronglyMeasurable.integral_prod_right'.measurable
  have hfm : Measurable f := hqm.mul ((hqm.inv.smul hjm).norm.pow_const 2)
  have hfn : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (integral_nonneg fun v => hn (x, v)) (sq_nonneg _)
  have hfi : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable
      (Eventually.of_forall hfn)).mp hleft
  refine ⟨hfi, ?_⟩
  change (∫ x, f x ∂μ) ≤ 2 * (klDiv ν (ν.fst.prod κ)).toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfn)
    hfm.aestronglyMeasurable]
  calc
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal ≤
        (2 * klDiv ν (ν.fst.prod κ)).toReal := ENNReal.toReal_mono hright hbound
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end SpaceTimeHWI.Probability

end
