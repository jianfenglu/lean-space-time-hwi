/-
Fixed-time convergence of the actual regularized occupation laws.
-/
module

public import SpaceTimeHWI.Kinetic.SmoothedOccupation
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith

/-!
# Marginal convergence of stationary product-kernel regularizations

The spatial error of every bounded Lipschitz observable is bounded by its
Lipschitz constant times the spatial kernel radius. The remaining time
average is the actual convolution of that observable's integral against the
clamped original law. Narrow continuity and shrinking time kernels therefore
give the original law at every fixed closed time, including both endpoints.

The buffers may vary with the approximation index. No compact concentration,
density, weak equation or global drift integrability is required for the
original probability curve. A vanishing stationary probability background
also preserves the resulting marginal convergence. These are ordinary
regularization results; no characteristic law or source A.5 closure is claimed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction Convolution

namespace SpaceTimeHWI.Kinetic

private instance realVolume_isNegInvariant : (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun x : ℝ => -x) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem integrable_time_weight
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (t : ℝ) :
    Integrable (fun z : ℝ × E => χ (t - z.1)) η := by
  obtain ⟨C, hC⟩ := hcχ.exists_bound_of_continuous hχ
  apply (integrable_const C).mono'
    (hχ.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
  exact Eventually.of_forall fun z => hC (t - z.1)

omit [SecondCountableTopology E] in
/-- A normalized nonnegative spatial kernel moves a bounded Lipschitz
observable by at most its Lipschitz constant times the support radius. -/
theorem norm_spatial_kernel_pairing_sub_le
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {ψ : E → ℝ} (hψ : Integrable ψ σ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψmass : ∫ x, ψ x ∂σ = 1) {r : ℝ}
    (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    (f : E →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) (y : E) :
    ‖(∫ x, ψ (x - y) * f x ∂σ) - f y‖ ≤ (L : ℝ) * r := by
  have hi := (hψ.comp_sub_right y).mul_bdd f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_coe_le_norm)
  have heq : (∫ x, ψ (x - y) * f x ∂σ) - f y =
      ∫ x, ψ (x - y) * (f x - f y) ∂σ := by
    simp_rw [mul_sub]
    rw [integral_sub hi ((hψ.comp_sub_right y).mul_const (f y)),
      integral_mul_const, integral_sub_right_eq_self, hψmass, one_mul]
  rw [heq]
  calc
    _ ≤ ∫ x, ψ (x - y) * ((L : ℝ) * r) ∂σ := by
      apply norm_integral_le_of_norm_le ((hψ.comp_sub_right y).mul_const _)
      exact Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]
        by_cases hx : ψ (x - y) = 0
        · simp only [hx, zero_mul, le_refl]
        · apply mul_le_mul_of_nonneg_left _ (hψ0 _)
          have hLip : ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
            simpa only [dist_eq_norm] using hf.dist_le_mul x y
          exact hLip.trans (mul_le_mul_of_nonneg_left (hψsupport _ hx) L.coe_nonneg)
    _ = (L : ℝ) * r := by
      rw [integral_mul_const, integral_sub_right_eq_self, hψmass, one_mul]

/-- The actual product-kernel density has a quantitative pairing error
relative to the time-weighted original observable. All product integrals
needed for Fubini are derived from the finite original measure. -/
theorem norm_product_kernel_pairing_sub_time_average_le
    (η : Measure (ℝ × E)) [IsFiniteMeasure η]
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (t : ℝ)
    (hmass : (∫ z, χ (t - z.1) ∂η) = 1)
    {ψ : E → ℝ} (hψ : Integrable ψ σ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψmass : ∫ x, ψ x ∂σ = 1) {r : ℝ}
    (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    (f : E →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    ‖(∫ x, (∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) * f x ∂σ) -
        ∫ z, χ (t - z.1) * f z.2 ∂η‖ ≤ (L : ℝ) * r := by
  let g : ℝ × E → ℝ := fun z => ∫ x, ψ (x - z.2) * f x ∂σ
  have hi := (integrable_product_kernel_occupation η σ hχ hcχ hψ t).mul_bdd
    (f.continuous.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun q : (ℝ × E) × E => f.norm_coe_le_norm q.2)
  have heq : (∫ x, (∫ z, χ (t - z.1) * ψ (x - z.2) ∂η) * f x ∂σ) =
      ∫ z, χ (t - z.1) * g z ∂η := by
    calc
      _ = ∫ x, ∫ z, χ (t - z.1) * ψ (x - z.2) * f x ∂η ∂σ := by
        simp only [integral_mul_const]
      _ = ∫ z, ∫ x, χ (t - z.1) * ψ (x - z.2) * f x ∂σ ∂η :=
        (integral_integral_swap hi).symm
      _ = _ := by simp only [g, mul_assoc, integral_const_mul]
  have hweight := integrable_time_weight η hχ hcχ t
  have hbase : Integrable (fun z => χ (t - z.1) * f z.2) η :=
    hweight.mul_bdd (f.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => f.norm_coe_le_norm z.2)
  have hsmoothed : Integrable (fun z => χ (t - z.1) * g z) η := by
    simpa only [g, Function.comp_apply, mul_assoc, integral_const_mul] using hi.integral_prod_left
  rw [heq, ← integral_sub hsmoothed hbase]
  calc
    _ ≤ ∫ z, χ (t - z.1) * ((L : ℝ) * r) ∂η := by
      apply norm_integral_le_of_norm_le (hweight.mul_const _)
      exact Eventually.of_forall fun z => by
        change ‖χ (t - z.1) * g z - χ (t - z.1) * f z.2‖ ≤ _
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
        exact mul_le_mul_of_nonneg_left
          (norm_spatial_kernel_pairing_sub_le σ hψ hψ0 hψmass hψsupport f hf z.2)
          (hχ0 _)
    _ = (L : ℝ) * r := by rw [integral_mul_const, hmass, one_mul]

/-- For the literal smoothed law of a stationary extension, the remaining
time average is exactly convolution against the clamped original curve.
The quantitative estimate holds at every closed target time. -/
theorem norm_stationary_product_kernel_pairing_sub_time_convolution_le
    {a b c d ε : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc a b, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ Function.support χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1)
    {r : ℝ} (hψsupport : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r)
    (t : Icc a b) (f : E →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    let νe : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun s => ν (projIcc a b hab (s : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    ∀ ν' : ProbabilityMeasure E,
      (ν' : Measure E) = σ.withDensity (fun x => ENNReal.ofReal
        (∫ z, χ ((t : ℝ) - z.1) * ψ (x - z.2) ∂occupationMeasure hcd νe)) →
      ‖(∫ x, f x ∂(ν' : Measure E)) -
        (χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun s => ∫ x, f x ∂(ν (projIcc a b hab s) : Measure E))) t‖ ≤ (L : ℝ) * r := by
  intro νe ν' hlaw
  let η := occupationMeasure hcd νe
  let R : ℝ × E → ℝ := fun p => ∫ z, χ (p.1 - z.1) * ψ (p.2 - z.2) ∂η
  let m : ℝ → ℝ := fun s => ∫ x, f x ∂(ν (projIcc a b hab s) : Measure E)
  have hψi : Integrable ψ σ := integrable_of_integral_eq_one hψmass
  have hnorm := normalized_product_kernel_occupation hcd hca hbd νe σ
    hχ hcχ hχmass hχsupport hψi hψmass t
  have hsp := integral_product_kernel_occupation η σ hχ hcχ hψi (t : ℝ)
  have hmass : (∫ z, χ ((t : ℝ) - z.1) ∂η) = 1 := by
    simpa only [hψmass, mul_one] using hsp.2.symm.trans hnorm.2
  have hR : Continuous R := continuous_product_kernel_occupation η hχ hcχ hψ hcψ
  have hR0 (p : ℝ × E) : 0 ≤ R p :=
    integral_nonneg fun z => mul_nonneg (hχ0 _) (hψ0 _)
  have hpair : (∫ x, f x ∂(ν' : Measure E)) = ∫ x, R (t, x) * f x ∂σ := by
    rw [hlaw]
    have hRm : Measurable (fun x : E => ENNReal.ofReal (R ((t : ℝ), x))) :=
      (hR.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hRm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (R ((t : ℝ), x))).toReal • f x = R ((t : ℝ), x) * f x
      rw [ENNReal.toReal_ofReal (hR0 (t, x)), smul_eq_mul]
  have hbase : Integrable (fun z => χ ((t : ℝ) - z.1) * f z.2) η :=
    (integrable_time_weight η hχ hcχ t).mul_bdd
      (f.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => f.norm_coe_le_norm z.2)
  have htime : (∫ z, χ ((t : ℝ) - z.1) * f z.2 ∂η) =
      (χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] m) t := by
    rw [integral_occupationMeasure hcd νe hbase, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    calc
      _ = ∫ s in Ioo c d, χ ((t : ℝ) - s) * m s := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        dsimp only
        rw [integral_const_mul]
        change χ ((t : ℝ) - s) *
          (∫ x, f x ∂(ν (projIcc a b hab (projIcc c d hcd s)) : Measure E)) = _
        rw [projIcc_of_mem hcd (Ioo_subset_Icc_self hs)]
      _ = ∫ s, χ ((t : ℝ) - s) * m s := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro s hs
        by_cases hn : χ ((t : ℝ) - s) = 0
        · rw [hn, zero_mul]
        · have hnorm' := abs_le.mp (hχsupport ((t : ℝ) - s) hn)
          exact (hs ⟨by linarith [t.property.1], by linarith [t.property.2]⟩).elim
  rw [hpair, ← htime]
  exact norm_product_kernel_pairing_sub_time_average_le η σ hχ hcχ hχ0 t
    hmass hψi hψ0 hψmass hψsupport f hf

/-- The actual product-kernel marginals of stationary extensions converge
narrowly to the prescribed original law at every fixed closed time. Both
buffer endpoints may vary with the index; the original endpoints are included. -/
theorem tendsto_stationary_product_kernel_probability
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {c d ε r : ℕ → ℝ} (hcd : ∀ n, c n ≤ d n)
    (hca : ∀ n, c n + ε n < a) (hbd : ∀ n, b < d n - ε n)
    {χ : ℕ → ℝ → ℝ} (hχ : ∀ n, Continuous (χ n))
    (hcχ : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n s, 0 ≤ χ n s)
    (hχmass : ∀ n, ∫ s, χ n s = 1)
    (hχsupport : ∀ n s, s ∈ Function.support (χ n) → |s| ≤ ε n)
    (hχshrink : Tendsto (fun n => Function.support (χ n)) atTop (𝓝 0).smallSets)
    {ψ : ℕ → E → ℝ} (hψ : ∀ n, Continuous (ψ n))
    (hcψ : ∀ n, HasCompactSupport (ψ n)) (hψ0 : ∀ n x, 0 ≤ ψ n x)
    (hψmass : ∀ n, ∫ x, ψ n x ∂σ = 1)
    (hψsupport : ∀ n x, ψ n x ≠ 0 → ‖x‖ ≤ r n)
    (hr : Tendsto r atTop (𝓝 0))
    (νs : ℕ → Icc a b → ProbabilityMeasure E)
    (hlaw : ∀ n, let νe : C(Icc (c n) (d n), ProbabilityMeasure E) :=
        ⟨fun s => ν (projIcc a b hab (s : ℝ)),
          ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
      ∀ t : Icc a b, (νs n t : Measure E) = σ.withDensity (fun x => ENNReal.ofReal
        (∫ z, χ n ((t : ℝ) - z.1) * ψ n (x - z.2) ∂occupationMeasure (hcd n) νe))) :
    ∀ t : Icc a b, Tendsto (fun n => νs n t) atTop (𝓝 (ν t)) := by
  intro t
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hLip
  obtain ⟨L, hL⟩ := hLip
  let F : E →ᵇ ℝ :=
    { toFun := f
      continuous_toFun := hL.continuous
      map_bounded' := hbounded }
  let m : ℝ → ℝ := fun s => ∫ x, F x ∂(ν (projIcc a b hab s) : Measure E)
  have hm : Continuous m :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp
      (ν.continuous.comp continuous_projIcc)
  have htime : Tendsto
      (fun n => (χ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ] m) t) atTop (𝓝 (m t)) :=
    convolution_tendsto_right (Eventually.of_forall hχ0) (Eventually.of_forall hχmass)
      hχshrink (Eventually.of_forall fun _ => hm.aestronglyMeasurable)
      ((hm.tendsto t).comp tendsto_snd) tendsto_const_nhds
  have herr : Tendsto (fun n => (∫ x, F x ∂(νs n t : Measure E)) -
      (χ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ] m) t) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n =>
      norm_stationary_product_kernel_pairing_sub_time_convolution_le hab (hcd n)
        (hca n) (hbd n) ν σ (hχ n) (hcχ n) (hχ0 n) (hχmass n) (hχsupport n)
        (hψ n) (hcψ n) (hψ0 n) (hψmass n) (hψsupport n) t F hL (νs n t) (hlaw n t))
    simpa only [mul_zero] using hr.const_mul (L : ℝ)
  have hsum := herr.add htime
  simp only [sub_add_cancel, zero_add] at hsum
  have ht : projIcc a b hab (t : ℝ) = t := projIcc_of_mem hab t.property
  have hF (x : E) : F x = f x := rfl
  simpa only [m, ht, hF] using hsum

omit [SecondCountableTopology E] in
/-- Adding a vanishing amount of a fixed stationary probability law preserves
the actual narrow limit. The premise is the literal convex-mixture measure. -/
theorem tendsto_probability_mixture_of_weight_tendsto_zero
    {νs νs' : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hν : Tendsto νs atTop (𝓝 ν)) (τ : ProbabilityMeasure E)
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδ1 : ∀ n, δ n ≤ 1)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hlaw : ∀ n, (νs' n : Measure E) =
      ENNReal.ofReal (1 - δ n) • (νs n : Measure E) +
        ENNReal.ofReal (δ n) • (τ : Measure E)) :
    Tendsto νs' atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have heq (n : ℕ) : (∫ x, f x ∂(νs' n : Measure E)) =
      (1 - δ n) * (∫ x, f x ∂(νs n : Measure E)) +
        δ n * (∫ x, f x ∂(τ : Measure E)) := by
    rw [hlaw n, integral_add_measure
      ((f.integrable (μ := (νs n : Measure E))).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable (μ := (τ : Measure E))).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hδ1 n)), ENNReal.toReal_ofReal (hδ0 n)]
    rfl
  simp_rw [heq]
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using
    ((h1.sub hδ).mul hf).add (hδ.mul_const (∫ x, f x ∂(τ : Measure E)))

end SpaceTimeHWI.Kinetic

end
