/-
Actual current-error bounds for positive measure regularization.
-/
module

public import SpaceTimeHWI.Kinetic.RegularizedContinuityEquation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-observable errors of literal regularized currents

The regularized drift is the quotient of the actual convolved current by its
actual convolved density, with a positive stationary background. Its weighted
error against a common bounded observable is bounded by the averaged original
error. The background contributes its explicit error term.

The convolution measure may be singular. Product integrability is derived
before Fubini, and the target is the genuine density measure. These are
ordinary providers for the compact localization limit, not an assertion of
rough superposition or a global integrability premise on the source drift.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

section Pointwise

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Multiplication by the positive total density cancels the actual quotient.
The resulting error is controlled by the original kernel-averaged error and
the stationary zero-current background. -/
theorem weighted_norm_regularized_quotient_sub_le
    {η : Measure X} {k : X → ℝ} {G : X → F}
    (hk : Integrable k η) (hk0 : ∀ x, 0 ≤ k x)
    (hG : Integrable (fun x => k x • G x) η)
    {α q : ℝ} (hα : 0 ≤ α) (hq : 0 ≤ q)
    (hpos : 0 < α * (∫ x, k x ∂η) + q) (v : F) :
    (α * (∫ x, k x ∂η) + q) *
        ‖(α * (∫ x, k x ∂η) + q)⁻¹ • (α • ∫ x, k x • G x ∂η) - v‖ ≤
      α * (∫ x, k x * ‖G x - v‖ ∂η) + q * ‖v‖ := by
  let r := ∫ x, k x ∂η
  let j := ∫ x, k x • G x ∂η
  have heq : (∫ x, k x • (G x - v) ∂η) = j - r • v := by
    simp_rw [smul_sub]
    rw [integral_sub hG (hk.smul_const v), integral_smul_const]
  have hid : (α * r + q) • ((α * r + q)⁻¹ • (α • j) - v) =
      α • (j - r • v) - q • v := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
      add_smul, mul_smul, smul_sub]
    abel
  calc
    _ = ‖(α * r + q) • ((α * r + q)⁻¹ • (α • j) - v)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    _ = ‖α • (j - r • v) - q • v‖ := congrArg norm hid
    _ ≤ ‖α • (j - r • v)‖ + ‖q • v‖ := norm_sub_le _ _
    _ = α * ‖∫ x, k x • (G x - v) ∂η‖ + q * ‖v‖ := by
      rw [← heq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hα, abs_of_nonneg hq]
    _ ≤ α * (∫ x, k x * ‖G x - v‖ ∂η) + q * ‖v‖ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ hα
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 _)] using
        norm_integral_le_integral_norm (fun x => k x • (G x - v))

end Pointwise

section MeasureConvolution

variable {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {η σ : Measure X} [SFinite η] [SFinite σ] [σ.IsAddRightInvariant]

omit [CompleteSpace F] in
/-- Translation invariance of the output measure makes the literal kernel
times a singular-measure current genuinely product integrable. -/
theorem integrable_measure_current_kernel
    {k : X → ℝ} {G : X → F} (hk : Integrable k σ) (hG : Integrable G η) :
    Integrable (fun z : X × X => k (z.2 - z.1) • G z.1) (η.prod σ) := by
  have hs : MeasurePreserving (fun z : X × X => (z.1, z.2 - z.1))
      (η.prod σ) (η.prod σ) :=
    (MeasurePreserving.id η).skew_product
      (measurable_snd.sub measurable_fst)
      (Eventually.of_forall fun x => (measurePreserving_sub_right σ x).map_eq)
  exact hs.integrable_comp_of_integrable (hk.smul_prod hG).swap

variable [IsFiniteMeasure η]

/-- The actual convolved current and positive stationary background give an
integrable quotient error under their literal density measure. The upper bound
uses one common bounded continuous observable on both original and smoothed
variables. The spatial region is arbitrary; the background need only be
integrable there. -/
theorem integral_regularized_current_sub_le
    {k : X → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hki : Integrable k σ) (hk0 : ∀ x, 0 ≤ k x)
    {G : X → F} (hG : Integrable G η)
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 < p x)
    {S : Set X} (hpi : IntegrableOn p S σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (B : X →ᵇ F) :
    let r := fun y => ∫ x, k (y - x) ∂η
    let j := fun y => ∫ x, k (y - x) • G x ∂η
    let q := fun y => (1 - δ) * r y + δ * p y
    let b := fun y => (q y)⁻¹ • ((1 - δ) • j y)
    Integrable (fun y => b y - B y) ((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y))) ∧
      (∫ y, ‖b y - B y‖ ∂((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y)))) ≤
        (1 - δ) * (∫ x, ∫ y, k (y - x) * ‖G x - B y‖ ∂σ ∂η) +
          δ * (∫ y in S, p y * ‖B y‖ ∂σ) := by
  intro r j q b
  have hα : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hr0 (y : X) : 0 ≤ r y := integral_nonneg fun x => hk0 (y - x)
  have hq0 (y : X) : 0 < q y :=
    add_pos_of_nonneg_of_pos (mul_nonneg hα (hr0 y)) (mul_pos hδ0 (hp0 y))
  obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuous hk
  have hky (y : X) : Integrable (fun x => k (y - x)) η :=
    (integrable_const C).mono'
      (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (y - x))
  have hGy (y : X) : Integrable (fun x => k (y - x) • G x) η :=
    hG.bdd_smul C (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (y - x))
  have hkp : Integrable (fun z : X × X => k (z.2 - z.1)) (η.prod σ) := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_measure_current_kernel hki (integrable_const (1 : ℝ) : Integrable _ η)
  have hGp := integrable_measure_current_kernel hki hG
  have hBp : Integrable (fun z : X × X => k (z.2 - z.1) • B z.2) (η.prod σ) :=
    hkp.smul_bdd ‖B‖ (B.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => B.norm_coe_le_norm z.2)
  have hdiff : Integrable (fun z : X × X => k (z.2 - z.1) • (G z.1 - B z.2))
      (η.prod σ) := by
    simpa only [smul_sub, Pi.sub_def] using hGp.sub hBp
  have herr : Integrable (fun z : X × X => k (z.2 - z.1) * ‖G z.1 - B z.2‖)
      (η.prod σ) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 _)] using hdiff.norm
  have hri : Integrable r σ := hkp.integral_prod_right
  have hji : Integrable j σ := hGp.integral_prod_right
  have hqi : Integrable q (σ.restrict S) :=
    (hri.restrict.const_mul (1 - δ)).add (hpi.const_mul δ)
  have hqm : AEStronglyMeasurable q (σ.restrict S) :=
    (hri.restrict.aestronglyMeasurable.const_mul (1 - δ)).add
      (hp.aestronglyMeasurable.const_mul δ)
  have hres : Integrable (fun y => (1 - δ) • j y - q y • B y) (σ.restrict S) :=
    (hji.restrict.smul (1 - δ)).sub
      (hqi.smul_bdd ‖B‖ B.continuous.aestronglyMeasurable
        (Eventually.of_forall B.norm_coe_le_norm))
  have hcancel (y : X) : q y • (b y - B y) = (1 - δ) • j y - q y • B y := by
    dsimp only [b]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (hq0 y).ne', one_smul]
  have hweighted : Integrable (fun y => q y • (b y - B y)) (σ.restrict S) :=
    hres.congr (Eventually.of_forall fun y => (hcancel y).symm)
  have hDensity : AEMeasurable (fun y => ENNReal.ofReal (q y)) (σ.restrict S) :=
    hqm.aemeasurable.ennreal_ofReal
  have hfinite : ∀ᵐ y ∂σ.restrict S, ENNReal.ofReal (q y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hbi : Integrable (fun y => b y - B y)
      ((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y))) := by
    apply (integrable_withDensity_iff_integrable_smul₀' hDensity hfinite).2
    simpa only [ENNReal.toReal_ofReal (hq0 _).le] using hweighted
  refine ⟨hbi, ?_⟩
  have hpn : Integrable (fun y => p y * ‖B y‖) (σ.restrict S) :=
    hpi.mul_bdd B.continuous.norm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs, abs_norm] using B.norm_coe_le_norm y)
  have hwNorm : Integrable (fun y => q y * ‖b y - B y‖) (σ.restrict S) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hq0 _)] using hweighted.norm
  have hu : Integrable (fun y => (1 - δ) * (∫ x, k (y - x) * ‖G x - B y‖ ∂η) +
      δ * (p y * ‖B y‖)) (σ.restrict S) := by
    simpa only [Pi.add_def] using
      (herr.integral_prod_right.restrict.const_mul (1 - δ)).add (hpn.const_mul δ)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hDensity hfinite]
  simp only [ENNReal.toReal_ofReal (hq0 _).le, smul_eq_mul]
  calc
    _ ≤ ∫ y in S, (1 - δ) * (∫ x, k (y - x) * ‖G x - B y‖ ∂η) +
        δ * (p y * ‖B y‖) ∂σ := by
      apply integral_mono hwNorm hu
      intro y
      simpa only [mul_assoc] using weighted_norm_regularized_quotient_sub_le
        (hky y) (fun x => hk0 (y - x)) (hGy y) hα
        (mul_nonneg hδ0.le (hp0 y).le) (hq0 y) (B y)
    _ = (1 - δ) * (∫ y in S, ∫ x, k (y - x) * ‖G x - B y‖ ∂η ∂σ) +
        δ * (∫ y in S, p y * ‖B y‖ ∂σ) := by
      rw [integral_add (herr.integral_prod_right.restrict.const_mul (1 - δ))
        (hpn.const_mul δ), integral_const_mul, integral_const_mul]
    _ ≤ (1 - δ) * (∫ y, ∫ x, k (y - x) * ‖G x - B y‖ ∂η ∂σ) +
        δ * (∫ y in S, p y * ‖B y‖ ∂σ) := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ hα
      exact integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun y => integral_nonneg fun x =>
          mul_nonneg (hk0 _) (norm_nonneg _)) herr.integral_prod_right
    _ = _ := by
      rw [← integral_integral_swap (f := fun x y => k (y - x) * ‖G x - B y‖) herr]

omit [CompleteSpace F] in
/-- A normalized nonnegative kernel compares the actual averaged current
error with the original error. Only oscillations of the common observable on
the kernel support occur, including for a singular original measure. -/
theorem integral_measure_current_kernel_error_le
    {k : X → ℝ} (hki : Integrable k σ) (hk0 : ∀ x, 0 ≤ k x)
    (hkmass : ∫ x, k x ∂σ = 1) {G : X → F} (hG : Integrable G η)
    (B : X →ᵇ F) {ε : ℝ}
    (hosc : ∀ᵐ x ∂η, ∀ y, k (y - x) ≠ 0 → ‖B x - B y‖ ≤ ε) :
    (∫ x, ∫ y, k (y - x) * ‖G x - B y‖ ∂σ ∂η) ≤
      (∫ x, ‖G x - B x‖ ∂η) + ε * η.real univ := by
  have hkp : Integrable (fun z : X × X => k (z.2 - z.1)) (η.prod σ) := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_measure_current_kernel hki (integrable_const (1 : ℝ) : Integrable _ η)
  have hGp := integrable_measure_current_kernel hki hG
  have hBp : Integrable (fun z : X × X => k (z.2 - z.1) • B z.2) (η.prod σ) :=
    hkp.smul_bdd ‖B‖ (B.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => B.norm_coe_le_norm z.2)
  have herr : Integrable (fun z : X × X => k (z.2 - z.1) * ‖G z.1 - B z.2‖)
      (η.prod σ) := by
    have hi := (hGp.sub hBp).norm
    simpa only [Pi.sub_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hk0 _)] using hi
  have hBi : Integrable (fun x => B x) η :=
    (integrable_const ‖B‖).mono' B.continuous.aestronglyMeasurable
      (Eventually.of_forall B.norm_coe_le_norm)
  have hGi : Integrable (fun x => G x - B x) η := by
    simpa only [Pi.sub_def] using hG.sub hBi
  have hri : Integrable (fun x => ‖G x - B x‖ + ε) η := by
    simpa only [Pi.add_def] using hGi.norm.add (integrable_const ε)
  calc
    _ ≤ ∫ x, ‖G x - B x‖ + ε ∂η := by
      apply integral_mono_ae herr.integral_prod_left hri
      filter_upwards [hosc, herr.prod_right_ae] with x hx hxi
      calc
        _ ≤ ∫ y, k (y - x) * (‖G x - B x‖ + ε) ∂σ := by
          apply integral_mono hxi ((hki.comp_sub_right x).mul_const _)
          intro y
          change k (y - x) * ‖G x - B y‖ ≤ k (y - x) * (‖G x - B x‖ + ε)
          by_cases hy : k (y - x) = 0
          · rw [hy, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (hk0 _)
            have htri : ‖G x - B y‖ ≤ ‖G x - B x‖ + ‖B x - B y‖ := by
              simpa only [dist_eq_norm] using dist_triangle (G x) (B x) (B y)
            exact htri.trans (add_le_add le_rfl (hx y hy))
        _ = ‖G x - B x‖ + ε := by
          rw [integral_mul_const, integral_sub_right_eq_self, hkmass, one_mul]
    _ = _ := by
      rw [integral_add hGi.norm (integrable_const ε), integral_const]
      simp only [smul_eq_mul, mul_comm]

/-- Explicit common-observable contraction for the actual positive
regularization, with its kernel oscillation and stationary-background errors.
No convergence premise is introduced. -/
theorem integral_regularized_current_sub_le_of_kernel_oscillation
    {k : X → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hki : Integrable k σ) (hk0 : ∀ x, 0 ≤ k x) (hkmass : ∫ x, k x ∂σ = 1)
    {G : X → F} (hG : Integrable G η)
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 < p x)
    {S : Set X} (hpi : IntegrableOn p S σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (B : X →ᵇ F) {ε : ℝ}
    (hosc : ∀ᵐ x ∂η, ∀ y, k (y - x) ≠ 0 → ‖B x - B y‖ ≤ ε) :
    let r := fun y => ∫ x, k (y - x) ∂η
    let j := fun y => ∫ x, k (y - x) • G x ∂η
    let q := fun y => (1 - δ) * r y + δ * p y
    let b := fun y => (q y)⁻¹ • ((1 - δ) • j y)
    Integrable (fun y => b y - B y) ((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y))) ∧
      (∫ y, ‖b y - B y‖ ∂((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y)))) ≤
        (1 - δ) * ((∫ x, ‖G x - B x‖ ∂η) + ε * η.real univ) +
          δ * (∫ y in S, p y * ‖B y‖ ∂σ) := by
  intro r j q b
  obtain ⟨hi, hle⟩ := integral_regularized_current_sub_le hk hkc hki hk0 hG hp hp0
    hpi hδ0 hδ1 B
  refine ⟨hi, hle.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (integral_measure_current_kernel_error_le hki hk0 hkmass hG B hosc)
    (sub_nonneg.mpr hδ1)) le_rfl

omit [NormedSpace ℝ F] [CompleteSpace F] [BorelSpace X] [SecondCountableTopology X]
  [SFinite η] [SFinite σ]
  [σ.IsAddRightInvariant] [IsFiniteMeasure η] in
/-- Compact concentration and shrinking supports derive the common-observable
oscillation estimate for every bounded continuous comparator. No global
uniform continuity of that comparator is required. -/
theorem eventually_kernel_oscillation_of_compact_concentration
    {ι : Type*} {l : Filter ι} {η : Measure X}
    {K : Set X} (hK : IsCompact K) (hconc : η Kᶜ = 0)
    {ks : ι → X → ℝ}
    (hshrink : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ z, ks i z ≠ 0 → ‖z‖ < r)
    (B : X →ᵇ F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᵐ x ∂η, ∀ y, ks i (y - x) ≠ 0 → ‖B x - B y‖ ≤ ε := by
  have hU := hK.uniformContinuousAt_of_continuousAt B
    (fun _ _ => B.continuous.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨r, hr, hclose⟩ := Metric.mem_uniformity_dist.mp hU
  have hKae : ∀ᵐ x ∂η, x ∈ K := (ae_iff).2 hconc
  filter_upwards [hshrink r hr] with i hi
  filter_upwards [hKae] with x hx
  intro y hy
  have hd : dist x y < r := by
    rw [dist_comm, dist_eq_norm]
    exact hi (y - x) hy
  have hval := hclose hd hx
  change dist (B x) (B y) < ε at hval
  rw [dist_eq_norm] at hval
  exact hval.le

end MeasureConvolution

end SpaceTimeHWI.Kinetic

end
