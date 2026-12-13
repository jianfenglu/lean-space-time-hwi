/-
Talagrand T2(K) inequality for strongly convex Gibbs measures (Cordero--Erausquin),
with finite-entropy second-moment bounds (2.12) and Wasserstein-current control (2.11).
-/
module

public import SpaceTimeHWI.Probability.Gibbs
public import SpaceTimeHWI.Probability.GibbsExponential
public import SpaceTimeHWI.Probability.ConditionalGaussian
public import SpaceTimeHWI.Probability.VelocityFisher
public import SpaceTimeHWI.Analysis.Semiconvex
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import SpaceTimeHWI.Algebra.MatrixLogDet
import SpaceTimeHWI.Analysis.EnergyCutoff
import SpaceTimeHWI.Probability.ConditionalEntropy
import SpaceTimeHWI.Probability.ConditionalGaussianHWI
import SpaceTimeHWI.Probability.EntropyConvergence
import SpaceTimeHWI.Probability.GaussianHWI
import SpaceTimeHWI.Transport.ConvexStressIBP
import SpaceTimeHWI.Transport.CouplingStability
import SpaceTimeHWI.Transport.MapUniqueness
import SpaceTimeHWI.Transport.TransportJacobian
import MathlibExt.MeasureTheory.OptimalTransport.Brenier
import MathlibExt.MeasureTheory.OptimalTransport.Existence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong-convexity Talagrand inequality and entropy-moment / current bounds

Under smooth `K`-strong convexity `∇²U ≥ K I` (`K > 0`), without any upper Hessian
bound or extra growth/integrability assumptions:

1. `integrable_exp_neg_of_strong_convex` and
   `lintegral_norm_sq_gibbsMeasure_lt_top_of_strong_convex` derive `Z_x < ∞` and
   finite second moments of `μ_X = gibbsMeasure volume U hZ` and `μ = μ_X ⊗ κ_v`.
2. `talagrand_of_strong_convex` proves Talagrand's `T₂(K)` inequality
   `W₂(σ, μ_X)² ≤ (2 / K) Ent(σ | μ_X)` via Brenier's theorem, Villani's transport
   Jacobian formula, radial cutoff integration by parts, and dominated/tight
   density approximation; `talagrand_stdGaussian` specializes to `stdGaussian`.
3. `integral_norm_sq_stdGaussian`, `lintegral_norm_sq_le_of_talagrand`,
   `lintegral_vel_norm_sq_le_of_klDiv`, `phase_second_moments_le_of_talagrand_klDiv`, and
   `lintegral_phase_norm_sq_lt_top_of_talagrand_klDiv` establish `(2.12)`
   (`eq:entropy-second-moment`): both quantitative finite-entropy second-moment bounds
   and finite second moments under spatial `T₂(ρ)`.
4. `abs_current_sq_le_two_div_rho_mul_spatial_entropy_mul_fisher_of_talagrand` and
   `abs_current_le_inv_sqrt_mul_entropy_of_talagrand` establish both inequalities of
   `(2.11)` (`eq:current-t2`): `|C_{μ_X}(g)|² ≤ (2 / ρ) Ent_{μ_X}(q) I_v(g)` and
   `|C_{μ_X}(g)| ≤ ρ^{-1/2} Ent_μ(g)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set TopologicalSpace Metric
open MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Existence
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Transport
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology BigOperators BoundedContinuousFunction

namespace SpaceTimeHWI.Probability

set_option autoImplicit false

section StrongConvexIntegrability

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) (0 : ℂ) (0 : V)
  refine h.re.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [zero_mul, add_zero, RCLike.re_to_complex,
    show (-(a : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2) = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_re]

private lemma strong_convex_potential_lower_bound
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    ∃ C : ℝ, ∀ x : V, (K / 4 : ℝ) * ‖x‖ ^ 2 - C ≤ U x := by
  let C : ℝ := ‖fderiv ℝ U 0‖ ^ 2 / K - U 0
  refine ⟨C, fun x => ?_⟩
  have hq := quadratic_lower_bound_of_hessian_lower_bound (hU.of_le (by norm_num)) hHessian 0 x
  rw [sub_zero] at hq
  have hlin : -(‖fderiv ℝ U 0‖ * ‖x‖) ≤ fderiv ℝ U 0 x := by
    have h1 := (fderiv ℝ U 0).le_opNorm x
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (fderiv ℝ U 0 x)]
  have hyoung : ‖fderiv ℝ U 0‖ * ‖x‖ ≤ (K / 4 : ℝ) * ‖x‖ ^ 2 + ‖fderiv ℝ U 0‖ ^ 2 / K := by
    have hsq : 0 ≤ (Real.sqrt (K / 4) * ‖x‖ - ‖fderiv ℝ U 0‖ / Real.sqrt K) ^ 2 := sq_nonneg _
    have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hsqK4 : Real.sqrt (K / 4) = Real.sqrt K / 2 := by
      rw [Real.sqrt_div hK.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hK.le,
      mul_assoc] at hsq
    have hmid : Real.sqrt (K / 4) * ‖x‖ * (‖fderiv ℝ U 0‖ / Real.sqrt K) =
        (1 / 2 : ℝ) * (‖fderiv ℝ U 0‖ * ‖x‖) := by
      rw [hsqK4]
      field_simp [hsqK.ne']
    rw [hmid] at hsq
    linarith
  dsimp only [C]
  linarith [hq, hlin, hyoung]

/-- A smooth `K`-strongly convex potential (`K > 0`) has finite partition integral `Z_x < ∞`. -/
theorem integrable_exp_neg_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    Integrable (fun x : V => Real.exp (-U x)) volume := by
  obtain ⟨C, hlb⟩ := strong_convex_potential_lower_bound hU hK hHessian
  have hgauss := integrable_exp_neg_mul_norm_sq (d := d) (a := K / 4) (by positivity)
  refine (hgauss.const_mul (Real.exp C)).mono' (Real.continuous_exp.comp hU.continuous.neg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith [hlb x]

/-- Under `K > 0`, `gibbsMeasure volume U hZ` has integrable squared norm. -/
theorem integrable_norm_sq_gibbsMeasure_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume) :
    Integrable (fun x : V => ‖x‖ ^ 2) (gibbsMeasure volume U hZ) := by
  obtain ⟨C, hlb⟩ := strong_convex_potential_lower_bound hU hK hHessian
  let Zx : ℝ := ∫ y : V, Real.exp (-U y)
  have hZx_pos : 0 < Zx := gibbs_partition_pos hZ
  have hmeas : Measurable (fun x : V => Real.exp (-U x) / Zx) :=
    (hU.continuous.measurable.neg.exp).div_const Zx
  rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hgauss := integrable_exp_neg_mul_norm_sq (d := d) (a := K / 8) (by positivity)
  refine (hgauss.const_mul ((8 / K) * Real.exp C / Zx)).mono' ?_ ?_
  · refine ((hmeas.ennreal_ofReal.ennreal_toReal).smul (measurable_id.norm.pow_const 2)).aestronglyMeasurable
  · filter_upwards with x
    have hnn : 0 ≤ Real.exp (-U x) / Zx := div_nonneg (Real.exp_pos _).le hZx_pos.le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    have hsq_exp : ‖x‖ ^ 2 ≤ (8 / K) * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2) := by
      have h1 := Real.add_one_le_exp ((K / 8 : ℝ) * ‖x‖ ^ 2)
      have h2 : (K / 8 : ℝ) * ‖x‖ ^ 2 ≤ Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2) := by linarith
      calc
        ‖x‖ ^ 2 = (8 / K) * ((K / 8 : ℝ) * ‖x‖ ^ 2) := by field_simp [hK.ne']
        _ ≤ (8 / K) * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexp_U : Real.exp (-U x) ≤ Real.exp C * Real.exp (-(K / 4 : ℝ) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hlb x])
    calc
      (Real.exp (-U x) / Zx) * ‖x‖ ^ 2
          ≤ (Real.exp C * Real.exp (-(K / 4 : ℝ) * ‖x‖ ^ 2) / Zx) *
              ((8 / K) * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2)) := by
            gcongr
      _ = ((8 / K) * Real.exp C / Zx) * Real.exp (-(K / 8 : ℝ) * ‖x‖ ^ 2) := by
            have he : Real.exp (-(K / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2) =
                Real.exp (-(K / 8 : ℝ) * ‖x‖ ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              Real.exp C * Real.exp (-(K / 4 : ℝ) * ‖x‖ ^ 2) / Zx *
                  (8 / K * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2))
                  = ((8 / K) * Real.exp C / Zx) *
                      (Real.exp (-(K / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp ((K / 8 : ℝ) * ‖x‖ ^ 2)) := by
                    ring
              _ = ((8 / K) * Real.exp C / Zx) * Real.exp (-(K / 8 : ℝ) * ‖x‖ ^ 2) := by rw [he]

/-- Under `K > 0`, `gibbsMeasure volume U hZ` has finite extended second moment. -/
theorem lintegral_norm_sq_gibbsMeasure_lt_top_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume) :
    (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂gibbsMeasure volume U hZ) < ⊤ := by
  have hint := integrable_norm_sq_gibbsMeasure_of_strong_convex hU hK hHessian hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Under `K > 0`, the product Gibbs measure `μ = μ_X ⊗ stdGaussian V` has finite second moment. -/
theorem lintegral_phase_norm_sq_lt_top_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤ := by
  intro μ
  have hx := lintegral_norm_sq_gibbsMeasure_lt_top_of_strong_convex hU hK hHessian hZ
  have hv : (∫⁻ v : V, ENNReal.ofReal (‖v‖ ^ 2) ∂stdGaussian V) < ⊤ := by
    have h0 := lintegral_eNorm_sq_stdGaussian_lt_top (d := d)
    have heq : (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) = fun v : V => ‖v‖ₑ ^ (2 : ℝ) := by
      funext v; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq]
  have h1 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2) ∂μ) < ⊤ := by
    dsimp only [μ]
    rw [lintegral_prod_symm _ (by fun_prop)]
    simpa [lintegral_const, measure_univ, one_mul] using hx
  have h2 : (∫⁻ z : P, ENNReal.ofReal (‖z.2‖ ^ 2) ∂μ) < ⊤ := by
    dsimp only [μ]
    rw [lintegral_prod _ (by fun_prop)]
    simpa [lintegral_const, measure_univ, mul_one] using hv
  have hle : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) ≤
      (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2) ∂μ) + ∫⁻ z : P, ENNReal.ofReal (‖z.2‖ ^ 2) ∂μ := by
    rw [← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

end StrongConvexIntegrability

section TalagrandStrongConvex

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma exists_radial_cutoff_seq :
    ∃ χ : ℕ → V → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ContDiff ℝ 1 (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n, HasCompactSupport (χ n)) ∧
      (∀ x, ∀ᶠ n in atTop, χ n x = 1) ∧
      (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C / (n + 1 : ℝ)) := by
  obtain ⟨φ, K, hK, hφ_c, _, hφ01, hφ1, hφ0, hφd0, hφdb⟩ :=
    SpaceTimeHWI.Analysis.exists_smooth_energy_cutoff_profile
  let χ : ℕ → V → ℝ := fun n x => φ (‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2)
  refine ⟨χ, 4 * K, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hid : ContDiff ℝ ∞ (fun x : V => ⟪x, x⟫) := ContDiff.inner ℝ contDiff_id contDiff_id
    have hq : ContDiff ℝ ∞ (fun x : V => ‖x‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
      convert hid.div_const ((n + 1 : ℝ) ^ 2) using 1
      funext x
      rw [real_inner_self_eq_norm_sq]
    exact (hφ_c.comp hq).of_le (by simp)
  · exact fun n x => hφ01 _
  · intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (2 * (n + 1 : ℝ)))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hsq : 2 ≤ ‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    exact hx (hφ0 _ hsq)
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hRn : ‖x‖ ≤ (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hsq : ‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]
      nlinarith [norm_nonneg x]
    exact hφ1 _ hsq
  · intro n x
    let R : ℝ := (n + 1 : ℝ)
    have hR : 0 < R := by positivity
    let q : V → ℝ := fun y => ‖y‖ ^ 2 / R ^ 2
    have hsq_deriv : HasFDerivAt (fun y : V => ‖y‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x)) x := by
      have h1 := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
      convert h1 using 1
      · funext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext v; simp [two_smul, real_inner_comm]
    have hq_deriv : HasFDerivAt q ((R ^ 2)⁻¹ • ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x))) x := by
      simpa [q, div_eq_inv_mul] using hsq_deriv.const_mul (R ^ 2)⁻¹
    have hφ_deriv : HasDerivAt φ (deriv φ (q x)) (q x) :=
      (hφ_c.differentiable (by simp) _).hasDerivAt
    have hχ_deriv : HasFDerivAt (χ n)
        (deriv φ (q x) • ((R ^ 2)⁻¹ • ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x)))) x :=
      hφ_deriv.comp_hasFDerivAt x hq_deriv
    rw [hχ_deriv.fderiv]
    by_cases hgt : 2 < q x
    · rw [hφd0 (q x) (Or.inr hgt), zero_smul, norm_zero]
      positivity
    · push Not at hgt
      have hx_le : ‖x‖ ≤ 2 * R := by
        have h1 : ‖x‖ ^ 2 ≤ 2 * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hgt
        have h2 : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
        nlinarith [norm_nonneg x]
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
      calc
        |deriv φ (q x)| * ((R ^ 2)⁻¹ * (2 * ‖x‖))
          ≤ K * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by gcongr; exact hφdb _
        _ = (4 * K) / R := by field_simp; ring

private lemma divMat_scalar_one_inner {φ : V → ℝ} (hφ : ContDiff ℝ 1 φ) (x v : V) :
    ⟪v, divMat (fun y : V => φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) x⟫ = fderiv ℝ φ x v := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hinner : ⟪v, divMat (fun y : V => φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) x⟫ =
      ∑ i : Fin d, v i * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    change (∑ j : Fin d, fderiv ℝ (fun y : V => (φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x
        (EuclideanSpace.single j (1 : ℝ))) = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
    calc
      (∑ j : Fin d, fderiv ℝ (fun y : V => (φ y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x
          (EuclideanSpace.single j (1 : ℝ)))
          = ∑ j : Fin d, if i = j then fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
      _ = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by simp
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h.symm
  have hlin : fderiv ℝ φ x v = ∑ i : Fin d, v i * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  exact hinner.trans hlin.symm

/-- **Talagrand `T_2(K)` for compactly supported bounded densities** (`eq:spatial-t2`),
proved via Brenier's theorem, Villani's transport Jacobian formula, and compact radial
cutoff stress integration by parts (no upper Hessian bound or `U ∈ L¹(μ_X)` assumption). -/
private lemma talagrand_compact_bounded_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {s : V → ℝ} (hs_meas : Measurable s) (hs_nn : ∀ y, 0 ≤ s y)
    {L M : ℝ} (hL : ∀ y, s y ≤ L) (hM : ∀ y, M < ‖y‖ → s y = 0)
    (hmass : (∫ y, s y ∂gibbsMeasure volume U hZ) = 1) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    let σ : ProbabilityMeasure V :=
      ⟨μ_X.withDensity (fun y => ENNReal.ofReal (s y)),
        isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hs_nn) hmass⟩
    transportCost 2 σ μ_X_pm ≤ ENNReal.ofReal (2 / K) * klDiv (σ : Measure V) μ_X := by
  intro μ_X μ_X_pm σ
  have hL_nn : 0 ≤ L := (hs_nn 0).trans (hL 0)
  have hM_nn : 0 ≤ M := by
    by_contra hM_lt
    push Not at hM_lt
    have hs0 : s = 0 := funext fun y => hM y (lt_of_lt_of_le hM_lt (norm_nonneg y))
    rw [hs0] at hmass
    simp at hmass
  have hμX_2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    change (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    have heq : (fun x : V => ‖x‖ₑ ^ (2 : ℝ)) = fun x : V => ENNReal.ofReal (‖x‖ ^ 2) := by
      funext x; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]
    exact lintegral_norm_sq_gibbsMeasure_lt_top_of_strong_convex hU hK hHessian hZ
  have hσ_supp : ∀ᵐ y ∂(σ : Measure V), ‖y‖ ≤ M := by
    have hnull : (σ : Measure V) {y : V | M < ‖y‖} = 0 := by
      change (μ_X.withDensity (fun y => ENNReal.ofReal (s y))) {y : V | M < ‖y‖} = 0
      rw [withDensity_apply _ (measurableSet_lt measurable_const continuous_norm.measurable)]
      have h0 : ∀ y ∈ {y : V | M < ‖y‖}, ENNReal.ofReal (s y) = 0 := fun y hy => by
        rw [hM y hy, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable)
        (fun y hy => by rw [h0 y hy])]
      simp
    exact ae_iff.mpr (by simpa only [not_le] using hnull)
  have hσ_2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (by simp : (∫⁻ _ : V, ENNReal.ofReal (M ^ 2) ∂(σ : Measure V)) < ⊤)
    filter_upwards [hσ_supp] with y hy
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have hμX_ac : (μ_X_pm : Measure V) ≪ volume := gibbsMeasure_absolutelyContinuous hZ
  obtain ⟨T, hT_meas, _πT, _hgraph, _hcouple, hopt_dir, _huniq, U_dom, ψ,
    hU_open, hU_conv, hU_null, hψ_conv, hgrad⟩ :=
    MathlibExt.MeasureTheory.BrenierWanted.brenier μ_X_pm σ hμX_2 hσ_2 hμX_ac
  have hpush : μ_X.map T = (σ : Measure V) := by
    have h := _hcouple.2.symm
    rw [_hgraph] at h
    change Measure.map Prod.snd (Measure.map (fun x : V => (x, T x)) μ_X) = (σ : Measure V) at h
    have hm : Measurable (fun x : V => (x, T x)) := by fun_prop
    rw [Measure.map_map measurable_snd hm] at h
    exact h
  have hcost_eq : (∫⁻ x : V, edist x (T x) ^ (2 : ℝ) ∂μ_X) = transportCost 2 σ μ_X_pm := by
    have hcomm : transportCost 2 μ_X_pm σ = transportCost 2 σ μ_X_pm := by
      have hw := wasserstein_comm (p := 2) μ_X_pm σ
      have hpow := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) hw
      dsimp only [wasserstein] at hpow
      have hp1 : ((transportCost 2 μ_X_pm σ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = transportCost 2 μ_X_pm σ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      have hp2 : ((transportCost 2 σ μ_X_pm ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = transportCost 2 σ μ_X_pm := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      rwa [hp1, hp2] at hpow
    rw [← hcomm, ← hopt_dir, _hgraph]
    change (∫⁻ x : V, edist x (T x) ^ (2 : ℝ) ∂μ_X) =
      ∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂Measure.map (fun x : V => (x, T x)) μ_X
    exact (lintegral_map ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ))
      (measurable_id.prodMk hT_meas)).symm
  have hback : volume ≪ μ_X := absolutelyContinuous_gibbsMeasure hZ
  have hU_vol_null : (volume : Measure V) U_domᶜ = 0 := hback hU_null
  have hU_univ : U_dom = univ :=
    convex_open_eq_univ_of_volume_compl_eq_zero hU_open hU_conv hU_vol_null
  have hψ_univ : ConvexOn ℝ univ ψ := hU_univ ▸ hψ_conv
  have hT_ae : T =ᵐ[volume] gradient ψ := by
    filter_upwards [hback.ae_le hgrad] with x hx
    exact hx.gradient.symm
  let Zx : ℝ := ∫ y : V, Real.exp (-U y)
  have hZx_pos : 0 < Zx := gibbs_partition_pos hZ
  let w_X : V → ℝ := fun x => Real.exp (-U x) / Zx
  have hwX_c1 : ContDiff ℝ 1 w_X := ((hU.neg.exp).div_const Zx).of_le (by simp)
  have hwX_meas : Measurable w_X := hwX_c1.continuous.measurable
  have hwX_pos : ∀ x, 0 < w_X x := fun x => gibbs_density_pos hZ x
  have hμX_def : μ_X = (volume : Measure V).withDensity (fun x => ENNReal.ofReal (w_X x)) := rfl
  have hpush_vol : μ_X.map T =
      (volume : Measure V).withDensity (fun y => ENNReal.ofReal (s y * w_X y)) := by
    rw [hpush]
    change μ_X.withDensity (fun y => ENNReal.ofReal (s y)) = _
    rw [hμX_def, ← withDensity_mul _ hwX_meas.ennreal_ofReal hs_meas.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hwX_pos y).le, mul_comm]
  have hjac := ae_transport_jacobian hψ_univ hT_meas hT_ae
    hwX_meas (Eventually.of_forall fun x => (hwX_pos x).le)
    (hs_meas.mul hwX_meas) (Eventually.of_forall fun y => mul_nonneg (hs_nn y) (hwX_pos y).le)
    hμX_def hpush_vol
  have hT_bd_ae : ∀ᵐ x ∂μ_X, ‖T x‖ ≤ M := by
    exact (ae_map_iff hT_meas.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mp
      (hpush ▸ hσ_supp)
  have hT_int : Integrable T μ_X := by
    refine (integrable_const M).mono' hT_meas.aestronglyMeasurable ?_
    exact hT_bd_ae
  have hx_norm_int : Integrable (fun x : V => ‖x‖) μ_X := by
    have h2 := integrable_norm_sq_gibbsMeasure_of_strong_convex hU hK hHessian hZ
    exact (memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr h2 |>.integrable one_le_two
  have hcost_sq_int : Integrable (fun x : V => ‖T x - x‖ ^ 2) μ_X := by
    have h2 := integrable_norm_sq_gibbsMeasure_of_strong_convex hU hK hHessian hZ
    refine ((h2.const_mul 2).add (integrable_const (2 * M ^ 2))).mono'
      ((hT_meas.sub measurable_id).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hT_bd_ae] with x hTx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖T x - x‖ ≤ ‖x‖ + M := by
      calc
        ‖T x - x‖ ≤ ‖T x‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ M + ‖x‖ := add_le_add hTx le_rfl
        _ = ‖x‖ + M := add_comm _ _
    have hsq : (‖x‖ + M) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg (‖x‖ - M)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hs_kl_int : Integrable (fun y : V => s y * Real.log (s y)) μ_X := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).bddAbove_image
      Real.continuous_mul_log.abs.continuousOn
    refine (integrable_const (max B 0)).mono'
      (hs_meas.mul hs_meas.log).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact (hB ⟨s y, ⟨hs_nn y, hL y⟩, rfl⟩).trans (le_max_left _ _)
  have hkl_ne_top : klDiv (σ : Measure V) μ_X ≠ ⊤ :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hs_meas.aemeasurable
      (Eventually.of_forall hs_nn) hmass).mpr hs_kl_int
  have hkl_eq : (klDiv (σ : Measure V) μ_X).toReal = ∫ y : V, s y * Real.log (s y) ∂μ_X :=
    toReal_klDiv_withDensity_ofReal hs_meas.aemeasurable (Eventually.of_forall hs_nn) hmass hkl_ne_top
  have hlog_T_int : Integrable (fun x : V => Real.log (s (T x))) μ_X := by
    have h1 : Integrable (fun y : V => Real.log (s y)) (μ_X.map T) := by
      rw [hpush]
      change Integrable (fun y : V => Real.log (s y)) (μ_X.withDensity (fun y => ENNReal.ofReal (s y)))
      rw [integrable_withDensity_iff_integrable_smul₀' hs_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hs_kl_int.congr (Eventually.of_forall fun y => ?_)
      simp [ENNReal.toReal_ofReal (hs_nn y), smul_eq_mul]
    exact (integrable_map_measure h1.aestronglyMeasurable hT_meas.aemeasurable).mp h1
  have hlog_T_eq : (∫ x : V, Real.log (s (T x)) ∂μ_X) = (klDiv (σ : Measure V) μ_X).toReal := by
    rw [hkl_eq, ← integral_map hT_meas.aemeasurable
      (hs_meas.log.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.rfl)), hpush]
    change (∫ y : V, Real.log (s y) ∂(μ_X.withDensity (fun y => ENNReal.ofReal (s y)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hs_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hs_nn y), smul_eq_mul]
  -- Radial cutoff integration by parts
  obtain ⟨χ, C_cut, hC_cut, hχ_c1, hχ_bd, hχ_supp, hχ_one, hχ_grad⟩ :=
    exists_radial_cutoff_seq (d := d)
  have hstep_n : ∀ n : ℕ,
      ∫ x : V, χ n x * ((K / 2 : ℝ) * ‖T x - x‖ ^ 2) ∂μ_X ≤
        (∫ x : V, χ n x * Real.log (s (T x)) ∂μ_X) +
          ∫ x : V, ⟪x - T x, fderiv ℝ (χ n) x |> (InnerProductSpace.toDual ℝ V).symm⟫ ∂μ_X := by
    intro n
    let M_n : V → Matrix (Fin d) (Fin d) ℝ := fun x =>
      (χ n x * w_X x) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hMn_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M_n y i j) := fun i j => by
      by_cases hij : i = j
      · subst hij
        simpa [M_n] using (hχ_c1 n).mul hwX_c1
      · simpa [M_n, hij] using (contDiff_const : ContDiff ℝ 1 (fun _ : V => (0 : ℝ)))
    have hMn_supp : HasCompactSupport M_n := by
      refine HasCompactSupport.of_support_subset_isCompact (hχ_supp n).isCompact fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by simp [M_n, notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds])
    have hMn_psd : ∀ x : V, (M_n x).PosSemidef := fun x =>
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(Matrix.PosDef.one (R := ℝ) (n := Fin d)).isHermitian.smul
          (IsSelfAdjoint.all (χ n x * w_X x)), fun v => by
            dsimp only [M_n]
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            exact mul_nonneg (mul_nonneg (hχ_bd n x).1 (hwX_pos x).le)
              ((Matrix.PosDef.one (R := ℝ) (n := Fin d)).posSemidef.dotProduct_mulVec_nonneg v)⟩
    have hstress := convex_stress_ibp_compact_le hψ_univ hMn_c1 hMn_supp hMn_psd
    have hid_ibp := integral_inner_divMat_eq_neg_integral_trace
      contDiff_id hMn_c1 hMn_supp (fun x => (hMn_psd x).isHermitian)
    have hdiv_eq (x : V) (v : V) :
        ⟪v, divMat M_n x⟫ = w_X x * fderiv ℝ (χ n) x v - (χ n x * w_X x) * fderiv ℝ U x v := by
      rw [divMat_scalar_one_inner ((hχ_c1 n).mul hwX_c1) x v]
      have hd1 : HasFDerivAt (χ n) (fderiv ℝ (χ n) x) x := ((hχ_c1 n).differentiable (by simp) x).hasFDerivAt
      have hd2 : HasFDerivAt w_X (fderiv ℝ w_X x) x := (hwX_c1.differentiable (by simp) x).hasFDerivAt
      have hprod := hd1.mul hd2
      have hwX_grad : fderiv ℝ w_X x = (-w_X x) • fderiv ℝ U x := by
        have hu : HasFDerivAt U (fderiv ℝ U x) x := (hU.differentiable (by simp) x).hasFDerivAt
        have he := (hu.neg.exp).const_mul Zx⁻¹
        have he' : HasFDerivAt w_X (Zx⁻¹ • (Real.exp (-U x) • -fderiv ℝ U x)) x :=
          he.congr_of_eventuallyEq (Eventually.of_forall fun y => by
            dsimp only [w_X]; rw [div_eq_mul_inv, mul_comm]; rfl)
        rw [he'.fderiv]
        ext z
        simp [w_X, div_eq_mul_inv]
        ring
      have hpf := hprod.fderiv
      change fderiv ℝ (fun y : V => χ n y * w_X y) x =
        χ n x • fderiv ℝ w_X x + w_X x • fderiv ℝ (χ n) x at hpf
      rw [hpf, add_apply, smul_apply, smul_apply, hwX_grad, smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    have htoMat_id (x : V) : SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (id : V → V) x) = 1 := by
      ext i j
      rw [SpaceTimeHWI.Analysis.toMatrixEuclidean_apply, fderiv_id, ContinuousLinearMap.id_apply,
        Matrix.one_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul, EuclideanSpace.basisFun_apply]
      simp only [EuclideanSpace.single, PiLp.single_apply]
    have htr1 (x : V) : (M_n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace =
        (χ n x * w_X x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace := by
      dsimp only [M_n]
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htr2 (x : V) : (M_n x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (id : V → V) x)).trace =
        (χ n x * w_X x) * (d : ℝ) := by
      rw [htoMat_id x, Matrix.mul_one]
      simp [M_n, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    -- Compactly supported integrability of inner terms under volume:
    have hUχ_supp : HasCompactSupport (fun x : V => χ n x * w_X x) :=
      (hχ_supp n).mul_right
    have hUx_int : Integrable (fun x : V => (χ n x * w_X x) * fderiv ℝ U x x) volume := by
      have hc : Continuous (fun x : V => (χ n x * w_X x) * fderiv ℝ U x x) :=
        ((hχ_c1 n).continuous.mul hwX_c1.continuous).mul
          (((hU.continuous_fderiv (by simp)).clm_apply continuous_id))
      exact hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hUχ_supp.isCompact fun x hx =>
          by rw [Function.mem_support] at hx; by_contra hm
             have h0 : χ n x * w_X x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hm).eq_of_nhds
             exact hx (by simp [h0]))
    have hUT_int : Integrable (fun x : V => (χ n x * w_X x) * fderiv ℝ U x (T x)) volume := by
      obtain ⟨R_s, hR_s⟩ := hUχ_supp.isCompact.isBounded.subset_closedBall 0
      let B_s : Set V := closedBall (0 : V) R_s
      have hU_bdd := (isCompact_closedBall (0 : V) R_s).bddAbove_image
        ((hU.continuous_fderiv (by simp)).norm.continuousOn)
      obtain ⟨M_U, hM_U⟩ := hU_bdd
      have hwX_bdd := (isCompact_closedBall (0 : V) R_s).bddAbove_image hwX_c1.continuous.norm.continuousOn
      obtain ⟨M_w, hM_w⟩ := hwX_bdd
      have hM_tot : 0 ≤ (max M_w 0) * (max M_U 0) * M := by positivity
      have hae : ∀ᵐ x ∂(volume : Measure V),
          ‖(χ n x * w_X x) * fderiv ℝ U x (T x)‖ ≤ (max M_w 0) * (max M_U 0) * M := by
        filter_upwards [hback.ae_le hT_bd_ae] with x hTx
        by_cases hx : x ∈ tsupport (fun y => χ n y * w_X y)
        · have hxB := hR_s hx
          have h1 : ‖w_X x‖ ≤ max M_w 0 := (hM_w ⟨x, hxB, rfl⟩).trans (le_max_left _ _)
          have h2 : ‖fderiv ℝ U x‖ ≤ max M_U 0 := (hM_U ⟨x, hxB, rfl⟩).trans (le_max_left _ _)
          rw [norm_mul, norm_mul]
          calc
            ‖χ n x‖ * ‖w_X x‖ * ‖fderiv ℝ U x (T x)‖
                ≤ 1 * (max M_w 0) * (‖fderiv ℝ U x‖ * ‖T x‖) := by
                  refine mul_le_mul (mul_le_mul ?_ h1 (norm_nonneg _) zero_le_one)
                    ((fderiv ℝ U x).le_opNorm (T x)) (norm_nonneg _) (by positivity)
                  rw [Real.norm_of_nonneg (hχ_bd n x).1]; exact (hχ_bd n x).2
            _ ≤ (max M_w 0) * (max M_U 0) * M := by
                  rw [one_mul, mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul h2 hTx (norm_nonneg _) (le_max_right _ _)) (le_max_right _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]; exact hM_tot
      have hfin_supp : IntegrableOn (fun x : V => (χ n x * w_X x) * fderiv ℝ U x (T x)) B_s volume := by
        have hmeas_UT : Measurable (fun x : V => fderiv ℝ U x (T x)) :=
          (continuous_fst.clm_apply continuous_snd).measurable.comp
            ((hU.continuous_fderiv (by simp)).measurable.prodMk hT_meas)
        refine ((integrableOn_const (C := (max M_w 0) * (max M_U 0) * M)
            (hs := measure_closedBall_lt_top.ne)) :
            IntegrableOn (fun _ : V => (max M_w 0) * (max M_U 0) * M) B_s volume).mono' ?_ ?_
        · exact (((hχ_c1 n).continuous.measurable.mul hwX_meas).mul hmeas_UT).aestronglyMeasurable
        · filter_upwards [ae_restrict_of_ae hae] with x hx; exact hx
      have hsupp : Function.support (fun x : V => (χ n x * w_X x) * fderiv ℝ U x (T x)) ⊆ B_s := by
        intro x hx
        by_contra hnb
        have hnt : x ∉ tsupport (fun y => χ n y * w_X y) := fun h => hnb (hR_s h)
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnt])
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hfin_supp
    have hgrad_x_int : Integrable (fun x : V => w_X x * fderiv ℝ (χ n) x x) volume := by
      have hc : Continuous (fun x : V => w_X x * fderiv ℝ (χ n) x x) :=
        hwX_c1.continuous.mul (((hχ_c1 n).continuous_fderiv (by simp)).clm_apply continuous_id)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hχ_supp n).isCompact fun x hx => ?_)
      rw [Function.mem_support] at hx; by_contra hm
      have hev : χ n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hm
      exact hx (by simp [hev.fderiv_eq])
    have hgrad_T_int : Integrable (fun x : V => w_X x * fderiv ℝ (χ n) x (T x)) volume := by
      have h1 : ∀ᵐ x ∂μ_X, ‖fderiv ℝ (χ n) x (T x)‖ ≤ (C_cut / (n + 1 : ℝ)) * M := by
        filter_upwards [hT_bd_ae] with x hTx
        calc
          ‖fderiv ℝ (χ n) x (T x)‖ ≤ ‖fderiv ℝ (χ n) x‖ * ‖T x‖ := (fderiv ℝ (χ n) x).le_opNorm _
          _ ≤ (C_cut / (n + 1 : ℝ)) * M := by gcongr; exact hχ_grad n x
      have hmeas_χT : Measurable (fun x : V => fderiv ℝ (χ n) x (T x)) :=
        (continuous_fst.clm_apply continuous_snd).measurable.comp
          (((hχ_c1 n).continuous_fderiv (by simp)).measurable.prodMk hT_meas)
      have hμX_int : Integrable (fun x : V => fderiv ℝ (χ n) x (T x)) μ_X :=
        (integrable_const ((C_cut / (n + 1 : ℝ)) * M)).mono' hmeas_χT.aestronglyMeasurable h1
      rw [hμX_def, integrable_withDensity_iff_integrable_smul₀' hwX_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hμX_int
      refine hμX_int.congr (Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hwX_pos x).le, smul_eq_mul]
    have hgrad_diff_int : Integrable (fun x : V => fderiv ℝ (χ n) x (x - T x)) μ_X := by
      have hsub_int : Integrable (fun x : V => w_X x * fderiv ℝ (χ n) x (x - T x)) volume := by
        refine (hgrad_x_int.sub hgrad_T_int).congr (Eventually.of_forall fun x => ?_)
        dsimp only [Pi.sub_apply]
        rw [map_sub]; ring
      rw [hμX_def, integrable_withDensity_iff_integrable_smul₀' hwX_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hsub_int.congr (Eventually.of_forall fun x => by
        simp [ENNReal.toReal_ofReal (hwX_pos x).le, smul_eq_mul])
    have htr1_eq : ∫ x : V, (M_n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace ≤
        (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x)) -
          ∫ x : V, w_X x * fderiv ℝ (χ n) x (T x) := by
      have hae : (fun x : V => ⟪gradient ψ x, divMat M_n x⟫) =ᵐ[volume]
          fun x : V => w_X x * fderiv ℝ (χ n) x (T x) - (χ n x * w_X x) * fderiv ℝ U x (T x) := by
        filter_upwards [hT_ae] with x hTx
        rw [← hTx, hdiv_eq x (T x)]
      calc
        ∫ x : V, (M_n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace
            ≤ - ∫ x : V, ⟪gradient ψ x, divMat M_n x⟫ := hstress.2
        _ = - ∫ x : V, (w_X x * fderiv ℝ (χ n) x (T x) - (χ n x * w_X x) * fderiv ℝ U x (T x)) := by
              rw [integral_congr_ae hae]
        _ = (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x)) -
              ∫ x : V, w_X x * fderiv ℝ (χ n) x (T x) := by
              rw [integral_sub hgrad_T_int hUT_int]; ring
    have htr2_eq : ∫ x : V, (M_n x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (id : V → V) x)).trace =
        (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x x) -
          ∫ x : V, w_X x * fderiv ℝ (χ n) x x := by
      have hdiv_id : (fun x : V => ⟪(id : V → V) x, divMat M_n x⟫) =
          fun x : V => w_X x * fderiv ℝ (χ n) x x - (χ n x * w_X x) * fderiv ℝ U x x :=
        funext fun x => hdiv_eq x x
      rw [hdiv_id, integral_sub hgrad_x_int hUx_int] at hid_ibp
      linarith [hid_ibp]
    have hpt : ∀ᵐ x ∂μ_X,
        χ n x * ((K / 2 : ℝ) * ‖T x - x‖ ^ 2) ≤
          χ n x * Real.log (s (T x)) +
            χ n x * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ) -
              fderiv ℝ U x (T x - x)) := by
      filter_upwards [hjac] with x ⟨hdetp, _hsp, hjac_eq⟩
      simp only [Pi.mul_apply] at hjac_eq
      have hU_quad := quadratic_lower_bound_of_hessian_lower_bound (hU.of_le (by norm_num)) hHessian x (T x)
      have hdet_bnd := trace_sub_trace_mul_add_log_det_le_of_posSemidef_fin
        (d := d) (Matrix.PosDef.one (R := ℝ))
        (SpaceTimeHWI.Analysis.alexandrovMatrix_posSemidef hψ_univ x) hdetp
      simp only [Matrix.trace_one, Fintype.card_fin, Matrix.one_mul, Matrix.det_one, Real.log_one,
        sub_zero] at hdet_bnd
      have hlog_id : Real.log (s (T x)) = U (T x) - U x -
          Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
        have hpos_w : 0 < w_X x := hwX_pos x
        have hpos_wT : 0 < w_X (T x) := hwX_pos (T x)
        have hpos_sT : 0 < s (T x) := pos_of_mul_pos_left _hsp hpos_wT.le
        have hmul_eq : s (T x) * Real.exp (-U (T x)) *
            (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det = Real.exp (-U x) := by
          have h1 : w_X x = s (T x) * w_X (T x) *
              (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := hjac_eq
          dsimp only [w_X] at h1
          have h2 := congrArg (fun r => r * Zx) h1
          field_simp [hZx_pos.ne'] at h2
          exact h2.symm
        have hlog1 := congrArg Real.log hmul_eq
        rw [Real.log_mul (mul_pos hpos_sT (Real.exp_pos _)).ne' hdetp.ne',
          Real.log_mul hpos_sT.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp] at hlog1
        linarith
      have hineq : (K / 2 : ℝ) * ‖T x - x‖ ^ 2 ≤
          Real.log (s (T x)) + ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ) -
            fderiv ℝ U x (T x - x)) := by
        linarith [hU_quad, hdet_bnd, hlog_id]
      have hχnn : 0 ≤ χ n x := (hχ_bd n x).1
      linarith [mul_le_mul_of_nonneg_left hineq hχnn]
    have hdiff_ibp : (∫ x : V, (χ n x * w_X x) * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ))) -
          (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x - x)) ≤
        ∫ x : V, w_X x * fderiv ℝ (χ n) x (x - T x) := by
      have hsub1 : (∫ x : V, (χ n x * w_X x) * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ))) =
          (∫ x : V, (M_n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) -
            ∫ x : V, (M_n x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (id : V → V) x)).trace := by
        have h1 : Integrable (fun x : V => (M_n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) volume :=
          hstress.1
        have h2 : Integrable (fun x : V =>
            (M_n x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (id : V → V) x)).trace) volume := by
          have hc : Continuous (fun x : V => (χ n x * w_X x) * (d : ℝ)) :=
            ((hχ_c1 n).continuous.mul hwX_c1.continuous).mul continuous_const
          refine (hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hUχ_supp.isCompact fun x hx => ?_)).congr
            (Eventually.of_forall fun x => (htr2 x).symm)
          rw [Function.mem_support] at hx; by_contra hm
          have h0 : χ n x * w_X x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hm).eq_of_nhds
          exact hx (by simp [h0])
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [Pi.sub_apply]
        rw [htr1 x, htr2 x]; ring
      have hsub2 : (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x - x)) =
          (∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x)) -
            ∫ x : V, (χ n x * w_X x) * fderiv ℝ U x x := by
        rw [← integral_sub hUT_int hUx_int]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [Pi.sub_apply]
        rw [map_sub]; ring
      have hsub3 : (∫ x : V, w_X x * fderiv ℝ (χ n) x (x - T x)) =
          (∫ x : V, w_X x * fderiv ℝ (χ n) x x) -
            ∫ x : V, w_X x * fderiv ℝ (χ n) x (T x) := by
        rw [← integral_sub hgrad_x_int hgrad_T_int]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [Pi.sub_apply]
        rw [map_sub]; ring
      linarith [htr1_eq, htr2_eq, hsub1, hsub2, hsub3]
    -- Convert `volume` integrals with `w_X` to `μ_X` integrals
    have htr_vol_int : Integrable (fun x : V =>
        χ n x * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ) - fderiv ℝ U x (T x - x))) μ_X := by
      have hA_int : Integrable (fun x : V =>
          (χ n x * w_X x) * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ)) -
            (χ n x * w_X x) * fderiv ℝ U x (T x - x)) volume := by
        have h1 := hstress.1.congr (Eventually.of_forall htr1)
        have h2 : Integrable (fun x : V => (χ n x * w_X x) * (d : ℝ)) volume := by
          have hc : Continuous (fun x : V => (χ n x * w_X x) * (d : ℝ)) :=
            ((hχ_c1 n).continuous.mul hwX_c1.continuous).mul continuous_const
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hUχ_supp.isCompact fun x hx => by
              rw [Function.mem_support] at hx; by_contra hm
              have h0 : χ n x * w_X x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hm).eq_of_nhds
              exact hx (by simp [h0]))
        have h3 : Integrable (fun x : V => (χ n x * w_X x) * fderiv ℝ U x (T x - x)) volume :=
          (hUT_int.sub hUx_int).congr (Eventually.of_forall fun x => by
            dsimp only [Pi.sub_apply]; rw [map_sub]; ring)
        refine ((h1.sub h2).sub h3).congr (Eventually.of_forall fun x => by
          dsimp only [Pi.sub_apply]; ring)
      rw [hμX_def, integrable_withDensity_iff_integrable_smul₀' hwX_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hA_int.congr (Eventually.of_forall fun x => by
        simp [ENNReal.toReal_ofReal (hwX_pos x).le, smul_eq_mul]; ring)
    have hLHS_int : Integrable (fun x : V => χ n x * ((K / 2 : ℝ) * ‖T x - x‖ ^ 2)) μ_X := by
      refine (hcost_sq_int.const_mul (K / 2)).mono' ?_ ?_
      · exact ((hχ_c1 n).continuous.measurable.mul
          (measurable_const.mul ((hT_meas.sub measurable_id).norm.pow_const 2))).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, Real.norm_of_nonneg (hχ_bd n x).1, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) (hχ_bd n x).2
    have hRHS_log_int : Integrable (fun x : V => χ n x * Real.log (s (T x))) μ_X := by
      refine hlog_T_int.norm.mono' ?_ ?_
      · exact ((hχ_c1 n).continuous.measurable.mul (hs_meas.log.comp hT_meas)).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, Real.norm_of_nonneg (hχ_bd n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd n x).2
    have hmono := integral_mono_ae hLHS_int (hRHS_log_int.add htr_vol_int) hpt
    have hadd_rhs : (∫ x : V, ((fun y => χ n y * Real.log (s (T y))) + fun y =>
        χ n y * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ y).trace - (d : ℝ) -
          fderiv ℝ U y (T y - y))) x ∂μ_X) =
        (∫ x : V, χ n x * Real.log (s (T x)) ∂μ_X) +
          ∫ x : V, χ n x * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ) -
            fderiv ℝ U x (T x - x)) ∂μ_X := integral_add hRHS_log_int htr_vol_int
    rw [hadd_rhs] at hmono
    have hconv_tr : (∫ x : V, χ n x *
        ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ) - fderiv ℝ U x (T x - x)) ∂μ_X) =
        (∫ x : V, (χ n x * w_X x) * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ))) -
          ∫ x : V, (χ n x * w_X x) * fderiv ℝ U x (T x - x) := by
      rw [hμX_def, integral_withDensity_eq_integral_toReal_smul hwX_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have h1 : Integrable (fun x : V => (χ n x * w_X x) * ((SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace - (d : ℝ))) volume := by
        have ha := hstress.1.congr (Eventually.of_forall htr1)
        have hb : Integrable (fun x : V => (χ n x * w_X x) * (d : ℝ)) volume := by
          have hc : Continuous (fun x : V => (χ n x * w_X x) * (d : ℝ)) :=
            ((hχ_c1 n).continuous.mul hwX_c1.continuous).mul continuous_const
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hUχ_supp.isCompact fun x hx => by
              rw [Function.mem_support] at hx; by_contra hm
              have h0 : χ n x * w_X x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hm).eq_of_nhds
              exact hx (by simp [h0]))
        exact (ha.sub hb).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
      have h2 : Integrable (fun x : V => (χ n x * w_X x) * fderiv ℝ U x (T x - x)) volume :=
        (hUT_int.sub hUx_int).congr (Eventually.of_forall fun x => by
          dsimp only [Pi.sub_apply]; rw [map_sub]; ring)
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hwX_pos x).le, smul_eq_mul]; ring
    have hconv_grad : (∫ x : V, ⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫ ∂μ_X) =
        ∫ x : V, w_X x * fderiv ℝ (χ n) x (x - T x) := by
      rw [hμX_def, integral_withDensity_eq_integral_toReal_smul hwX_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hwX_pos x).le, smul_eq_mul, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
    linarith [hmono, hconv_tr, hdiff_ibp, hconv_grad]
  -- Dominated convergence as n → ∞
  have hLHS_tend : Tendsto (fun n : ℕ => ∫ x : V, χ n x * ((K / 2 : ℝ) * ‖T x - x‖ ^ 2) ∂μ_X)
      atTop (𝓝 (∫ x : V, (K / 2 : ℝ) * ‖T x - x‖ ^ 2 ∂μ_X)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (K / 2 : ℝ) * ‖T x - x‖ ^ 2)
      (fun n => ((hχ_c1 n).continuous.measurable.mul
        (measurable_const.mul ((hT_meas.sub measurable_id).norm.pow_const 2))).aestronglyMeasurable)
      (hcost_sq_int.const_mul (K / 2)) ?_ ?_
    · intro n; filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hχ_bd n x).1, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (hχ_bd n x).2
    · filter_upwards with x
      have hx1 : Tendsto (fun n : ℕ => χ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [hχ_one x] with n hn; exact hn.symm)
      simpa using hx1.mul_const _
  have hRHS1_tend : Tendsto (fun n : ℕ => ∫ x : V, χ n x * Real.log (s (T x)) ∂μ_X)
      atTop (𝓝 (∫ x : V, Real.log (s (T x)) ∂μ_X)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖Real.log (s (T x))‖)
      (fun n => ((hχ_c1 n).continuous.measurable.mul (hs_meas.log.comp hT_meas)).aestronglyMeasurable)
      hlog_T_int.norm ?_ ?_
    · intro n; filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hχ_bd n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd n x).2
    · filter_upwards with x
      have hx1 : Tendsto (fun n : ℕ => χ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [hχ_one x] with n hn; exact hn.symm)
      simpa using hx1.mul_const _
  have hRHS2_tend : Tendsto
      (fun n : ℕ => ∫ x : V, ⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫ ∂μ_X)
      atTop (𝓝 0) := by
    have hnorm_diff : Integrable (fun x : V => ‖x - T x‖) μ_X :=
      (hx_norm_int.add hT_int.norm).mono' (measurable_id.sub hT_meas).norm.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    have hbd_n (n : ℕ) :
        ‖∫ x : V, ⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫ ∂μ_X‖ ≤
          (C_cut / (n + 1 : ℝ)) * ∫ x : V, ‖x - T x‖ ∂μ_X := by
      calc
        ‖∫ x : V, ⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫ ∂μ_X‖
            ≤ ∫ x : V, ‖⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫‖ ∂μ_X :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x : V, (C_cut / (n + 1 : ℝ)) * ‖x - T x‖ ∂μ_X := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hnorm_diff.const_mul _) (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [Real.norm_eq_abs]
              calc
                |⟪x - T x, (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)⟫|
                    ≤ ‖x - T x‖ * ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (χ n) x)‖ :=
                      abs_real_inner_le_norm _ _
                _ ≤ ‖x - T x‖ * (C_cut / (n + 1 : ℝ)) := by
                      gcongr
                      rw [LinearIsometryEquiv.norm_map]
                      exact hχ_grad n x
                _ = (C_cut / (n + 1 : ℝ)) * ‖x - T x‖ := mul_comm _ _
        _ = (C_cut / (n + 1 : ℝ)) * ∫ x : V, ‖x - T x‖ ∂μ_X := integral_const_mul _ _
    have hup_tend : Tendsto (fun n : ℕ => (C_cut / (n + 1 : ℝ)) * ∫ x : V, ‖x - T x‖ ∂μ_X)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => C_cut / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.mul_const _
    exact squeeze_zero_norm hbd_n hup_tend
  have hlim_le := le_of_tendsto_of_tendsto hLHS_tend (by simpa using hRHS1_tend.add hRHS2_tend)
    (Eventually.of_forall hstep_n)
  rw [hlog_T_eq, integral_const_mul] at hlim_le
  have hcost_eq_real : (transportCost 2 σ μ_X_pm).toReal = ∫ x : V, ‖T x - x‖ ^ 2 ∂μ_X := by
    rw [← hcost_eq]
    have heq : (fun x : V => edist x (T x) ^ (2 : ℝ)) = fun x : V => ENNReal.ofReal (‖T x - x‖ ^ 2) := by
      funext x
      rw [edist_dist, dist_comm, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hcost_sq_int (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hfin_cost : transportCost 2 σ μ_X_pm ≠ ⊤ := by
    rw [← hcost_eq]
    have heq : (fun x : V => edist x (T x) ^ (2 : ℝ)) = fun x : V => ENNReal.ofReal (‖T x - x‖ ^ 2) := by
      funext x
      rw [edist_dist, dist_comm, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hcost_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hreal_bound : (transportCost 2 σ μ_X_pm).toReal ≤ (2 / K) * (klDiv (σ : Measure V) μ_X).toReal := by
    rw [hcost_eq_real]
    have h1 := mul_le_mul_of_nonneg_left hlim_le (by positivity : 0 ≤ 2 / K)
    have h2 : (2 / K) * ((K / 2 : ℝ) * ∫ x : V, ‖T x - x‖ ^ 2 ∂μ_X) = ∫ x : V, ‖T x - x‖ ^ 2 ∂μ_X := by
      field_simp [hK.ne']
    linarith [h1, h2]
  rw [← ENNReal.ofReal_toReal hfin_cost, ← ENNReal.ofReal_toReal hkl_ne_top,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / K)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Talagrand `T_2(K)` inequality** (`eq:spatial-t2`, Otto--Villani / Cordero--Erausquin)
for the Gibbs probability measure `gibbsMeasure volume U hZ` of a smooth `K`-strongly
convex potential (`K > 0`), with no upper bound on `∇²U`. -/
theorem talagrand_of_strong_convex
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 < K)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ μ_X_pm ≤ ENNReal.ofReal (2 / K) * klDiv (σ : Measure V) μ_X := by
  intro μ_X μ_X_pm σ
  by_cases hkl_top : klDiv (σ : Measure V) μ_X = ⊤
  · rw [hkl_top, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  have hσ_ac : (σ : Measure V) ≪ μ_X := (klDiv_ne_top_iff.mp hkl_top).1
  let f : V → ℝ := fun y => ((σ : Measure V).rnDeriv μ_X y).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf_nn : ∀ y : V, 0 ≤ f y := fun y => ENNReal.toReal_nonneg
  have hμX_prob : IsProbabilityMeasure μ_X := isProbabilityMeasure_gibbsMeasure hZ
  have hμX_fin : IsFiniteMeasure μ_X :=
    ⟨by rw [hμX_prob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hμX_sf : SigmaFinite μ_X := @IsFiniteMeasure.toSigmaFinite V _ μ_X hμX_fin
  have h_dec : (σ : Measure V).HaveLebesgueDecomposition μ_X :=
    @Measure.haveLebesgueDecomposition_of_sigmaFinite V _ (σ : Measure V) μ_X inferInstance hμX_sf
  have hσ_wd : (σ : Measure V) = μ_X.withDensity (fun y => ENNReal.ofReal (f y)) := by
    have hrn := @Measure.withDensity_rnDeriv_eq V _ (σ : Measure V) μ_X h_dec hσ_ac
    refine hrn.symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top (σ : Measure V) μ_X] with y hy
    exact (ENNReal.ofReal_toReal hy).symm
  have hf_int : Integrable f μ_X :=
    Measure.integrable_toReal_rnDeriv
  have hf_mass : (∫ y : V, f y ∂μ_X) = 1 := by
    have hm := congrArg (fun m : Measure V => (m univ).toReal) hσ_wd
    rw [measure_univ, ENNReal.toReal_one,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
    have heq : (∫⁻ y : V, ENNReal.ofReal (f y) ∂μ_X).toReal = ∫ y : V, f y ∂μ_X := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
        ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
    exact heq ▸ hm.symm
  have hkl_wd : klDiv (μ_X.withDensity (fun y => ENNReal.ofReal (f y))) μ_X ≠ ⊤ := hσ_wd ▸ hkl_top
  let u : ℕ → V → ℝ := fun n y => if ‖y‖ ≤ (n : ℝ) then min (f y) (n : ℝ) else 0
  have hu_meas : ∀ n, Measurable (u n) := fun n =>
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (hf_meas.min measurable_const) measurable_const
  have hu_nn : ∀ n y, 0 ≤ u n y := fun n y => by
    dsimp only [u]; split_ifs
    · exact le_min (hf_nn y) (Nat.cast_nonneg n)
    · exact le_rfl
  have hu_le_f : ∀ n y, u n y ≤ f y := fun n y => by
    dsimp only [u]; split_ifs
    · exact min_le_left _ _
    · exact hf_nn y
  have hu_int (n : ℕ) : Integrable (u n) μ_X :=
    hf_int.mono' (hu_meas n).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hu_nn n y)]
        exact hu_le_f n y)
  have hu_pw : ∀ y : V, Tendsto (fun n : ℕ => u n y) atTop (𝓝 (f y)) := fun y => by
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖y‖
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (f y)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩)
    have h1 : ‖y‖ ≤ (n : ℝ) := hN₁.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn))
    have h2 : f y ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn))
    simp [u, h1, min_eq_left h2]
  let Z : ℕ → ℝ := fun n => ∫ y : V, u n y ∂μ_X
  have hZ_tend : Tendsto Z atTop (𝓝 1) := by
    rw [← hf_mass]
    refine tendsto_integral_of_dominated_convergence f (fun n => (hu_meas n).aestronglyMeasurable)
      hf_int (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hu_nn n y)]; exact hu_le_f n y)
      (Eventually.of_forall hu_pw)
  have hZ_ev : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ Z n ∧ Z n ≤ 1 := by
    filter_upwards [hZ_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    refine ⟨hn, ?_⟩
    calc
      Z n ≤ ∫ y : V, f y ∂μ_X := integral_mono (hu_int n) hf_int (hu_le_f n)
      _ = 1 := hf_mass
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hZ_ev
  let g_seq : ℕ → V → ℝ := fun n y => u (n + N₀) y / Z (n + N₀)
  have hg_posZ (n : ℕ) : (1 / 2 : ℝ) ≤ Z (n + N₀) ∧ Z (n + N₀) ≤ 1 := hN₀ _ (Nat.le_add_left _ _)
  have hg_meas (n : ℕ) : Measurable (g_seq n) := (hu_meas (n + N₀)).div_const _
  have hg_nn (n : ℕ) (y : V) : 0 ≤ g_seq n y :=
    div_nonneg (hu_nn (n + N₀) y) (by linarith [(hg_posZ n).1])
  have hg_mass (n : ℕ) : (∫ y : V, g_seq n y ∂μ_X) = 1 := by
    change (∫ y : V, u (n + N₀) y / Z (n + N₀) ∂μ_X) = 1
    rw [integral_div]
    exact div_self (by linarith [(hg_posZ n).1])
  have hg_dom (n : ℕ) : ∀ᵐ y ∂μ_X, g_seq n y ≤ 2 * f y := Eventually.of_forall fun y => by
    have hZ_ge : (1 / 2 : ℝ) ≤ Z (n + N₀) := (hg_posZ n).1
    have hinv : (Z (n + N₀))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc
      u (n + N₀) y / Z (n + N₀) = u (n + N₀) y * (Z (n + N₀))⁻¹ := div_eq_mul_inv _ _
      _ ≤ f y * 2 := mul_le_mul (hu_le_f (n + N₀) y) hinv (by positivity) (hf_nn y)
      _ = 2 * f y := mul_comm _ _
  have hg_pw (y : V) : Tendsto (fun n : ℕ => g_seq n y) atTop (𝓝 (f y)) := by
    have h1 := (hu_pw y).comp (tendsto_add_atTop_nat N₀)
    have h2 := hZ_tend.comp (tendsto_add_atTop_nat N₀)
    have hdiv : Tendsto (fun n : ℕ => u (n + N₀) y / Z (n + N₀)) atTop (𝓝 (f y / 1)) := h1.div h2 one_ne_zero
    simpa only [div_one] using hdiv
  have hg_L1 : Tendsto (fun n : ℕ => ∫ y : V, ‖g_seq n y - f y‖ ∂μ_X) atTop (𝓝 0) := by
    have hdom_norm (n : ℕ) : ∀ᵐ y ∂μ_X, ‖g_seq n y - f y‖ ≤ 3 * f y :=
      (hg_dom n).mono fun y hy => by
        have h1 : |g_seq n y - f y| ≤ g_seq n y + f y :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hg_nn n y), abs_of_nonneg (hf_nn y)])
        rw [Real.norm_eq_abs]; linarith
    have h0 : Tendsto (fun n : ℕ => ∫ y : V, ‖g_seq n y - f y‖ ∂μ_X) atTop (𝓝 (∫ y : V, (0 : ℝ) ∂μ_X)) :=
      tendsto_integral_of_dominated_convergence (fun y => 3 * f y)
        (fun n => ((hg_meas n).sub hf_meas).norm.aestronglyMeasurable) (hf_int.const_mul 3)
        (fun n => (hdom_norm n).mono fun y hy => by
          rwa [Real.norm_of_nonneg (norm_nonneg _)])
        (Eventually.of_forall fun y => by
          simpa only [sub_self, norm_zero] using ((hg_pw y).sub_const (f y)).norm)
    simpa only [integral_zero] using h0
  obtain ⟨_hkl_n_fin, hkl_n_tend⟩ := tendsto_klDiv_of_toL1_of_dominated (C := 2) (by norm_num)
    hf_meas.aemeasurable (Eventually.of_forall hf_nn) hf_mass hkl_wd
    (fun n => (hg_meas n).aemeasurable) (fun n => Eventually.of_forall (hg_nn n))
    hg_mass hg_dom hg_L1
  let σ_n : ℕ → ProbabilityMeasure V := fun n =>
    ⟨μ_X.withDensity (fun y => ENNReal.ofReal (g_seq n y)),
      isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall (hg_nn n)) (hg_mass n)⟩
  have hσ_n_tend : Tendsto σ_n atTop (𝓝 σ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hL1_bd (n : ℕ) :
        |∫ y : V, φ y ∂(σ_n n : Measure V) - ∫ y : V, φ y ∂(σ : Measure V)| ≤
          ‖φ‖ * ∫ y : V, ‖g_seq n y - f y‖ ∂μ_X := by
      have h1 : (∫ y : V, φ y ∂(σ_n n : Measure V)) = ∫ y : V, g_seq n y * φ y ∂μ_X := by
        change (∫ y : V, φ y ∂(μ_X.withDensity (fun y => ENNReal.ofReal (g_seq n y)))) = _
        rw [integral_withDensity_eq_integral_toReal_smul (hg_meas n).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          simp [ENNReal.toReal_ofReal (hg_nn n y), smul_eq_mul])
      have h2 : (∫ y : V, φ y ∂(σ : Measure V)) = ∫ y : V, f y * φ y ∂μ_X := by
        rw [hσ_wd, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          simp [ENNReal.toReal_ofReal (hf_nn y), smul_eq_mul])
      have hi1 : Integrable (fun y : V => g_seq n y * φ y) μ_X := by
        refine (hf_int.const_mul (2 * ‖φ‖)).mono' ((hg_meas n).mul φ.continuous.measurable).aestronglyMeasurable ?_
        filter_upwards [hg_dom n] with y hy
        rw [norm_mul, Real.norm_of_nonneg (hg_nn n y)]
        calc
          g_seq n y * ‖φ y‖ ≤ (2 * f y) * ‖φ‖ := mul_le_mul hy (φ.norm_coe_le_norm y) (norm_nonneg _) (by positivity)
          _ = (2 * ‖φ‖) * f y := by ring
      have hi2 : Integrable (fun y : V => f y * φ y) μ_X := by
        refine (hf_int.const_mul ‖φ‖).mono' (hf_meas.mul φ.continuous.measurable).aestronglyMeasurable ?_
        filter_upwards with y
        rw [norm_mul, Real.norm_of_nonneg (hf_nn y)]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm y) (hf_nn y) |>.trans_eq (mul_comm _ _)
      have hint_diff : Integrable (fun y : V => ‖g_seq n y - f y‖) μ_X :=
        (hf_int.const_mul 3).mono' ((hg_meas n).sub hf_meas).norm.aestronglyMeasurable
          (by filter_upwards [hg_dom n] with y hy
              rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
              exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hg_nn n y), abs_of_nonneg (hf_nn y)]) |>.trans (by linarith))
      rw [h1, h2, ← integral_sub hi1 hi2]
      calc
        |∫ y : V, g_seq n y * φ y - f y * φ y ∂μ_X|
            ≤ ∫ y : V, ‖g_seq n y * φ y - f y * φ y‖ ∂μ_X := by
              rw [← Real.norm_eq_abs]
              exact norm_integral_le_integral_norm _
        _ ≤ ∫ y : V, ‖φ‖ * ‖g_seq n y - f y‖ ∂μ_X := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hint_diff.const_mul _) (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [← sub_mul, norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (norm_nonneg _)
        _ = ‖φ‖ * ∫ y : V, ‖g_seq n y - f y‖ ∂μ_X := integral_const_mul _ _
    have h0 : Tendsto (fun n : ℕ => ‖φ‖ * ∫ y : V, ‖g_seq n y - f y‖ ∂μ_X) atTop (𝓝 0) := by
      simpa using hg_L1.const_mul ‖φ‖
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => abs_nonneg _) hL1_bd h0)
  have hT2_n (n : ℕ) : transportCost 2 (σ_n n) μ_X_pm ≤
      ENNReal.ofReal (2 / K) * klDiv (σ_n n : Measure V) μ_X := by
    refine talagrand_compact_bounded_of_strong_convex hU hK hHessian hZ (hg_meas n) (hg_nn n)
      (L := 2 * ((n + N₀ : ℕ) : ℝ)) (M := ((n + N₀ : ℕ) : ℝ)) ?_ ?_ (hg_mass n)
    · intro y
      have hZ_ge : (1 / 2 : ℝ) ≤ Z (n + N₀) := (hg_posZ n).1
      have hinv : (Z (n + N₀))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hu_le : u (n + N₀) y ≤ ((n + N₀ : ℕ) : ℝ) := by
        dsimp only [u]; split_ifs
        · exact min_le_right _ _
        · exact Nat.cast_nonneg _
      calc
        g_seq n y = u (n + N₀) y * (Z (n + N₀))⁻¹ := div_eq_mul_inv _ _
        _ ≤ ((n + N₀ : ℕ) : ℝ) * 2 := mul_le_mul hu_le hinv (by positivity) (Nat.cast_nonneg _)
        _ = 2 * ((n + N₀ : ℕ) : ℝ) := mul_comm _ _
    · intro y hy
      dsimp only [g_seq, u]
      rw [ite_eq_right_iff.mpr (fun hle => absurd hy (not_lt.mpr hle)), zero_div]
  have hopt_n (n : ℕ) : ∃ π : ProbabilityMeasure (V × V),
      IsCoupling (σ_n n) μ_X_pm π ∧
        (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) = transportCost 2 (σ_n n) μ_X_pm :=
    exists_isCoupling_lintegral_eq_transportCost 2 (σ_n n) μ_X_pm
  choose π_n hπ_coup hπ_opt using hopt_n
  obtain ⟨π, v, hv, hπ_lim_coup, hπ_tend⟩ := exists_subsequence_tendsto_coupling hσ_n_tend
    (tendsto_const_nhds (x := μ_X_pm)) hπ_coup strictMono_id
  have htrunc_le (M_cut : ℕ) :
      (∫⁻ p : V × V, ENNReal.ofReal (min (M_cut : ℝ) (dist p.1 p.2 ^ 2)) ∂(π : Measure (V × V))) ≤
        ENNReal.ofReal (2 / K) * klDiv (σ : Measure V) μ_X := by
    let ψ_M : BoundedContinuousFunction (V × V) ℝ :=
      { toFun := fun p => min (M_cut : ℝ) (dist p.1 p.2 ^ 2)
        continuous_toFun := continuous_const.min (continuous_fst.dist continuous_snd |>.pow 2)
        map_bounded' := ⟨M_cut, fun p q => by
          have hp0 : 0 ≤ min (M_cut : ℝ) (dist p.1 p.2 ^ 2) := le_min (Nat.cast_nonneg _) (sq_nonneg _)
          have hq0 : 0 ≤ min (M_cut : ℝ) (dist q.1 q.2 ^ 2) := le_min (Nat.cast_nonneg _) (sq_nonneg _)
          have hpM : min (M_cut : ℝ) (dist p.1 p.2 ^ 2) ≤ (M_cut : ℝ) := min_le_left _ _
          have hqM : min (M_cut : ℝ) (dist q.1 q.2 ^ 2) ≤ (M_cut : ℝ) := min_le_left _ _
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith⟩ }
    have htend_int : Tendsto (fun k : ℕ => ∫ p : V × V, ψ_M p ∂(π_n (v k) : Measure (V × V)))
        atTop (𝓝 (∫ p : V × V, ψ_M p ∂(π : Measure (V × V)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ_tend) ψ_M
    have hupper_k (k : ℕ) :
        ∫ p : V × V, ψ_M p ∂(π_n (v k) : Measure (V × V)) ≤
          (2 / K) * (klDiv (σ_n (v k) : Measure V) μ_X).toReal := by
      have hfin_k : transportCost 2 (σ_n (v k)) μ_X_pm < ⊤ :=
        (hT2_n (v k)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (_hkl_n_fin (v k)).lt_top)
      have hlint_le : (∫⁻ p : V × V, ENNReal.ofReal (ψ_M p) ∂(π_n (v k) : Measure (V × V))) ≤
          transportCost 2 (σ_n (v k)) μ_X_pm := by
        rw [← hπ_opt (v k)]
        refine lintegral_mono fun p => ?_
        rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (_hkl_n_fin (v k)))
        (hlint_le.trans (hT2_n (v k)))
      have hψ_nn : ∀ p, 0 ≤ ψ_M p := fun p => le_min (Nat.cast_nonneg _) (sq_nonneg _)
      have hψ_eq : (∫⁻ p : V × V, ENNReal.ofReal (ψ_M p) ∂(π_n (v k) : Measure (V × V))).toReal =
          ∫ p : V × V, ψ_M p ∂(π_n (v k) : Measure (V × V)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (ψ_M.integrable _) (Eventually.of_forall hψ_nn),
          ENNReal.toReal_ofReal (integral_nonneg hψ_nn)]
      rw [hψ_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    have hrhs_tend : Tendsto (fun k : ℕ => (2 / K) * (klDiv (σ_n (v k) : Measure V) μ_X).toReal)
        atTop (𝓝 ((2 / K) * (klDiv (σ : Measure V) μ_X).toReal)) := by
      have := (hkl_n_tend.comp hv.tendsto_atTop).const_mul (2 / K)
      rwa [← hσ_wd] at this
    have hreal_le := le_of_tendsto_of_tendsto htend_int hrhs_tend (Eventually.of_forall hupper_k)
    have hψ_nn : ∀ p, 0 ≤ ψ_M p := fun p => le_min (Nat.cast_nonneg _) (sq_nonneg _)
    have hlint_eq : (∫⁻ p : V × V, ENNReal.ofReal (ψ_M p) ∂(π : Measure (V × V))) =
        ENNReal.ofReal (∫ p : V × V, ψ_M p ∂(π : Measure (V × V))) :=
      (ofReal_integral_eq_lintegral_ofReal (ψ_M.integrable _) (Eventually.of_forall hψ_nn)).symm
    change (∫⁻ p : V × V, ENNReal.ofReal (ψ_M p) ∂(π : Measure (V × V))) ≤ _
    rw [hlint_eq, ← ENNReal.ofReal_toReal hkl_top, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsup_eq : (fun p : V × V => edist p.1 p.2 ^ (2 : ℝ)) =
      fun p : V × V => ⨆ M_cut : ℕ, ENNReal.ofReal (min (M_cut : ℝ) (dist p.1 p.2 ^ 2)) := by
    funext p
    rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (dist p.1 p.2 ^ 2)
    refine le_antisymm ?_ (iSup_le fun M_cut => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    exact le_iSup_of_le M₀ (ENNReal.ofReal_le_ofReal (by rw [min_eq_right hM₀]))
  have hcost_π : (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) ≤
      ENNReal.ofReal (2 / K) * klDiv (σ : Measure V) μ_X := by
    rw [hsup_eq, lintegral_iSup]
    · exact iSup_le htrunc_le
    · intro M_cut
      exact (continuous_const.min ((continuous_fst.dist continuous_snd).pow 2)).measurable.ennreal_ofReal
    · intro n m hnm p
      exact ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr hnm) le_rfl)
  exact (transportCost_le_of_isCoupling hπ_lim_coup).trans hcost_π

/-- **Talagrand `T_2(1)` for `stdGaussian V`**: `W₂(η, κ_v)² ≤ 2 Ent(η | κ_v)`. -/
theorem talagrand_stdGaussian :
    let κ : Measure V := stdGaussian V
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    ∀ η : ProbabilityMeasure V,
      transportCost 2 η κ_pm ≤ 2 * klDiv (η : Measure V) κ := by
  intro κ κ_pm η
  let U : V → ℝ := fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2
  have hU : ContDiff ℝ ∞ U := (contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)
  let L_dual : V →L[ℝ] StrongDual ℝ V :=
    { toLinearMap := (InnerProductSpace.toDual ℝ V).toLinearEquiv.toLinearMap
      cont := (InnerProductSpace.toDual ℝ V).continuous }
  have hgrad_eq : fderiv ℝ U = fun y : V => L_dual y := by
    funext y
    have h1 := HasFDerivAt.inner ℝ (hasFDerivAt_id y) (hasFDerivAt_id y)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    have h3 : HasFDerivAt U (L_dual y) y := by
      convert h2 using 1
      · funext z; simp [U]
      · ext w; simp [L_dual, real_inner_comm]; ring
    exact h3.fderiv
  have hHess : ∀ x v : V, 1 * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v := fun x v => by
    rw [hgrad_eq]
    rw [L_dual.hasFDerivAt.fderiv]
    simp [L_dual]
  have hZ : Integrable (fun x : V => Real.exp (-U x)) volume :=
    integrable_exp_neg_of_strong_convex hU one_pos hHess
  have hκ_eq : κ = gibbsMeasure volume U hZ := by
    have hstd : κ = volume.withDensity (fun v => ENNReal.ofReal (stdGaussianPDFReal v)) :=
      stdGaussian_eq_withDensity
    have hpdf : ∀ v : V, stdGaussianPDFReal v =
        ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-U v) := fun v => by
      simp [stdGaussianPDFReal, U, div_eq_mul_inv, mul_comm]
    have hint1 : (∫ v : V, stdGaussianPDFReal v) = 1 := by
      have hm : (κ univ).toReal = 1 := by simp [measure_univ]
      rw [hstd, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
      have hint_pdf : Integrable (fun v : V => stdGaussianPDFReal v) volume := by
        simpa using (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 0)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf (Eventually.of_forall stdGaussianPDFReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg stdGaussianPDFReal_nonneg)] at hm
      exact hm
    have hZx : (∫ v : V, Real.exp (-U v)) = (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d) := by
      have h1 := hint1
      simp_rw [hpdf] at h1
      rw [integral_const_mul] at h1
      have hc_pos : 0 < ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ := by positivity
      have h2 := mul_left_cancel₀ hc_pos.ne' (h1.trans (inv_mul_cancel₀ (by positivity : (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d) ≠ 0)).symm)
      exact h2
    rw [hstd, gibbsMeasure]
    refine withDensity_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hpdf v, hZx, inv_mul_eq_div]
  have htal := talagrand_of_strong_convex hU one_pos hHess hZ
  dsimp only at htal
  have hκ_pm : κ_pm = ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ :=
    Subtype.ext hκ_eq
  rw [hκ_pm]
  simpa [hκ_eq, div_one, show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by simp] using htal η

end TalagrandStrongConvex

section EntropyMomentAndCurrent

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **TeX `(2.12)` (`eq:entropy-second-moment`, spatial part)**: under `T₂(ρ)` (`ρ > 0`),
finite entropy `klDiv σ μ_X < ⊤` implies finite second moment `∫ ‖x‖² dσ ≤ (4 / ρ) Ent(σ | μ_X) + 2 ∫ ‖x‖² dμ_X`. -/
theorem lintegral_norm_sq_le_of_talagrand
    {μ_X : ProbabilityMeasure V}
    (hμ2 : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) < ⊤)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ μ_X ≤ ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (μ_X : Measure V))
    {σ : ProbabilityMeasure V} (hkl : klDiv (σ : Measure V) (μ_X : Measure V) < ⊤) :
    (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)) < ⊤ ∧
      ∫ x : V, ‖x‖ ^ 2 ∂(σ : Measure V) ≤
        (4 / ρ) * (klDiv (σ : Measure V) (μ_X : Measure V)).toReal +
          2 * ∫ x : V, ‖x‖ ^ 2 ∂(μ_X : Measure V) := by
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_lintegral_eq_transportCost 2 σ μ_X
  have h1 : (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) ≤
      ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (μ_X : Measure V) := by
    rw [hopt]; exact hT2 σ
  have hlt1 : (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) < ⊤ :=
    h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkl)
  have hlt2 : (∫⁻ p : V × V, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(π : Measure (V × V))) < ⊤ := by
    rw [← lintegral_map (f := fun y : V => ENNReal.ofReal (‖y‖ ^ 2)) (by fun_prop) measurable_snd, ← hπ.2]
    exact hμ2
  have hpw (p : V × V) : ENNReal.ofReal (‖p.1‖ ^ 2) ≤
      2 * edist p.1 p.2 ^ (2 : ℝ) + 2 * ENNReal.ofReal (‖p.2‖ ^ 2) := by
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have h2_mul1 : (2 : ℝ≥0∞) * ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) = ENNReal.ofReal (2 * ‖p.1 - p.2‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have h2_mul2 : (2 : ℝ≥0∞) * ENNReal.ofReal (‖p.2‖ ^ 2) = ENNReal.ofReal (2 * ‖p.2‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2_mul1, h2_mul2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖p.1‖ ≤ ‖p.1 - p.2‖ + ‖p.2‖ := by
      simpa using norm_add_le (p.1 - p.2) p.2
    nlinarith [sq_nonneg (‖p.1 - p.2‖ - ‖p.2‖), norm_nonneg p.1]
  have hleft_lt : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)) < ⊤ := by
    have hfst : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)) =
        ∫⁻ p : V × V, ENNReal.ofReal (‖p.1‖ ^ 2) ∂(π : Measure (V × V)) := by
      rw [hπ.1, lintegral_map (by fun_prop) measurable_fst]
    rw [hfst]
    have hmono := lintegral_mono (μ := (π : Measure (V × V))) hpw
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)] at hmono
    exact hmono.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hlt1,
       ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hlt2⟩)
  refine ⟨hleft_lt, ?_⟩
  have hm1 : Integrable (fun x : V => ‖x‖ ^ 2) (σ : Measure V) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun _ => sq_nonneg _)).mp hleft_lt.ne
  have hm2 : Integrable (fun x : V => ‖x‖ ^ 2) (μ_X : Measure V) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun _ => sq_nonneg _)).mp hμ2.ne
  have h1_real : (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))).toReal ≤
      (2 / ρ) * (klDiv (σ : Measure V) (μ_X : Measure V)).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl.ne) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  have hσ_eq : ∫ x : V, ‖x‖ ^ 2 ∂(σ : Measure V) =
      (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm1 (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hμ_eq : ∫ x : V, ‖x‖ ^ 2 ∂(μ_X : Measure V) =
      (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm2 (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hmono : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)) ≤
      2 * (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) +
        2 * (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) := by
    have hfst : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ : Measure V)) =
        ∫⁻ p : V × V, ENNReal.ofReal (‖p.1‖ ^ 2) ∂(π : Measure (V × V)) := by
      rw [hπ.1, lintegral_map (by fun_prop) measurable_fst]
    have hsnd : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) =
        ∫⁻ p : V × V, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(π : Measure (V × V)) := by
      rw [hπ.2, lintegral_map (by fun_prop) measurable_snd]
    rw [hfst, hsnd, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    exact lintegral_mono hpw
  have hfin_rhs : 2 * (∫⁻ p : V × V, edist p.1 p.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) +
      2 * (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlt1.ne,
       ENNReal.mul_ne_top ENNReal.ofNat_ne_top hμ2.ne⟩
  have htr := ENNReal.toReal_mono hfin_rhs hmono
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlt1.ne)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hμ2.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← hσ_eq, ← hμ_eq] at htr
  have halg : 2 * ((2 / ρ) * (klDiv (σ : Measure V) (μ_X : Measure V)).toReal) =
      (4 / ρ) * (klDiv (σ : Measure V) (μ_X : Measure V)).toReal := by ring
  linarith [htr, h1_real, halg]

/-- The second moment of the standard Gaussian on `EuclideanSpace ℝ (Fin d)` equals `d`
(including `d = 0`). -/
theorem integral_norm_sq_stdGaussian :
    (∫ v : V, ‖v‖ ^ 2 ∂(stdGaussian V)) = (d : ℝ) := by
  let κ : Measure V := stdGaussian V
  have hκ2 : Integrable (fun v : V => ‖v‖ ^ 2) κ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => sq_nonneg _)).mp ?_
    have h0 := lintegral_eNorm_sq_stdGaussian_lt_top (d := d)
    have heq : (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) = fun v : V => ‖v‖ₑ ^ (2 : ℝ) := by
      funext v; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq, ← lt_top_iff_ne_top]
  have hcoord_int (i : Fin d) : Integrable (fun v : V => (v i) ^ 2) κ := by
    refine hκ2.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    have hle : (v i) ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    exact hle
  have hnorm_sum : (fun v : V => ‖v‖ ^ 2) = fun v : V => ∑ i : Fin d, (v i) ^ 2 := by
    funext v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord_eval (i : Fin d) : (∫ v : V, (v i) ^ 2 ∂κ) = 1 := by
    let u : V := EuclideanSpace.single i (1 : ℝ)
    let L : V →L[ℝ] ℝ := innerSL ℝ u
    have hLu (v : V) : L v = v i := by
      dsimp only [L, innerSL_apply_apply, u]
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have hu_norm : (‖u‖ ^ 2).toNNReal = 1 := by
      have hn : ‖u‖ = 1 := by
        dsimp only [u]
        rw [PiLp.norm_single]
        simp
      rw [hn, one_pow, Real.toNNReal_one]
    have h_map : κ.map L = gaussianReal 0 1 := by
      rw [← hu_norm]
      change (stdGaussian V).map L = gaussianReal 0 (‖u‖ ^ 2).toNNReal
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian]
      simp only [L, innerSL_apply_norm]
    have h_int_eq : (∫ v : V, (v i) ^ 2 ∂κ) = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← h_map, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [hLu v]
    have h_gauss : (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) = 1 := by
      have hv := variance_eq_integral (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      simpa only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal,
        sub_zero, NNReal.coe_one] using hv.symm
    exact h_int_eq.trans h_gauss
  rw [hnorm_sum, integral_finsetSum _ (fun i _ => hcoord_int i)]
  simp [hcoord_eval]

/-- **Velocity part of TeX `(2.12)` (`eq:entropy-second-moment`)**:
finite conditional velocity entropy `klDiv ν (ν_x ⊗ κ_v) < ⊤` implies `‖v‖² ∈ L¹(ν)`
and the quantitative bound `∫ ‖v‖² dν ≤ 4 Ent_v(ν) + 2 d`. -/
theorem lintegral_vel_norm_sq_le_of_klDiv
    {ν : ProbabilityMeasure P}
    (hkl_v : klDiv (ν : Measure P) (((ν : Measure P).fst).prod (stdGaussian V)) < ⊤) :
    Integrable (fun z : P => ‖z.2‖ ^ 2) (ν : Measure P) ∧
      (∫ z : P, ‖z.2‖ ^ 2 ∂(ν : Measure P)) ≤
        4 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod (stdGaussian V))).toReal + 2 * (d : ℝ) := by
  let κ : Measure V := stdGaussian V
  let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
  have hkl_snd_le : klDiv ((ν.map Prod.snd : ProbabilityMeasure V) : Measure V) κ ≤
      klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ) := by
    have hmap := klDiv_map_le (μ := (ν : Measure P)) (ν := ((ν : Measure P).fst).prod κ) measurable_snd
    change klDiv ((ν.map Prod.snd : ProbabilityMeasure V) : Measure V)
      (((ν : Measure P).fst).prod κ).snd ≤ _ at hmap
    rwa [Measure.snd_prod] at hmap
  have hkl_snd_lt : klDiv ((ν.map Prod.snd : ProbabilityMeasure V) : Measure V) κ < ⊤ :=
    hkl_snd_le.trans_lt hkl_v
  have hκ2 : (∫⁻ v : V, ENNReal.ofReal (‖v‖ ^ 2) ∂κ) < ⊤ := by
    have h0 := lintegral_eNorm_sq_stdGaussian_lt_top (d := d)
    have heq : (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) = fun v : V => ‖v‖ₑ ^ (2 : ℝ) := by
      funext v; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq]
  have hT2_κ : ∀ η : ProbabilityMeasure V,
      transportCost 2 η κ_pm ≤ ENNReal.ofReal (2 / 1) * klDiv (η : Measure V) (κ_pm : Measure V) := by
    intro η
    simpa [κ_pm, κ, div_one, show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by simp] using talagrand_stdGaussian η
  obtain ⟨hv_lt, hv_le⟩ := lintegral_norm_sq_le_of_talagrand (μ_X := κ_pm) hκ2 one_pos hT2_κ hkl_snd_lt
  have hv_snd_int : Integrable (fun v : V => ‖v‖ ^ 2) ((ν : Measure P).map Prod.snd) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hv_lt.ne
  have hv_int : Integrable (fun z : P => ‖z.2‖ ^ 2) (ν : Measure P) :=
    hv_snd_int.comp_measurable measurable_snd
  have hkl_real_le : (klDiv ((ν.map Prod.snd : ProbabilityMeasure V) : Measure V) κ).toReal ≤
      (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal :=
    ENNReal.toReal_mono hkl_v.ne hkl_snd_le
  refine ⟨hv_int, ?_⟩
  have hmap_eq : (∫ z : P, ‖z.2‖ ^ 2 ∂(ν : Measure P)) =
      ∫ x : V, ‖x‖ ^ 2 ∂(Measure.map Prod.snd (ν : Measure P)) :=
    (integral_map measurable_snd.aemeasurable
      ((continuous_norm.pow 2).aestronglyMeasurable)).symm
  have hκ_int : (∫ x : V, ‖x‖ ^ 2 ∂(κ_pm : Measure V)) = (d : ℝ) :=
    integral_norm_sq_stdGaussian
  rw [hκ_int, ProbabilityMeasure.toMeasure_map] at hv_le
  have hκ_pm_eq : (κ_pm : Measure V) = κ := rfl
  have hv_le' : (∫ x : V, ‖x‖ ^ 2 ∂(Measure.map Prod.snd (ν : Measure P))) ≤
      4 * (klDiv (Measure.map Prod.snd (ν : Measure P)) κ).toReal + 2 * (d : ℝ) := by
    simpa only [div_one, hκ_pm_eq] using hv_le
  rw [ProbabilityMeasure.toMeasure_map] at hkl_real_le
  rw [hmap_eq]
  linarith [hv_le', hkl_real_le]

/-- **Quantitative TeX `(2.12)` (`eq:entropy-second-moment`)**:
under spatial `T₂(ρ)` and finite `Ent_μ(ν)`, both spatial and velocity second moments are
bounded quantitatively by the spatial and conditional velocity entropies, and `ν ∈ P₂(ℝ^{2d})`. -/
theorem phase_second_moments_le_of_talagrand_klDiv
    {μ_X : ProbabilityMeasure V}
    (hμ_X2 : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) < ⊤)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ μ_X ≤ ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (μ_X : Measure V))
    {ν : ProbabilityMeasure P}
    (hkl : klDiv (ν : Measure P) ((μ_X : Measure V).prod (stdGaussian V)) < ⊤) :
    (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν : Measure P)) < ⊤ ∧
      Integrable (fun z : P => ‖z.1‖ ^ 2) (ν : Measure P) ∧
      Integrable (fun z : P => ‖z.2‖ ^ 2) (ν : Measure P) ∧
      (∫ z : P, ‖z.1‖ ^ 2 ∂(ν : Measure P)) ≤
        (4 / ρ) * (klDiv ((ν : Measure P).fst) (μ_X : Measure V)).toReal +
          2 * ∫ x : V, ‖x‖ ^ 2 ∂(μ_X : Measure V) ∧
      (∫ z : P, ‖z.2‖ ^ 2 ∂(ν : Measure P)) ≤
        4 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod (stdGaussian V))).toReal + 2 * (d : ℝ) := by
  have hsplit := klDiv_prod_ne_top_iff.mp hkl.ne
  have hkl_x : klDiv ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V) (μ_X : Measure V) < ⊤ :=
    hsplit.1.lt_top
  obtain ⟨hx_lt, hx_le⟩ := lintegral_norm_sq_le_of_talagrand hμ_X2 hρ hT2 hkl_x
  obtain ⟨hv_int, hv_le⟩ := lintegral_vel_norm_sq_le_of_klDiv hsplit.2.lt_top
  have hx_fst_lt : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂((ν : Measure P).fst)) < ⊤ := hx_lt
  have hx_fst_int : Integrable (fun x : V => ‖x‖ ^ 2) ((ν : Measure P).fst) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hx_fst_lt.ne
  have hx_int : Integrable (fun z : P => ‖z.1‖ ^ 2) (ν : Measure P) :=
    hx_fst_int.comp_measurable measurable_fst
  have hx_eq : (∫ z : P, ‖z.1‖ ^ 2 ∂(ν : Measure P)) =
      ∫ x : V, ‖x‖ ^ 2 ∂((ν : Measure P).fst) := by
    have hm : AEStronglyMeasurable (fun x : V => ‖x‖ ^ 2) ((ν : Measure P).map Prod.fst) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    exact (integral_map measurable_fst.aemeasurable hm).symm
  have hv_lt : (∫⁻ z : P, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(ν : Measure P)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hx_z_lt : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2) ∂(ν : Measure P)) < ⊤ := by
    rw [← lintegral_map (f := fun x : V => ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop) measurable_fst]
    exact hx_fst_lt
  have hsum_lt : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν : Measure P)) < ⊤ := by
    have hle : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν : Measure P)) ≤
        (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2) ∂(ν : Measure P)) +
          ∫⁻ z : P, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(ν : Measure P) := by
      rw [← lintegral_add_left (by fun_prop)]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hx_z_lt, hv_lt⟩)
  refine ⟨hsum_lt, hx_int, hv_int, ?_, hv_le⟩
  rw [ProbabilityMeasure.toMeasure_map] at hx_le
  rw [hx_eq]
  exact hx_le

/-- **Phase-space finite second moment from finite entropy under spatial `T₂(ρ)`**
(TeX lines 547–553 & 1277): every `ν ∈ P(ℝ^{2d})` with `klDiv ν μ < ⊤` automatically belongs
to `P₂(ℝ^{2d})`. -/
theorem lintegral_phase_norm_sq_lt_top_of_talagrand_klDiv
    {μ_X : ProbabilityMeasure V}
    (hμ_X2 : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X : Measure V)) < ⊤)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ μ_X ≤ ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (μ_X : Measure V))
    {ν : ProbabilityMeasure P}
    (hkl : klDiv (ν : Measure P) ((μ_X : Measure V).prod (stdGaussian V)) < ⊤) :
    (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν : Measure P)) < ⊤ :=
  (phase_second_moments_le_of_talagrand_klDiv hμ_X2 hρ hT2 hkl).1

/-- Core product-entropy current bound: under spatial `T₂(ρ)` and finite `Ent_μ(ν)`,
`C_{μ_X}(ν)² ≤ (2 / ρ) * Ent_{μ_X}(ν_x) * (2 * Ent_v(ν))`. -/
private theorem current_sq_le_two_div_rho_mul_spatial_kl_mul_two_vel_kl
    {U : V → ℝ} (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (gibbsMeasure volume U hZ))
    {ν : ProbabilityMeasure P}
    (hkl : klDiv (ν : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    {T_opt : V → V} (hT_meas : Measurable T_opt)
    (_hT_push : ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V).map T_opt =
      gibbsMeasure volume U hZ)
    (hT_opt : (∫⁻ x : V, edist x (T_opt x) ^ (2 : ℝ)
        ∂((ν.map Prod.fst : ProbabilityMeasure V) : Measure V)) =
      transportCost 2 (ν.map Prod.fst)
        ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩) :
    (∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)) ^ 2 ≤
      (2 / ρ) * (klDiv ((ν : Measure P).fst) (gibbsMeasure volume U hZ)).toReal *
        (2 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod (stdGaussian V))).toReal) := by
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
  let κ : Measure V := stdGaussian V
  let μ : Measure P := μ_X.prod κ
  let g : P → ℝ := fun z => ((ν : Measure P).rnDeriv μ z).toReal
  have hg_m : Measurable g := ((ν : Measure P).measurable_rnDeriv μ).ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun _ => ENNReal.toReal_nonneg
  have hν_ac : (ν : Measure P) ≪ μ := (klDiv_ne_top_iff.mp hkl.ne).1
  have hν : (ν : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g z)) := by
    have hwd : μ.withDensity ((ν : Measure P).rnDeriv μ) = (ν : Measure P) :=
      Measure.withDensity_rnDeriv_eq (ν : Measure P) μ hν_ac
    rw [← hwd]
    refine withDensity_congr_ae ((Measure.rnDeriv_lt_top (ν : Measure P) μ).mono fun z hz => ?_)
    exact (ENNReal.ofReal_toReal hz.ne).symm
  have hmass : (∫ z : P, g z ∂μ) = 1 := by
    have h1 : (∫ z : P, (1 : ℝ) ∂(ν : Measure P)) = 1 := by simp
    rw [hν, integral_withDensity_eq_integral_toReal_smul hg_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [g, smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)] using h1
  have hsplit := klDiv_prod_ne_top_iff.mp hkl.ne
  have hv2_int : Integrable (fun p : P => ‖p.2‖ ^ 2) (ν : Measure P) :=
    (lintegral_vel_norm_sq_le_of_klDiv hsplit.2.lt_top).1
  let q : V → ℝ := fun x => ∫ v : V, g (x, v) ∂κ
  let j : V → V := fun x => ∫ v : V, g (x, v) • v ∂κ
  have hcond := conditional_mean_integrable_and_entropy_bound hg_m hg0 hmass
    (hν ▸ hv2_int) (hν ▸ hkl.ne)
  dsimp only at hcond
  rw [← hν] at hcond
  have hT2_x : (transportCost 2 (ν.map Prod.fst) μ_X_pm).toReal ≤
      (2 / ρ) * (klDiv ((ν : Measure P).fst) μ_X).toReal := by
    have h2 := hT2 (ν.map Prod.fst)
    have hfst : ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V) = (ν : Measure P).fst := rfl
    rw [hfst] at h2
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsplit.1) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  have hmarg := density_marginal_properties hg_m hg0 hmass
  have hqm : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hjm : Measurable j :=
    (hg_m.smul (measurable_snd : Measurable (fun p : P => p.2))).stronglyMeasurable.integral_prod_right'.measurable
  have hq_nn : ∀ x, 0 ≤ q x := hmarg.2.1
  have hq_fst : ((ν : Measure P).fst) = μ_X.withDensity (fun x => ENNReal.ofReal (q x)) := by
    simpa [hν, μ_X, κ] using hmarg.2.2.2
  have hdisp_fst_lint : (∫⁻ x : V, ENNReal.ofReal (‖x - T_opt x‖ ^ 2) ∂((ν : Measure P).fst)) =
      transportCost 2 (ν.map Prod.fst) μ_X_pm := by
    have hfst : ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V) = (ν : Measure P).fst := rfl
    rw [← hfst, ← hT_opt]
    refine lintegral_congr fun x => ?_
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hdisp_fst_lt : (∫⁻ x : V, ENNReal.ofReal (‖x - T_opt x‖ ^ 2) ∂((ν : Measure P).fst)) < ⊤ := by
    rw [hdisp_fst_lint]
    exact (hT2 (ν.map Prod.fst)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsplit.1.lt_top)
  have hdisp_fst_int : Integrable (fun x : V => ‖x - T_opt x‖ ^ 2) ((ν : Measure P).fst) :=
    (lintegral_ofReal_ne_top_iff_integrable ((measurable_id.sub hT_meas).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hdisp_fst_lt.ne
  have hdisp_int : Integrable (fun x : V => q x * ‖x - T_opt x‖ ^ 2) μ_X := by
    have hi := hdisp_fst_int
    rw [hq_fst, integrable_withDensity_iff_integrable_smul₀' hqm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hdisp_bound : ∫ x : V, q x * ‖x - T_opt x‖ ^ 2 ∂μ_X ≤
      (2 / ρ) * (klDiv ((ν : Measure P).fst) μ_X).toReal := by
    have hwd : ∫ x : V, q x * ‖x - T_opt x‖ ^ 2 ∂μ_X =
        ∫ x : V, ‖x - T_opt x‖ ^ 2 ∂((ν : Measure P).fst) := by
      rw [hq_fst, integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
    have htr_real : (∫ x : V, ‖x - T_opt x‖ ^ 2 ∂((ν : Measure P).fst)) =
        (transportCost 2 (ν.map Prod.fst) μ_X_pm).toReal := by
      have hm_meas : Measurable (fun x : V => ‖x - T_opt x‖ ^ 2) :=
        (measurable_id.sub hT_meas).norm.pow_const 2
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        hm_meas.aestronglyMeasurable, hdisp_fst_lint]
    rw [hwd, htr_real]
    exact hT2_x
  have hdisp_ν_int : Integrable (fun z : P => ‖z.1 - T_opt z.1‖ ^ 2) (ν : Measure P) := by
    have h1 : Integrable (fun x : V => ‖x - T_opt x‖ ^ 2) ((ν : Measure P).map Prod.fst) :=
      hdisp_fst_int
    exact h1.comp_measurable measurable_fst
  have hcur_ν_int : Integrable (fun z : P => ⟪z.2, z.1 - T_opt z.1⟫) (ν : Measure P) := by
    refine ((hv2_int.add hdisp_ν_int).div_const 2).mono' ?_ ?_
    · exact (measurable_snd.aestronglyMeasurable.inner
        ((measurable_fst.sub (hT_meas.comp measurable_fst)).aestronglyMeasurable))
    · filter_upwards with z
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      calc
        |⟪z.2, z.1 - T_opt z.1⟫| ≤ ‖z.2‖ * ‖z.1 - T_opt z.1‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖z.2‖ ^ 2 + ‖z.1 - T_opt z.1‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖z.2‖ - ‖z.1 - T_opt z.1‖)]
  have hv_ν_int : Integrable (fun z : P => z.2) (ν : Measure P) := by
    refine ((integrable_const (1 : ℝ)).add hv2_int).mono' measurable_snd.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z.2‖ - 1), norm_nonneg z.2]
  have hcur_μ_int : Integrable (fun z : P => g z * ⟪z.2, z.1 - T_opt z.1⟫) μ := by
    have hi := hcur_ν_int
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hg_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (Eventually.of_forall fun z => ?_)
    simp [ENNReal.toReal_ofReal (hg0 z), smul_eq_mul]
  have hv_μ_int : Integrable (fun z : P => g z • z.2) μ := by
    have hi := hv_ν_int
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hg_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (Eventually.of_forall fun z => ?_)
    simp [ENNReal.toReal_ofReal (hg0 z)]
  let u : V → V := fun x => (q x)⁻¹ • j x
  let w : V → V := fun x => x - T_opt x
  have hcur_eq : ∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P) =
      ∫ x : V, q x * ⟪u x, w x⟫ ∂μ_X := by
    have hwd : ∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P) =
        ∫ z : P, g z * ⟪z.2, z.1 - T_opt z.1⟫ ∂μ := by
      rw [hν, integral_withDensity_eq_integral_toReal_smul hg_m.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [ENNReal.toReal_ofReal (hg0 z), smul_eq_mul]
    rw [hwd, integral_prod _ hcur_μ_int]
    refine integral_congr_ae ?_
    have hg_int_ae : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g (x, v)) κ :=
      (integrable_of_integral_eq_one hmass).prod_right_ae
    filter_upwards [hg_int_ae, hv_μ_int.prod_right_ae] with x hgx hvx
    have hinner : ∫ v : V, g (x, v) * ⟪v, w x⟫ ∂κ = ⟪j x, w x⟫ := by
      calc
        ∫ v : V, g (x, v) * ⟪v, w x⟫ ∂κ = ∫ v : V, ⟪w x, g (x, v) • v⟫ ∂κ := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [real_inner_smul_right, real_inner_comm]
        _ = ⟪w x, ∫ v : V, g (x, v) • v ∂κ⟫ := integral_inner hvx (w x)
        _ = ⟪j x, w x⟫ := real_inner_comm _ _
    rw [hinner]
    by_cases hqx : q x = 0
    · have hae0 : (fun v : V => g (x, v)) =ᵐ[κ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun v => hg0 (x, v)) hgx).mp hqx
      have hj0 : j x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with v hv0
        simp [hv0]
      simp [hqx, hj0]
    · rw [← real_inner_smul_left, smul_smul, mul_inv_cancel₀ hqx, one_smul]
  have hprod_int : Integrable (fun x : V => q x * (‖u x‖ * ‖w x‖)) μ_X := by
    refine ((hcond.1.add hdisp_int).div_const 2).mono' ?_ ?_
    · exact (hqm.mul ((hqm.inv.smul hjm).norm.mul (measurable_id.sub hT_meas).norm)).aestronglyMeasurable
    · filter_upwards with x
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hq_nn x) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      nlinarith [sq_nonneg (‖u x‖ - ‖w x‖), hq_nn x]
  have hcur_meas : AEStronglyMeasurable (fun x : V => q x * ⟪u x, w x⟫) μ_X :=
    hqm.aestronglyMeasurable.mul ((hqm.inv.smul hjm).aestronglyMeasurable.inner
      (measurable_id.sub hT_meas).aestronglyMeasurable)
  have hcur_int : Integrable (fun x : V => q x * ⟪u x, w x⟫) μ_X := by
    refine hprod_int.mono' hcur_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hq_nn x)
  let I : ℝ := ∫ x : V, q x * (‖u x‖ * ‖w x‖) ∂μ_X
  let A : ℝ := ∫ x : V, q x * ‖u x‖ ^ 2 ∂μ_X
  let B : ℝ := ∫ x : V, q x * ‖w x‖ ^ 2 ∂μ_X
  have hI_nn : 0 ≤ I := integral_nonneg fun x =>
    mul_nonneg (hq_nn x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hA_nn : 0 ≤ A := integral_nonneg fun x => mul_nonneg (hq_nn x) (sq_nonneg _)
  have hB_nn : 0 ≤ B := integral_nonneg fun x => mul_nonneg (hq_nn x) (sq_nonneg _)
  have hI_sq : I ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hae : (fun x : V => q x * ‖u x‖ ^ 2) =ᵐ[μ_X] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hq_nn x) (sq_nonneg _)) hcond.1).mp hA0
      have hI0 : I = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        rcases mul_eq_zero.mp hx with hqx | hux
        · simp [hqx]
        · have : ‖u x‖ = 0 := sq_eq_zero_iff.mp hux
          simp [this]
      rw [hI0, zero_pow two_ne_zero]
      exact mul_nonneg hA_nn hB_nn
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hAu_int : Integrable (fun x : V => q x * ‖u x‖ ^ 2) μ_X := hcond.1
      let t : ℝ := I / A
      have hquad_nn : 0 ≤ ∫ x : V, q x * (t * ‖u x‖ - ‖w x‖) ^ 2 ∂μ_X :=
        integral_nonneg fun x => mul_nonneg (hq_nn x) (sq_nonneg _)
      have hquad_eq : (∫ x : V, q x * (t * ‖u x‖ - ‖w x‖) ^ 2 ∂μ_X) =
          t ^ 2 * A - 2 * t * I + B := by
        have hdecomp_pt : (fun x : V => q x * (t * ‖u x‖ - ‖w x‖) ^ 2) =
            fun x : V => (t ^ 2 * (q x * ‖u x‖ ^ 2) - 2 * t * (q x * (‖u x‖ * ‖w x‖))) +
              q x * ‖w x‖ ^ 2 := by
          funext x; ring
        rw [hdecomp_pt]
        have hsub : (∫ x : V, t ^ 2 * (q x * ‖u x‖ ^ 2) - 2 * t * (q x * (‖u x‖ * ‖w x‖)) ∂μ_X) =
            t ^ 2 * A - 2 * t * I := by
          rw [integral_sub (hAu_int.const_mul _) (hprod_int.const_mul _),
            integral_const_mul, integral_const_mul]
        have hadd := integral_add ((hAu_int.const_mul (t ^ 2)).sub (hprod_int.const_mul (2 * t))) hdisp_int
        have hadd' : (∫ x : V, (t ^ 2 * (q x * ‖u x‖ ^ 2) - 2 * t * (q x * (‖u x‖ * ‖w x‖))) + q x * ‖w x‖ ^ 2 ∂μ_X) =
            (∫ x : V, t ^ 2 * (q x * ‖u x‖ ^ 2) - 2 * t * (q x * (‖u x‖ * ‖w x‖)) ∂μ_X) +
              ∫ x : V, q x * ‖w x‖ ^ 2 ∂μ_X := hadd
        rw [hadd', hsub]
      rw [hquad_eq] at hquad_nn
      have hmul := mul_nonneg hApos.le hquad_nn
      have halg : A * (t ^ 2 * A - 2 * t * I + B) = A * B - I ^ 2 := by
        dsimp [t]; field_simp [hApos.ne']; ring
      linarith [hmul, halg]
  have hI_le_abs : |∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)| ≤ I := by
    rw [hcur_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ x : V, q x * ⟪u x, w x⟫ ∂μ_X‖ ≤ ∫ x : V, ‖q x * ⟪u x, w x⟫‖ ∂μ_X :=
        norm_integral_le_integral_norm _
      _ ≤ I := by
        refine integral_mono hcur_int.norm hprod_int fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hq_nn x)
  have hcur_sq_le_I : (∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)) ^ 2 ≤ I ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hI_le_abs 2
  have hAB : A * B ≤ (2 / ρ) * (klDiv ((ν : Measure P).fst) μ_X).toReal *
      (2 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal) := by
    have hAB' : B * A ≤ ((2 / ρ) * (klDiv ((ν : Measure P).fst) μ_X).toReal) *
        (2 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal) :=
      mul_le_mul hdisp_bound hcond.2 hA_nn (by positivity)
    linarith [hAB']
  exact hcur_sq_le_I.trans (hI_sq.trans hAB)

/-- **First inequality of TeX `(2.11)` (`eq:current-t2`, TeX L543–545)**: under `T₂(ρ)` for `μ_X`,
`|C_{μ_X}(g)|² ≤ (2 / ρ) Ent_{μ_X}(q) I_v(g)`. -/
theorem abs_current_sq_le_two_div_rho_mul_spatial_entropy_mul_fisher_of_talagrand
    {U : V → ℝ} (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (gibbsMeasure volume U hZ))
    {ν : ProbabilityMeasure P}
    {g : P → ℝ} (hg0 : ∀ᵐ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)), 0 ≤ g z)
    (hmass : (∫ z, g z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hν : (ν : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g z)))
    (hkl : klDiv (ν : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (hI : velocityFisherInformation U hZ g hg0 hmass < ⊤)
    {T_opt : V → V} (hT_meas : Measurable T_opt)
    (hT_push : ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V).map T_opt =
      gibbsMeasure volume U hZ)
    (hT_opt : (∫⁻ x : V, edist x (T_opt x) ^ (2 : ℝ)
        ∂((ν.map Prod.fst : ProbabilityMeasure V) : Measure V)) =
      transportCost 2 (ν.map Prod.fst)
        ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩) :
    (∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)) ^ 2 ≤
      (2 / ρ) * (klDiv ((ν : Measure P).fst) (gibbsMeasure volume U hZ)).toReal *
        (velocityFisherInformation U hZ g hg0 hmass).toReal := by
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let κ : Measure V := stdGaussian V
  let μ : Measure P := μ_X.prod κ
  have hcore := current_sq_le_two_div_rho_mul_spatial_kl_mul_two_vel_kl hZ hρ hT2 hkl
    hT_meas hT_push hT_opt
  obtain ⟨G, hG_wg, hG_mem⟩ :=
    (velocityFisherInformation_lt_top_iff_exists_memLp U hZ g hg0 hmass).mp hI
  let g_can : P → ℝ := fun z => ((ν : Measure P).rnDeriv μ z).toReal
  have hg_can_m : Measurable g_can := ((ν : Measure P).measurable_rnDeriv μ).ennreal_toReal
  have hg_can_0 : ∀ z, 0 ≤ g_can z := fun _ => ENNReal.toReal_nonneg
  have hν_ac : (ν : Measure P) ≪ μ := (klDiv_ne_top_iff.mp hkl.ne).1
  have hν_eq : (ν : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g_can z)) := by
    have hwd : μ.withDensity ((ν : Measure P).rnDeriv μ) = (ν : Measure P) :=
      Measure.withDensity_rnDeriv_eq (ν : Measure P) μ hν_ac
    rw [← hwd]
    refine withDensity_congr_ae ((Measure.rnDeriv_lt_top (ν : Measure P) μ).mono fun z hz => ?_)
    exact (ENNReal.ofReal_toReal hz.ne).symm
  have hg_can_mass : (∫ z : P, g_can z ∂μ) = 1 := by
    have h1 : (∫ z : P, (1 : ℝ) ∂(ν : Measure P)) = 1 := by simp
    rw [hν_eq, integral_withDensity_eq_integral_toReal_smul hg_can_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [g_can, smul_eq_mul, ENNReal.toReal_ofReal (hg_can_0 _)] using h1
  have hg_aem : AEMeasurable g μ := (integrable_of_integral_eq_one hmass).aemeasurable
  have hrn_eq : (fun z : P => ENNReal.ofReal (g_can z)) =ᵐ[μ] fun z : P => ENNReal.ofReal (g z) := by
    have h1 : ((ν : Measure P).rnDeriv μ) =ᵐ[μ] fun z : P => ENNReal.ofReal (g z) := by
      rw [hν]
      exact Measure.rnDeriv_withDensity₀ μ hg_aem.ennreal_ofReal
    filter_upwards [Measure.rnDeriv_lt_top (ν : Measure P) μ, h1] with z hz hEq
    simpa [g_can, ENNReal.ofReal_toReal hz.ne] using hEq
  have hg_ae_μ : g_can =ᵐ[μ] g := by
    filter_upwards [hrn_eq, hg0] with z hEq hgnn
    have htr := congrArg ENNReal.toReal hEq
    simpa [ENNReal.toReal_ofReal (hg_can_0 z), ENNReal.toReal_ofReal hgnn] using htr
  have hvol_ac_μ : (volume : Measure P) ≪ μ := by
    have h1 : (volume : Measure V) ≪ gibbsMeasure volume U hZ :=
      absolutelyContinuous_gibbsMeasure hZ
    have h2 : (volume : Measure V) ≪ stdGaussian V := by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous' measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun v => by
          have : 0 < stdGaussianPDFReal v := by unfold stdGaussianPDFReal; positivity
          exact (ENNReal.ofReal_pos.mpr this).ne')
    rw [Measure.volume_eq_prod]
    exact h1.prod h2
  have hg_ae_vol : g =ᵐ[volume] g_can := (hvol_ac_μ.ae_eq hg_ae_μ).symm
  have hsqrt_ae_vol : (fun z => Real.sqrt (g z)) =ᵐ[volume.restrict ((⊤ : Opens P) : Set P)]
      fun z => Real.sqrt (g_can z) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact hg_ae_vol.mono fun z hz => by dsimp only; rw [hz]
  have hG_can : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun z => Real.sqrt (g_can z)) G :=
    hG_wg.congr_ae hsqrt_ae_vol EventuallyEq.rfl
  obtain ⟨_, hlsi⟩ := conditional_gaussian_lsi hZ hg_can_m hg_can_0 hg_can_mass hG_can hG_mem
  have hkl_v_eq : μ.withDensity (fun p => ENNReal.ofReal (g_can p)) = (ν : Measure P) := hν_eq.symm
  rw [hkl_v_eq] at hlsi
  have hG_sq_int : Integrable (fun z : P => ‖G z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq hG_mem.norm.aestronglyMeasurable).mp hG_mem.norm
  have hI_eq : (velocityFisherInformation U hZ g hg0 hmass).toReal =
      4 * ∫ z : P, ‖G z‖ ^ 2 ∂μ := by
    rw [velocityFisherInformation_eq_lintegral U hZ g hg0 hmass hG_wg]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hlsi_2 : 2 * (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal ≤
      (velocityFisherInformation U hZ g hg0 hmass).toReal := by
    rw [hI_eq]
    linarith [hlsi]
  exact hcore.trans (mul_le_mul_of_nonneg_left hlsi_2 (by positivity))

/-- **Second inequality of TeX `(2.11)` (`eq:current-t2`, TeX L543–545)**:
under `T₂(ρ)` for `μ_X`, `|C_{μ_X}(ν)| ≤ ρ^{-1/2} Ent_μ(ν)`. -/
theorem abs_current_le_inv_sqrt_mul_entropy_of_talagrand
    {U : V → ℝ} (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure V) (gibbsMeasure volume U hZ))
    {ν : ProbabilityMeasure P}
    (hkl : klDiv (ν : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    {T_opt : V → V} (hT_meas : Measurable T_opt)
    (hT_push : ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V).map T_opt =
      gibbsMeasure volume U hZ)
    (hT_opt : (∫⁻ x : V, edist x (T_opt x) ^ (2 : ℝ)
        ∂((ν.map Prod.fst : ProbabilityMeasure V) : Measure V)) =
      transportCost 2 (ν.map Prod.fst)
        ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩) :
    |∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)| ≤
      (Real.sqrt ρ)⁻¹ *
        (klDiv (ν : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V))).toReal := by
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let κ : Measure V := stdGaussian V
  let μ : Measure P := μ_X.prod κ
  have hcore := current_sq_le_two_div_rho_mul_spatial_kl_mul_two_vel_kl hZ hρ hT2 hkl
    hT_meas hT_push hT_opt
  have hdecomp : (klDiv (ν : Measure P) μ).toReal =
      (klDiv ((ν : Measure P).fst) μ_X).toReal +
        (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal :=
    toReal_klDiv_prod_eq_fst_add hkl.ne
  let Ex : ℝ := (klDiv ((ν : Measure P).fst) μ_X).toReal
  let Ec : ℝ := (klDiv (ν : Measure P) (((ν : Measure P).fst).prod κ)).toReal
  have hEc_nn : 0 ≤ Ec := ENNReal.toReal_nonneg
  have hEx_nn : 0 ≤ Ex := ENNReal.toReal_nonneg
  have hAM : 4 * (Ex * Ec) ≤ (Ex + Ec) ^ 2 := by nlinarith [sq_nonneg (Ex - Ec)]
  have hRHS_sq : (∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)) ^ 2 ≤
      ((Real.sqrt ρ)⁻¹ * (Ex + Ec)) ^ 2 := by
    calc
      (∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)) ^ 2 ≤
          (2 / ρ) * Ex * (2 * Ec) := hcore
      _ = ρ⁻¹ * (4 * (Ex * Ec)) := by ring
      _ ≤ ρ⁻¹ * (Ex + Ec) ^ 2 := mul_le_mul_of_nonneg_left hAM (by positivity)
      _ = ((Real.sqrt ρ)⁻¹ * (Ex + Ec)) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hρ.le]
  have hle : |∫ z : P, ⟪z.2, z.1 - T_opt z.1⟫ ∂(ν : Measure P)| ≤ (Real.sqrt ρ)⁻¹ * (Ex + Ec) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hRHS_sq (by positivity))
  simpa only [Ex, Ec, ← hdecomp] using hle

end EntropyMomentAndCurrent

end SpaceTimeHWI.Probability

end
