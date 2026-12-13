/-
Underdamped Langevin L²/L¹ Markov contraction semigroup via resolvents and Yosida approximation.
-/
module

public import SpaceTimeHWI.Kinetic.LangevinGenerator
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Underdamped Langevin Semigroup (`P_t^*` on `L²(μ)` and `L¹(μ)`)

Using the essential m-dissipativity established in `SpaceTimeHWI.Kinetic.LangevinGenerator`,
this module constructs:
1. The `L²(μ)` density and observable resolvents `R_λ = (λ I - A₀)⁻¹`,
   `R_λ^* = (λ I - L₀)⁻¹`, their resolvent identities, Markov/positivity/mass-preservation
   properties, and the bounded velocity-gradient resolvent `∇_v R_λ` (for `γ > 0`).
2. The Yosida semigroups `T_n(t) = exp(t A_n)` and the strongly continuous contraction
   semigroup `P_t^* : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`, satisfying the space-time weak Langevin PDE.
3. The `L¹(μ)` Markov contraction extension `langevinDensitySemigroupL1` and the
   narrowly continuous probability curve `langevinProbabilityCurve : C(Icc 0 T, ProbabilityMeasure P)`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Metric Set MetaMathlibExt
open SpaceTimeHWI.Probability SpaceTimeHWI.Analysis
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section SmoothNegativePart

/-! ### Section 1A: Smooth negative-part primitive for resolvent positivity -/

private noncomputable def negPartSlope (s : ℝ) : ℝ :=
  s * expNegInvGlue s

private noncomputable def negPartPrimitive (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(-r), negPartSlope s

private lemma negPartSlope_contDiff : ContDiff ℝ ∞ negPartSlope :=
  contDiff_id.mul expNegInvGlue.contDiff

private lemma negPartSlope_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : negPartSlope s = 0 := by
  dsimp only [negPartSlope]
  rw [expNegInvGlue.zero_of_nonpos hs, mul_zero]

private lemma negPartSlope_nonneg (s : ℝ) : 0 ≤ negPartSlope s := by
  by_cases hs : s ≤ 0
  · rw [negPartSlope_zero_of_nonpos hs]
  · rw [not_le] at hs
    exact mul_nonneg hs.le (expNegInvGlue.pos_of_pos hs).le

private lemma negPartSlope_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < negPartSlope s :=
  mul_pos hs (expNegInvGlue.pos_of_pos hs)

private lemma negPartSlope_deriv_nonpos {s : ℝ} (hs : s < 0) :
    deriv negPartSlope s = 0 := by
  have hev : negPartSlope =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => negPartSlope_zero_of_nonpos ht.le
  rw [hev.deriv_eq, deriv_const]

private lemma negPartSlope_deriv_pos {s : ℝ} (hs : 0 < s) :
    deriv negPartSlope s = (1 + s⁻¹) * Real.exp (-s⁻¹) := by
  have heq : negPartSlope =ᶠ[𝓝 s] fun t => t * Real.exp (-t⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => by
      simp [negPartSlope, expNegInvGlue, not_le.mpr ht]
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
  have hinv : HasDerivAt (fun t : ℝ => -t⁻¹) (s ^ 2)⁻¹ s := by
    have hi := hasDerivAt_inv hs.ne'
    convert hi.neg using 1
    ring
  have h2 := hinv.exp
  have hp := h1.mul h2
  convert hp.deriv using 1
  field_simp [hs.ne']

private lemma negPartSlope_deriv_continuous : Continuous (deriv negPartSlope) :=
  ((negPartSlope_contDiff.of_le (m := 1) (by simp)).continuous_deriv le_rfl)

private lemma negPartSlope_deriv_nonneg (s : ℝ) : 0 ≤ deriv negPartSlope s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [negPartSlope_deriv_nonpos hs]
  · have hlim : Tendsto (deriv negPartSlope) (𝓝[<] (0 : ℝ)) (𝓝 (deriv negPartSlope 0)) :=
      negPartSlope_deriv_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (deriv negPartSlope) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (negPartSlope_deriv_nonpos ht).symm)
    rw [tendsto_nhds_unique hlim h0]
  · rw [negPartSlope_deriv_pos hs]
    positivity

private lemma negPartSlope_deriv_le_one (s : ℝ) : deriv negPartSlope s ≤ 1 := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [negPartSlope_deriv_nonpos hs]; exact zero_le_one
  · have hlim : Tendsto (deriv negPartSlope) (𝓝[<] (0 : ℝ)) (𝓝 (deriv negPartSlope 0)) :=
      negPartSlope_deriv_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (deriv negPartSlope) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (negPartSlope_deriv_nonpos ht).symm)
    rw [tendsto_nhds_unique hlim h0]; exact zero_le_one
  · rw [negPartSlope_deriv_pos hs]
    have hexp_pos : 0 < Real.exp (-s⁻¹) := Real.exp_pos _
    have hadd : 1 + s⁻¹ ≤ Real.exp s⁻¹ := by linarith [Real.add_one_le_exp s⁻¹]
    calc
      (1 + s⁻¹) * Real.exp (-s⁻¹) ≤ Real.exp s⁻¹ * Real.exp (-s⁻¹) :=
        mul_le_mul_of_nonneg_right hadd hexp_pos.le
      _ = Real.exp (s⁻¹ + (-s⁻¹)) := (Real.exp_add _ _).symm
      _ = 1 := by simp

private lemma negPartPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt negPartPrimitive (-negPartSlope (-r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, negPartSlope s) (negPartSlope (-r)) (-r) :=
    intervalIntegral.integral_hasDerivAt_right (negPartSlope_contDiff.continuous.intervalIntegrable _ _)
      negPartSlope_contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      negPartSlope_contDiff.continuous.continuousAt
  have h2 : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
  change HasDerivAt ((fun x : ℝ => ∫ s in (0 : ℝ)..x, negPartSlope s) ∘ fun x => -x)
    (-negPartSlope (-r)) r
  convert (h1.comp r h2) using 1
  ring

private lemma negPartPrimitive_deriv (r : ℝ) :
    deriv negPartPrimitive r = -negPartSlope (-r) :=
  (negPartPrimitive_hasDerivAt r).deriv

private lemma negPartPrimitive_contDiff : ContDiff ℝ ∞ negPartPrimitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun r => (negPartPrimitive_hasDerivAt r).differentiableAt, ?_⟩
  have heq : deriv negPartPrimitive = fun r => -negPartSlope (-r) :=
    funext negPartPrimitive_deriv
  rw [heq]
  exact (negPartSlope_contDiff.comp contDiff_neg).neg

private lemma negPartPrimitive_deriv_zero : deriv negPartPrimitive 0 = 0 := by
  rw [negPartPrimitive_deriv, neg_zero, negPartSlope_zero_of_nonpos le_rfl, neg_zero]

private lemma negPartPrimitive_deriv_nonpos (r : ℝ) : deriv negPartPrimitive r ≤ 0 := by
  rw [negPartPrimitive_deriv]
  exact neg_nonpos.mpr (negPartSlope_nonneg (-r))

private lemma negPartPrimitive_mul_deriv_nonneg (r : ℝ) : 0 ≤ r * deriv negPartPrimitive r := by
  by_cases hr : 0 ≤ r
  · rw [negPartPrimitive_deriv, negPartSlope_zero_of_nonpos (neg_nonpos.mpr hr), neg_zero, mul_zero]
  · rw [not_le] at hr
    exact mul_nonneg_of_nonpos_of_nonpos hr.le (negPartPrimitive_deriv_nonpos r)

private lemma negPartPrimitive_mul_deriv_pos_of_neg {r : ℝ} (hr : r < 0) :
    0 < r * deriv negPartPrimitive r := by
  rw [negPartPrimitive_deriv]
  exact mul_pos_of_neg_of_neg hr (neg_neg_iff_pos.mpr (negPartSlope_pos_of_pos (neg_pos.mpr hr)))

private lemma negPartPrimitive_second_deriv (r : ℝ) :
    deriv (deriv negPartPrimitive) r = deriv negPartSlope (-r) := by
  have heq : deriv negPartPrimitive = fun x => -negPartSlope (-x) :=
    funext negPartPrimitive_deriv
  rw [heq]
  have hd : HasDerivAt negPartSlope (deriv negPartSlope (-r)) (-r) :=
    (negPartSlope_contDiff.differentiable (by simp) (-r)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
  have hc := (hd.comp r h2).neg
  change deriv (-negPartSlope ∘ Neg.neg) r = _
  simpa only [mul_neg_one, neg_neg] using hc.deriv

private lemma negPartPrimitive_second_deriv_nonneg (r : ℝ) :
    0 ≤ deriv (deriv negPartPrimitive) r := by
  rw [negPartPrimitive_second_deriv]
  exact negPartSlope_deriv_nonneg (-r)

private lemma negPartPrimitive_deriv_lipschitz : LipschitzWith 1 (deriv negPartPrimitive) := by
  have hdiff : Differentiable ℝ (deriv negPartPrimitive) := by
    have heq : deriv negPartPrimitive = fun x => -negPartSlope (-x) :=
      funext negPartPrimitive_deriv
    rw [heq]
    exact ((negPartSlope_contDiff.comp contDiff_neg).neg).differentiable (by simp)
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun r => ?_
  change ‖deriv (deriv negPartPrimitive) r‖ ≤ (1 : ℝ≥0)
  rw [Real.norm_eq_abs, negPartPrimitive_second_deriv,
    abs_of_nonneg (negPartSlope_deriv_nonneg (-r))]
  exact negPartSlope_deriv_le_one (-r)

end SmoothNegativePart

section Resolvents

/-! ### Section 1B: `L²(μ)` density and observable resolvents, Markov properties, and `∇_v R_λ` -/

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma l2_subtype_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS : Dense (S : Set E)) : DenseRange (S.subtypeL : S → E) := by
  change Dense (Set.range (S.subtypeL : S → E))
  rw [Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype]
  exact hS

private lemma l2_subtype_isUniformInducing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) : IsUniformInducing (S.subtypeL : S → E) :=
  (Isometry.of_dist_eq fun x y => by
    change dist (x : E) (y : E) = dist x y
    rfl).isUniformInducing

private lemma norm_toLp_sq_eq_integral_sq_gen {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hfz
  rw [hfz, RCLike.inner_apply, conj_trivial, sq]

private lemma norm_toLp_V_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → V} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hfz
  rw [hfz, real_inner_self_eq_norm_sq]

private lemma inner_toLp_eq_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, f z * g z ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
  rw [hfz, hgz, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma langevinTransportOp_zero (U : V → ℝ) (z : P) :
    langevinTransportOp U (0 : P → ℝ) z = 0 := by
  simp [langevinTransportOp]

private lemma langevinOUOp_zero (z : P) :
    langevinOUOp (0 : P → ℝ) z = 0 := by
  simp [langevinOUOp, phaseVelLaplacian]

private lemma langevinDensityGen_zero' (U : V → ℝ) (γ : ℝ) (z : P) :
    langevinDensityGen U γ (0 : P → ℝ) z = 0 := by
  simp [langevinDensityGen, langevinTransportOp_zero, langevinOUOp_zero]

private lemma langevinTransportOp_add (U : V → ℝ) {φ₁ φ₂ : P → ℝ}
    (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂) (z : P) :
    langevinTransportOp U (fun q => φ₁ q + φ₂ q) z =
      langevinTransportOp U φ₁ z + langevinTransportOp U φ₂ z := by
  dsimp only [langevinTransportOp]
  rw [fderiv_fun_add (h₁.differentiable one_ne_zero z) (h₂.differentiable one_ne_zero z), add_apply]

private lemma langevinOUOp_add {φ₁ φ₂ : P → ℝ}
    (h₁ : ContDiff ℝ 2 φ₁) (h₂ : ContDiff ℝ 2 φ₂) (z : P) :
    langevinOUOp (fun q => φ₁ q + φ₂ q) z = langevinOUOp φ₁ z + langevinOUOp φ₂ z := by
  have hd1 := h₁.differentiable (by norm_num) z
  have hd2 := h₂.differentiable (by norm_num) z
  have hLap : phaseVelLaplacian (fun q => φ₁ q + φ₂ q) z =
      phaseVelLaplacian φ₁ z + phaseVelLaplacian φ₂ z := by
    dsimp only [phaseVelLaplacian]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs1 : DifferentiableAt ℝ (fun q => fderiv ℝ φ₁ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((h₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hs2 : DifferentiableAt ℝ (fun q => fderiv ℝ φ₂ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((h₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hfun : (fun q => fderiv ℝ (fun p => φ₁ p + φ₂ p) q (0, EuclideanSpace.single i (1 : ℝ))) =
        fun q => fderiv ℝ φ₁ q (0, EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ φ₂ q (0, EuclideanSpace.single i (1 : ℝ)) := funext fun q => by
      rw [fderiv_fun_add (h₁.differentiable (by norm_num) q) (h₂.differentiable (by norm_num) q),
        add_apply]
    rw [hfun, fderiv_fun_add hs1 hs2, add_apply]
  dsimp only [langevinOUOp]
  rw [hLap, fderiv_fun_add hd1 hd2, add_apply]
  ring

private lemma langevinDensityGen_add' (U : V → ℝ) (γ : ℝ) {φ₁ φ₂ : P → ℝ}
    (h₁ : ContDiff ℝ 2 φ₁) (h₂ : ContDiff ℝ 2 φ₂) (z : P) :
    langevinDensityGen U γ (fun q => φ₁ q + φ₂ q) z =
      langevinDensityGen U γ φ₁ z + langevinDensityGen U γ φ₂ z := by
  dsimp only [langevinDensityGen]
  rw [langevinTransportOp_add U (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) z,
    langevinOUOp_add h₁ h₂ z]
  ring

private lemma langevinTransportOp_smul (U : V → ℝ) (c : ℝ) {φ : P → ℝ}
    (hφ : ContDiff ℝ 1 φ) (z : P) :
    langevinTransportOp U (fun q => c * φ q) z = c * langevinTransportOp U φ z := by
  dsimp only [langevinTransportOp]
  rw [fderiv_const_mul (hφ.differentiable one_ne_zero z), smul_apply, smul_eq_mul]

private lemma langevinOUOp_smul (c : ℝ) {φ : P → ℝ}
    (hφ : ContDiff ℝ 2 φ) (z : P) :
    langevinOUOp (fun q => c * φ q) z = c * langevinOUOp φ z := by
  have hd := hφ.differentiable (by norm_num) z
  have hLap : phaseVelLaplacian (fun q => c * φ q) z = c * phaseVelLaplacian φ z := by
    dsimp only [phaseVelLaplacian]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : DifferentiableAt ℝ (fun q => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hfun : (fun q => fderiv ℝ (fun p => c * φ p) q (0, EuclideanSpace.single i (1 : ℝ))) =
        fun q => c * fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ)) := funext fun q => by
      rw [fderiv_const_mul (hφ.differentiable (by norm_num) q), smul_apply, smul_eq_mul]
    rw [hfun, fderiv_const_mul hs, smul_apply, smul_eq_mul]
  dsimp only [langevinOUOp]
  rw [hLap, fderiv_const_mul hd, smul_apply, smul_eq_mul]
  ring

private lemma langevinDensityGen_smul' (U : V → ℝ) (γ c : ℝ) {φ : P → ℝ}
    (hφ : ContDiff ℝ 2 φ) (z : P) :
    langevinDensityGen U γ (fun q => c * φ q) z = c * langevinDensityGen U γ φ z := by
  dsimp only [langevinDensityGen]
  rw [langevinTransportOp_smul U c (hφ.of_le (by norm_num)) z, langevinOUOp_smul c hφ z]
  ring

private noncomputable def densityCoreSubmodule
    (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) :
    Submodule ℝ (Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) where
  carrier := { g | ∃ (φ : P → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
    (hg : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))), g = hg.toLp _ }
  zero_mem' := by
    have hpoint : (0 : P → ℝ) =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
        fun z => lam * (0 : P → ℝ) z - langevinDensityGen U γ 0 z :=
      Eventually.of_forall fun z => by simp [langevinDensityGen_zero']
    have h0 : MemLp (fun z => lam * (0 : P → ℝ) z - langevinDensityGen U γ 0 z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
      MemLp.zero.ae_eq hpoint
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, h0, Lp.ext ?_⟩
    exact (Lp.coeFn_zero ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))).trans
      (hpoint.trans (MemLp.coeFn_toLp h0).symm)
  add_mem' := by
    rintro g₁ g₂ ⟨φ₁, hφ₁, hsupp₁, hg₁, rfl⟩ ⟨φ₂, hφ₂, hsupp₂, hg₂, rfl⟩
    have hsum_mem : MemLp (fun z => lam * (φ₁ z + φ₂ z) - langevinDensityGen U γ (fun q => φ₁ q + φ₂ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg₁.add hg₂).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.add_apply, langevinDensityGen_add' U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => φ₁ z + φ₂ z, hφ₁.add hφ₂, hsupp₁.add hsupp₂, hsum_mem, Lp.ext ?_⟩
    filter_upwards [hsum_mem.coeFn_toLp, Lp.coeFn_add (hg₁.toLp _) (hg₂.toLp _),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with z h0 h1 h2 h3
    rw [h0, h1, Pi.add_apply, h2, h3,
      langevinDensityGen_add' U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
    ring
  smul_mem' := by
    rintro c g ⟨φ, hφ, hsupp, hg, rfl⟩
    have hsmul_mem : MemLp (fun z => lam * (c * φ z) - langevinDensityGen U γ (fun q => c * φ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg.const_smul c).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, langevinDensityGen_smul' U γ c (hφ.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => c * φ z, contDiff_const.mul hφ, hsupp.comp_left (mul_zero c), hsmul_mem, Lp.ext ?_⟩
    filter_upwards [hsmul_mem.coeFn_toLp, Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp] with z h0 h1 h2
    rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2,
      langevinDensityGen_smul' U γ c (hφ.of_le (by norm_num)) z]
    ring

private lemma densityCoreSubmodule_dense
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    Dense (densityCoreSubmodule U hU hZ γ lam :
      Set (Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))) := by
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨φ, hφ, hφ_supp, hmem, hlt⟩ :=
    dense_range_sub_langevinDensityGen U hU hZ hK γ hγ lam hlam g hε
  refine ⟨hmem.toLp _, ?_, ⟨φ, hφ, hφ_supp, hmem, rfl⟩⟩
  simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt

private lemma langevinDensityGen_core_unique
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ₁ φ₂ : P → ℝ} (hφ₁ : ContDiff ℝ 2 φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 2 φ₂) (hsupp₂ : HasCompactSupport φ₂)
    (hg₁ : MemLp (fun z => lam * φ₁ z - langevinDensityGen U γ φ₁ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg₂ : MemLp (fun z => lam * φ₂ z - langevinDensityGen U γ φ₂ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (heq : hg₁.toLp _ = hg₂.toLp _)
    (hf₁ : MemLp φ₁ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf₂ : MemLp φ₂ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    hf₁.toLp φ₁ = hf₂.toLp φ₂ := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let δ := fun z => φ₁ z - φ₂ z
  have hδ_cd : ContDiff ℝ 2 δ := hφ₁.sub hφ₂
  have hδ_supp : HasCompactSupport δ := hsupp₁.sub hsupp₂
  obtain ⟨hδ_mem, _hAδ_mem, hdiss⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam hδ_cd hδ_supp
  have hgen_sub (z : P) : langevinDensityGen U γ δ z =
      langevinDensityGen U γ φ₁ z - langevinDensityGen U γ φ₂ z := by
    have hadd := langevinDensityGen_add' U γ hδ_cd hφ₂ z
    have hid : (fun q => δ q + φ₂ q) = φ₁ := funext fun q => by simp [δ]
    rw [hid] at hadd
    linarith
  have hae_g : (fun z => lam * δ z - langevinDensityGen U γ δ z) =ᵐ[μ] 0 := by
    have hsub_lp : hg₁.toLp _ - hg₂.toLp _ = (0 : Lp ℝ 2 μ) := sub_eq_zero.mpr heq
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp, Lp.coeFn_sub (hg₁.toLp _) (hg₂.toLp _),
      Lp.coeFn_zero ℝ 2 μ] with z hz1 hz2 hzs hz0
    rw [hsub_lp] at hzs
    have hz_eq : ((hg₁.toLp _ : P → ℝ) z) = ((hg₂.toLp _ : P → ℝ) z) := by
      rw [← sub_eq_zero, ← Pi.sub_apply, ← hzs, hz0, Pi.zero_apply]
    rw [hz1, hz2] at hz_eq
    dsimp only [Pi.zero_apply, δ]
    rw [hgen_sub z]
    linarith
  have hint0 : ∫ z, (lam * δ z - langevinDensityGen U γ δ z) ^ 2 ∂μ = 0 := by
    rw [← integral_zero (α := P) (G := ℝ) (μ := μ)]
    refine integral_congr_ae ?_
    filter_upwards [hae_g] with z hz
    rw [hz, Pi.zero_apply, sq, mul_zero]
  rw [hint0] at hdiss
  have hlamδ0 : ∫ z, (lam * δ z) ^ 2 ∂μ = 0 :=
    le_antisymm hdiss (integral_nonneg fun z => sq_nonneg _)
  have hae_δ : δ =ᵐ[μ] 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg (lam * δ z))
      (hδ_mem.const_mul lam).integrable_sq).mp hlamδ0
    filter_upwards [hsq] with z hz
    have hmul : lam * δ z = 0 := sq_eq_zero_iff.mp hz
    exact (mul_eq_zero.mp hmul).resolve_left hlam.ne'
  refine Lp.ext ?_
  filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp, hae_δ] with z hz1 hz2 hzd
  rw [hz1, hz2]
  exact sub_eq_zero.mp hzd

private lemma langevinDensityGen_core_norm_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg_mem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    ‖hφ_mem.toLp φ‖ ≤ lam⁻¹ * ‖hg_mem.toLp _‖ := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  obtain ⟨hφ', _hA', hdiss⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam hφ hsupp
  have hlam_sq : (lam * ‖hφ_mem.toLp φ‖) ^ 2 ≤ ‖hg_mem.toLp _‖ ^ 2 := by
    rw [norm_toLp_sq_eq_integral_sq_gen hg_mem, mul_pow,
      norm_toLp_sq_eq_integral_sq_gen hφ_mem, ← integral_const_mul]
    refine (integral_congr_ae (Eventually.of_forall fun z => by ring)).symm.trans_le hdiss
  have hmul_le : lam * ‖hφ_mem.toLp φ‖ ≤ ‖hg_mem.toLp _‖ :=
    le_of_sq_le_sq hlam_sq (norm_nonneg _)
  calc
    ‖hφ_mem.toLp φ‖ = lam⁻¹ * (lam * ‖hφ_mem.toLp φ‖) := by field_simp [hlam.ne']
    _ ≤ lam⁻¹ * ‖hg_mem.toLp _‖ := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hlam.le)

private noncomputable def langevinDensityResolventCore
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    densityCoreSubmodule U hU hZ γ lam →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  classical
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let S := densityCoreSubmodule U hU hZ γ lam
  have htoLp (y : S) : ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ, y.1 = hmem.toLp _ := by
    rcases y.2 with ⟨φ, hφ, hφ_supp, hmem, hy⟩
    exact ⟨φ, hφ, hφ_supp, hmem, hy⟩
  let φ_fn : S → P → ℝ := fun y => Classical.choose (htoLp y)
  have hφ_cd (y : S) : ContDiff ℝ ∞ (φ_fn y) := (Classical.choose_spec (htoLp y)).1
  have hφ_supp (y : S) : HasCompactSupport (φ_fn y) := (Classical.choose_spec (htoLp y)).2.1
  have hφ_hg (y : S) : MemLp (fun z => lam * φ_fn y z - langevinDensityGen U γ (φ_fn y) z) 2 μ :=
    (Classical.choose_spec (htoLp y)).2.2.choose
  have hy_eq (y : S) : y.1 = (hφ_hg y).toLp _ := (Classical.choose_spec (htoLp y)).2.2.choose_spec
  have hφ_mem (y : S) : MemLp (φ_fn y) 2 μ :=
    (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
      ((hφ_cd y).of_le (by norm_num)) (hφ_supp y)).1
  let map_fn : S → Lp ℝ 2 μ := fun y => (hφ_mem y).toLp (φ_fn y)
  have huniq {y : S} {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
      (hgψ : MemLp (fun z => lam * ψ z - langevinDensityGen U γ ψ z) 2 μ) (hyψ : y.1 = hgψ.toLp _)
      (hψ_mem : MemLp ψ 2 μ) : map_fn y = hψ_mem.toLp ψ :=
    langevinDensityGen_core_unique U hU hZ γ hγ lam hlam
      ((hφ_cd y).of_le (by norm_num)) (hφ_supp y) (hψ.of_le (by norm_num)) hψ_supp
      (hφ_hg y) hgψ ((hy_eq y).symm.trans hyψ) (hφ_mem y) hψ_mem
  refine LinearMap.mkContinuous
    { toFun := map_fn
      map_add' := fun y₁ y₂ => by
        let φ₁ := φ_fn y₁
        let φ₂ := φ_fn y₂
        let φ₁₂ : P → ℝ := fun z => φ₁ z + φ₂ z
        have h12_cd : ContDiff ℝ ∞ φ₁₂ := (hφ_cd y₁).add (hφ_cd y₂)
        have h12_supp : HasCompactSupport φ₁₂ := (hφ_supp y₁).add (hφ_supp y₂)
        obtain ⟨h12_mem, hA12_mem, _⟩ :=
          memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
            (h12_cd.of_le (by norm_num)) h12_supp
        have hg12_mem : MemLp (fun z => lam * φ₁₂ z - langevinDensityGen U γ φ₁₂ z) 2 μ :=
          (h12_mem.const_mul lam).sub hA12_mem
        have hy12 : (y₁ + y₂).1 = hg12_mem.toLp _ := by
          rw [Submodule.coe_add, hy_eq y₁, hy_eq y₂]
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_add ((hφ_hg y₁).toLp _) ((hφ_hg y₂).toLp _),
            (hφ_hg y₁).coeFn_toLp, (hφ_hg y₂).coeFn_toLp, hg12_mem.coeFn_toLp] with z h0 h1 h2 h3
          rw [h0, Pi.add_apply, h1, h2, h3]
          dsimp only [φ₁₂, φ₁, φ₂]
          rw [langevinDensityGen_add' U γ ((hφ_cd y₁).of_le (by norm_num))
            ((hφ_cd y₂).of_le (by norm_num)) z]
          ring
        have hsum_lp : h12_mem.toLp φ₁₂ = map_fn y₁ + map_fn y₂ := by
          refine Lp.ext ?_
          filter_upwards [h12_mem.coeFn_toLp, Lp.coeFn_add (map_fn y₁) (map_fn y₂),
            (hφ_mem y₁).coeFn_toLp, (hφ_mem y₂).coeFn_toLp] with z h0 h1 h2 h3
          rw [h0, h1, Pi.add_apply, h2, h3]
        exact (huniq h12_cd h12_supp hg12_mem hy12 h12_mem).trans hsum_lp
      map_smul' := fun c y => by
        let φ := φ_fn y
        let cφ : P → ℝ := fun z => c * φ z
        have hc_cd : ContDiff ℝ ∞ cφ := contDiff_const.mul (hφ_cd y)
        have hc_supp : HasCompactSupport cφ := (hφ_supp y).comp_left (mul_zero c)
        obtain ⟨hc_mem, hAc_mem, _⟩ :=
          memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
            (hc_cd.of_le (by norm_num)) hc_supp
        have hgc_mem : MemLp (fun z => lam * cφ z - langevinDensityGen U γ cφ z) 2 μ :=
          (hc_mem.const_mul lam).sub hAc_mem
        have hyc : (c • y).1 = hgc_mem.toLp _ := by
          rw [Submodule.coe_smul, hy_eq y]
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_smul c ((hφ_hg y).toLp _), (hφ_hg y).coeFn_toLp,
            hgc_mem.coeFn_toLp] with z h0 h1 h2
          rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2]
          dsimp only [cφ, φ]
          rw [langevinDensityGen_smul' U γ c ((hφ_cd y).of_le (by norm_num)) z]
          ring
        have hsmul_lp : hc_mem.toLp cφ = c • map_fn y := by
          refine Lp.ext ?_
          filter_upwards [hc_mem.coeFn_toLp, Lp.coeFn_smul c (map_fn y),
            (hφ_mem y).coeFn_toLp] with z h0 h1 h2
          rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2]
        exact (huniq hc_cd hc_supp hgc_mem hyc hc_mem).trans hsmul_lp }
    lam⁻¹ fun y => by
      have hbd := langevinDensityGen_core_norm_le U hU hZ γ hγ lam hlam
        ((hφ_cd y).of_le (by norm_num)) (hφ_supp y) (hφ_mem y) (hφ_hg y)
      change ‖map_fn y‖ ≤ lam⁻¹ * ‖(y : Lp ℝ 2 μ)‖
      rwa [← hy_eq y] at hbd

private lemma langevinDensityResolventCore_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hdiff : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinDensityResolventCore U hU hZ γ hγ lam hlam
      ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩ = hφ_mem.toLp φ := by
  unfold langevinDensityResolventCore
  erw [LinearMap.mkContinuous_apply]
  let S := densityCoreSubmodule U hU hZ γ lam
  let x : S := ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩
  have htoLp : ∃ ψ : P → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∃ hmem : MemLp (fun z => lam * ψ z - langevinDensityGen U γ ψ z) 2 _, x.1 = hmem.toLp _ := by
    rcases x.2 with ⟨ψ, hψ, hψ_supp, hmem, hxy⟩
    exact ⟨ψ, hψ, hψ_supp, hmem, hxy⟩
  have hψ_hg : MemLp (fun z => lam * Classical.choose htoLp z -
      langevinDensityGen U γ (Classical.choose htoLp) z) 2 _ :=
    (Classical.choose_spec htoLp).2.2.choose
  have hψ_mem : MemLp (Classical.choose htoLp) 2 _ :=
    (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
      ((Classical.choose_spec htoLp).1.of_le (by norm_num)) (Classical.choose_spec htoLp).2.1).1
  exact langevinDensityGen_core_unique U hU hZ γ hγ lam hlam
    ((Classical.choose_spec htoLp).1.of_le (by norm_num)) (Classical.choose_spec htoLp).2.1
    (hφ.of_le (by norm_num)) hφ_supp hψ_hg hdiff
    (Classical.choose_spec htoLp).2.2.choose_spec.symm hψ_mem hφ_mem

/-- The `L²(μ)` density resolvent `R_λ = (λ I - A₀)⁻¹` (`λ > 0`, `γ ≥ 0`). -/
noncomputable def langevinDensityResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (_hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  (langevinDensityResolventCore U hU hZ γ hγ lam hlam).extend
    (densityCoreSubmodule U hU hZ γ lam).subtypeL

theorem opNorm_langevinDensityResolvent_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    ‖langevinDensityResolvent U hU hZ hK γ hγ lam hlam‖ ≤ lam⁻¹ := by
  let S := densityCoreSubmodule U hU hZ γ lam
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :=
    l2_subtype_dense S (densityCoreSubmodule_dense U hU hZ hK γ hγ lam hlam)
  have hle : ∀ x : S, ‖x‖ ≤ (1 : ℝ≥0) * ‖(S.subtypeL : S →L[ℝ] Lp ℝ 2 _) x‖ := fun x => by
    simp only [NNReal.coe_one, one_mul, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.norm_coe, le_rfl]
  have h1 := ContinuousLinearMap.opNorm_extend_le
    (langevinDensityResolventCore U hU hZ γ hγ lam hlam) (e := S.subtypeL) hdense hle
  have hcore : ‖langevinDensityResolventCore U hU hZ γ hγ lam hlam‖ ≤ lam⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun y => ?_
    rcases y with ⟨g, hg⟩
    rcases hg with ⟨φ, hφ, hφ_supp, hdiff, rfl⟩
    have hφ_mem := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
      (hφ.of_le (by norm_num)) hφ_supp).1
    rw [langevinDensityResolventCore_apply U hU hZ γ hγ lam hlam hφ hφ_supp hdiff hφ_mem]
    exact langevinDensityGen_core_norm_le U hU hZ γ hγ lam hlam
      (hφ.of_le (by norm_num)) hφ_supp hφ_mem hdiff
  exact h1.trans (by simpa only [NNReal.coe_one, one_mul] using hcore)

theorem langevinDensityResolvent_apply_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hdiff : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinDensityResolvent U hU hZ hK γ hγ lam hlam (hdiff.toLp _) = hφ_mem.toLp φ := by
  let S := densityCoreSubmodule U hU hZ γ lam
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :=
    l2_subtype_dense S (densityCoreSubmodule_dense U hU hZ hK γ hγ lam hlam)
  let x : S := ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩
  change (langevinDensityResolventCore U hU hZ γ hγ lam hlam).extend S.subtypeL (S.subtypeL x) = _
  rw [ContinuousLinearMap.extend_eq _ hdense (l2_subtype_isUniformInducing S) x]
  exact langevinDensityResolventCore_apply U hU hZ γ hγ lam hlam hφ hφ_supp hdiff hφ_mem

/-! ### Section 1C: Velocity reflection, observable resolvent, adjointness, and resolvent identity -/

private lemma stdGaussianPDFReal_neg' (v : V) :
    stdGaussianPDFReal (-v) = stdGaussianPDFReal v := by
  dsimp only [stdGaussianPDFReal]
  rw [norm_neg]

private lemma measurePreserving_velNeg_gibbsProd'
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    MeasurePreserving (fun z : P => (z.1, -z.2))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have hκ : MeasurePreserving (Neg.neg : V → V) (stdGaussian V) (stdGaussian V) := by
    refine ⟨measurable_neg, ?_⟩
    rw [stdGaussian_eq_withDensity]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_neg),
      ← lintegral_indicator hs]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure V)).lintegral_comp_emb
      (MeasurableEquiv.neg V).measurableEmbedding
      (s.indicator fun v => ENNReal.ofReal (stdGaussianPDFReal v))
    refine (lintegral_congr_ae (Eventually.of_forall fun v => ?_)).trans hcomp
    by_cases hv : -v ∈ s
    · simp [hv, stdGaussianPDFReal_neg' v]
    · simp [hv]
  exact (MeasurePreserving.id (gibbsMeasure volume U hZ)).prod hκ

private lemma langevinObservableGen_comp_velNeg'
    (U : V → ℝ) (γ : ℝ) {ψ : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : P) :
    langevinObservableGen U γ (fun q : P => ψ (q.1, -q.2)) z =
      langevinDensityGen U γ ψ (z.1, -z.2) := by
  let R : P → P := fun q => (q.1, -q.2)
  let L_flip : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ V V).prod (-(ContinuousLinearMap.snd ℝ V V))
  have hR_fderiv (q : P) : HasFDerivAt R L_flip q :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have hf_comp (q : P) : fderiv ℝ (fun p => ψ (R p)) q = (fderiv ℝ ψ (R q)).comp L_flip :=
    ((hψ.differentiable (by norm_num) (R q)).hasFDerivAt.comp q (hR_fderiv q)).fderiv
  have hLa : langevinTransportOp U (fun q => ψ (R q)) z = -langevinTransportOp U ψ (R z) := by
    dsimp only [langevinTransportOp]
    rw [hf_comp z, ContinuousLinearMap.comp_apply]
    have hvec : L_flip (z.2, -gradient U z.1) = -((-z.2), -gradient U z.1) := by
      ext <;> simp [L_flip]
    rw [hvec, map_neg]
  have hdrift : fderiv ℝ (fun q => ψ (R q)) z (0, z.2) = fderiv ℝ ψ (R z) (0, -z.2) := by
    rw [hf_comp z, ContinuousLinearMap.comp_apply]
    have hvec : L_flip (0, z.2) = (0, -z.2) := by ext <;> simp [L_flip]
    rw [hvec]
  have hLap : phaseVelLaplacian (fun q => ψ (R q)) z = phaseVelLaplacian ψ (R z) := by
    dsimp only [phaseVelLaplacian]
    refine Finset.sum_congr rfl fun i _ => ?_
    let ei : P := (0, EuclideanSpace.single i (1 : ℝ))
    have hfn : (fun q : P => fderiv ℝ (fun p => ψ (R p)) q ei) =
        fun q : P => -(fun p => fderiv ℝ ψ p ei) (R q) := by
      funext q
      rw [hf_comp q, ContinuousLinearMap.comp_apply]
      have hvec : L_flip ei = -ei := by ext <;> simp [L_flip, ei]
      rw [hvec, map_neg]
    have hdiff_s : DifferentiableAt ℝ (fun p : P => fderiv ℝ ψ p ei) (R z) :=
      (((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) (R z)
    have hd : HasFDerivAt (fun q : P => -(fun p => fderiv ℝ ψ p ei) (R q))
        (-((fderiv ℝ (fun p => fderiv ℝ ψ p ei) (R z)).comp L_flip)) z :=
      (hdiff_s.hasFDerivAt.comp z (hR_fderiv z)).neg
    rw [hfn, hd.fderiv, neg_apply, ContinuousLinearMap.comp_apply]
    have hvec : L_flip ei = -ei := by ext <;> simp [L_flip, ei]
    rw [hvec, map_neg, neg_neg]
  dsimp only [langevinObservableGen, langevinDensityGen, langevinOUOp]
  rw [hLa, hdrift, hLap]

private noncomputable def velFlipCLM
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  let hmp := measurePreserving_velNeg_gibbsProd' U hZ
  let T := Lp.compMeasurePreserving (E := ℝ) (p := 2) (fun z : P => (z.1, -z.2)) hmp
  LinearMap.mkContinuous
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun c f => by
        refine Lp.ext ?_
        have hcomp := Lp.coeFn_compMeasurePreserving (c • f) hmp
        have hsmul := Lp.coeFn_smul c (T f)
        have hcomp_f := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
        have hf := Lp.coeFn_compMeasurePreserving f hmp
        filter_upwards [hcomp, hsmul, hcomp_f, hf] with z h0 h1 h2 h3
        rw [h0]
        simp only [RingHom.id_apply] at h1 ⊢
        rw [h1, Pi.smul_apply, smul_eq_mul]
        dsimp only [Function.comp_def] at h2 ⊢
        rw [h2, Pi.smul_apply, smul_eq_mul, h3]
        rfl }
    1 fun f => by
      change ‖T f‖ ≤ 1 * ‖f‖
      rw [Lp.norm_compMeasurePreserving f hmp, one_mul]

private lemma opNorm_velFlipCLM_le
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    ‖velFlipCLM U hZ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  unfold velFlipCLM
  erw [LinearMap.mkContinuous_apply]
  change ‖Lp.compMeasurePreserving (E := ℝ) (p := 2) (fun z : P => (z.1, -z.2))
    (measurePreserving_velNeg_gibbsProd' U hZ) f‖ ≤ 1 * ‖f‖
  rw [Lp.norm_compMeasurePreserving, one_mul]

private lemma velFlipCLM_coeFn
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (velFlipCLM U hZ f : P → ℝ) =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      fun z => (f : P → ℝ) (z.1, -z.2) := by
  unfold velFlipCLM
  erw [LinearMap.mkContinuous_apply]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_velNeg_gibbsProd' U hZ)

private lemma velFlipCLM_toLp
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ : P → ℝ} (hφ : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hφ_rev : MemLp (fun z : P => φ (z.1, -z.2)) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    velFlipCLM U hZ (hφ.toLp φ) = hφ_rev.toLp _ := by
  refine Lp.ext ?_
  have hmp := measurePreserving_velNeg_gibbsProd' U hZ
  have hae := hmp.quasiMeasurePreserving.ae_eq_comp hφ.coeFn_toLp
  filter_upwards [velFlipCLM_coeFn U hZ (hφ.toLp φ), hae, hφ_rev.coeFn_toLp] with z h0 h1 h2
  rw [h0, h2]
  exact h1

private lemma velFlipCLM_comp_self
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    (velFlipCLM U hZ).comp (velFlipCLM U hZ) = ContinuousLinearMap.id ℝ _ := by
  ext1 f
  refine Lp.ext ?_
  have hmp := measurePreserving_velNeg_gibbsProd' U hZ
  have hae1 := hmp.quasiMeasurePreserving.ae_eq_comp (velFlipCLM_coeFn U hZ f)
  filter_upwards [velFlipCLM_coeFn U hZ (velFlipCLM U hZ f), hae1] with z h0 h1
  change (velFlipCLM U hZ (velFlipCLM U hZ f) : P → ℝ) z = (f : P → ℝ) z
  rw [h0]
  simpa only [Function.comp_def, neg_neg] using h1

private lemma inner_velFlipCLM
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (f g : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    inner ℝ (velFlipCLM U hZ f) g = inner ℝ f (velFlipCLM U hZ g) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  have hmp := measurePreserving_velNeg_gibbsProd' U hZ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : (∫ z, inner ℝ ((velFlipCLM U hZ f : P → ℝ) z) ((g : P → ℝ) z) ∂μ) =
      ∫ z, inner ℝ ((f : P → ℝ) (z.1, -z.2)) ((g : P → ℝ) z) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [velFlipCLM_coeFn U hZ f] with z hz
    rw [hz]
  have h2 : (∫ z, inner ℝ ((f : P → ℝ) z) ((velFlipCLM U hZ g : P → ℝ) z) ∂μ) =
      ∫ z, inner ℝ ((f : P → ℝ) z) ((g : P → ℝ) (z.1, -z.2)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [velFlipCLM_coeFn U hZ g] with z hz
    rw [hz]
  rw [h1, h2]
  have he := hmp.integral_comp
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl V) (MeasurableEquiv.neg V)).measurableEmbedding
    (fun q : P => inner ℝ ((f : P → ℝ) q) ((g : P → ℝ) (q.1, -q.2)))
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans he
  simp only [RCLike.inner_apply, conj_trivial, neg_neg]

/-- The `L²(μ)` observable resolvent `R_λ^* = (λ I - L₀)⁻¹` (`λ > 0`, `γ ≥ 0`). -/
noncomputable def langevinObservableResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  (velFlipCLM U hZ).comp
    ((langevinDensityResolvent U hU hZ hK γ hγ lam hlam).comp (velFlipCLM U hZ))

theorem opNorm_langevinObservableResolvent_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    ‖langevinObservableResolvent U hU hZ hK γ hγ lam hlam‖ ≤ lam⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun f => ?_
  dsimp only [langevinObservableResolvent, ContinuousLinearMap.comp_apply]
  have h1 := ContinuousLinearMap.le_opNorm (velFlipCLM U hZ)
    (langevinDensityResolvent U hU hZ hK γ hγ lam hlam (velFlipCLM U hZ f))
  have h2 := ContinuousLinearMap.le_opNorm
    (langevinDensityResolvent U hU hZ hK γ hγ lam hlam) (velFlipCLM U hZ f)
  have h3 := ContinuousLinearMap.le_opNorm (velFlipCLM U hZ) f
  have hn1 := opNorm_velFlipCLM_le U hZ
  have hn2 := opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ lam hlam
  calc
    ‖velFlipCLM U hZ (langevinDensityResolvent U hU hZ hK γ hγ lam hlam (velFlipCLM U hZ f))‖
      ≤ 1 * ‖langevinDensityResolvent U hU hZ hK γ hγ lam hlam (velFlipCLM U hZ f)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
    _ ≤ lam⁻¹ * ‖velFlipCLM U hZ f‖ := by rw [one_mul]; exact h2.trans (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _))
    _ ≤ lam⁻¹ * (1 * ‖f‖) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))) (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ * ‖f‖ := by rw [one_mul]

theorem langevinObservableResolvent_apply_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hdiff : MemLp (fun z => lam * ψ z - langevinObservableGen U γ ψ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hψ_mem : MemLp ψ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinObservableResolvent U hU hZ hK γ hγ lam hlam (hdiff.toLp _) = hψ_mem.toLp ψ := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let R_homeo : P ≃ₜ P := Homeomorph.prodCongr (Homeomorph.refl V) (Homeomorph.neg V)
  let ψ_rev : P → ℝ := fun q => ψ (q.1, -q.2)
  have hR_cd : ContDiff ℝ ∞ (fun q : P => (q.1, -q.2)) := contDiff_fst.prodMk contDiff_snd.neg
  have hrev_cd : ContDiff ℝ ∞ ψ_rev := hψ.comp hR_cd
  have hrev_supp : HasCompactSupport ψ_rev := hψ_supp.comp_homeomorph R_homeo
  obtain ⟨hrev_mem, hArev_mem, _⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam (hrev_cd.of_le (by norm_num)) hrev_supp
  have hdiff_rev : MemLp (fun z => lam * ψ_rev z - langevinDensityGen U γ ψ_rev z) 2 μ :=
    (hrev_mem.const_mul lam).sub hArev_mem
  have hflip1 : velFlipCLM U hZ (hdiff.toLp _) = hdiff_rev.toLp _ := by
    refine Lp.ext ?_
    have hmp := measurePreserving_velNeg_gibbsProd' U hZ
    have hae := hmp.quasiMeasurePreserving.ae_eq_comp hdiff.coeFn_toLp
    filter_upwards [velFlipCLM_coeFn U hZ (hdiff.toLp _), hae, hdiff_rev.coeFn_toLp] with z h0 h1 h2
    rw [h0]
    rw [Function.comp_apply] at h1
    rw [h1, h2]
    have hcomp := langevinObservableGen_comp_velNeg' U γ (hrev_cd.of_le (by norm_num)) (z.1, -z.2)
    have hrev_rev_fun : (fun q : P => ψ_rev (q.1, -q.2)) = ψ := funext fun q => by simp [ψ_rev]
    rw [hrev_rev_fun] at hcomp
    simp only [neg_neg] at hcomp
    dsimp only [Function.comp_apply, ψ_rev]
    rw [hcomp]
  dsimp only [langevinObservableResolvent, ContinuousLinearMap.comp_apply]
  rw [hflip1, langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hrev_cd hrev_supp hdiff_rev hrev_mem]
  have hid : (fun z : P => ψ_rev (z.1, -z.2)) = ψ := funext fun z => by simp [ψ_rev]
  have hrev_rev : MemLp (fun z : P => ψ_rev (z.1, -z.2)) 2 μ := by rwa [hid]
  rw [velFlipCLM_toLp U hZ hrev_mem hrev_rev]
  exact Lp.ext (Filter.EventuallyEq.trans hrev_rev.coeFn_toLp (by rw [hid]; exact hψ_mem.coeFn_toLp.symm))

theorem inner_langevinDensityResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (f g : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    inner ℝ (langevinDensityResolvent U hU hZ hK γ hγ lam hlam f) g =
      inner ℝ f (langevinObservableResolvent U hU hZ hK γ hγ lam hlam g) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  let Rstar := langevinObservableResolvent U hU hZ hK γ hγ lam hlam
  have hid_obs : ∀ ψ : P → ℝ, ∀ (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
      (hg : MemLp (fun z => lam * ψ z - langevinObservableGen U γ ψ z) 2 μ),
      inner ℝ (R f) (hg.toLp _) = inner ℝ f (Rstar (hg.toLp _)) := by
    intro ψ hψ hψ_supp hg
    have hψ_mem := (memLp_langevinObservableGen_and_dissipative U hU hZ γ hγ lam hlam
      (hψ.of_le (by norm_num)) hψ_supp).1
    have hcore_g : Rstar (hg.toLp _) = hψ_mem.toLp ψ :=
      langevinObservableResolvent_apply_core U hU hZ hK γ hγ lam hlam hψ hψ_supp hg hψ_mem
    rw [hcore_g]
    have hcore_eq : ∀ φ : P → ℝ, ∀ (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
        (hf : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ),
        inner ℝ (R (hf.toLp _)) (hg.toLp _) = inner ℝ (hf.toLp _) (hψ_mem.toLp ψ) := by
      intro φ hφ hφ_supp hf
      have hφ_mem := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
        (hφ.of_le (by norm_num)) hφ_supp).1
      rw [langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hφ hφ_supp hf hφ_mem]
      rw [inner_toLp_eq_integral_mul hφ_mem hg, inner_toLp_eq_integral_mul hf hψ_mem]
      obtain ⟨hi1, hi2, hibp⟩ := integral_mul_langevinDensityGen U hU hZ γ
        (hψ.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ_supp
      have hi_mul : Integrable (fun z => φ z * (lam * ψ z)) μ :=
        (hφ_mem.integrable_mul (hψ_mem.const_mul lam))
      have hi_mul2 : Integrable (fun z => (lam * φ z) * ψ z) μ :=
        ((hφ_mem.const_mul lam).integrable_mul hψ_mem)
      have hlhs : (∫ z, φ z * (lam * ψ z - langevinObservableGen U γ ψ z) ∂μ) =
          (∫ z, φ z * (lam * ψ z) ∂μ) - ∫ z, langevinObservableGen U γ ψ z * φ z ∂μ := by
        rw [← integral_sub hi_mul hi2]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      have hrhs : (∫ z, (lam * φ z - langevinDensityGen U γ φ z) * ψ z ∂μ) =
          (∫ z, (lam * φ z) * ψ z ∂μ) - ∫ z, ψ z * langevinDensityGen U γ φ z ∂μ := by
        rw [← integral_sub hi_mul2 hi1]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      have h1 : (∫ z, φ z * (lam * ψ z) ∂μ) = ∫ z, (lam * φ z) * ψ z ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z => by ring)
      linarith [hlhs, hrhs, hibp, h1]
    let L1 : Lp ℝ 2 μ →L[ℝ] ℝ := (innerSL ℝ (hg.toLp _)).comp R
    let L2 : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (hψ_mem.toLp ψ)
    have hL12 : L1 = L2 := by
      refine ContinuousLinearMap.ext_on ((densityCoreSubmodule_dense U hU hZ hK γ hγ lam hlam).mono
        Submodule.subset_span) fun u hu => ?_
      rcases hu with ⟨φ, hφ, hφ_supp, hf, rfl⟩
      dsimp only [L1, L2, ContinuousLinearMap.comp_apply]
      rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_comm]
      conv_rhs => rw [real_inner_comm]
      exact hcore_eq φ hφ hφ_supp hf
    have hf_eq := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] ℝ => T f) hL12
    dsimp only [L1, L2, ContinuousLinearMap.comp_apply] at hf_eq
    rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_comm] at hf_eq
    conv_rhs at hf_eq => rw [real_inner_comm]
    exact hf_eq
  let M1 : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (R f)
  let M2 : Lp ℝ 2 μ →L[ℝ] ℝ := (innerSL ℝ f).comp Rstar
  have hM12 : M1 = M2 := by
    have hdense_obs : Dense { g | ∃ (ψ : P → ℝ) (_ : ContDiff ℝ ∞ ψ) (_ : HasCompactSupport ψ)
        (hg : MemLp (fun z => lam * ψ z - langevinObservableGen U γ ψ z) 2 μ), g = hg.toLp _ } := by
      rw [Metric.dense_iff]
      intro v ε hε
      obtain ⟨ψ, hψ, hψ_supp, hmem, hlt⟩ :=
        dense_range_sub_langevinObservableGen U hU hZ hK γ hγ lam hlam v hε
      refine ⟨hmem.toLp _, ?_, ⟨ψ, hψ, hψ_supp, hmem, rfl⟩⟩
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
    refine ContinuousLinearMap.ext_on (hdense_obs.mono Submodule.subset_span) fun v hv => ?_
    rcases hv with ⟨ψ, hψ, hψ_supp, hg, rfl⟩
    dsimp only [M1, M2, ContinuousLinearMap.comp_apply]
    rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ]
    exact hid_obs ψ hψ hψ_supp hg
  have hg_eq := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] ℝ => T g) hM12
  dsimp only [M1, M2, ContinuousLinearMap.comp_apply] at hg_eq
  rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ] at hg_eq
  exact hg_eq

theorem langevinDensityResolvent_sub
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    langevinDensityResolvent U hU hZ hK γ hγ lam hlam -
        langevinDensityResolvent U hU hZ hK γ hγ nu hnu =
      (nu - lam) • (langevinDensityResolvent U hU hZ hK γ hγ nu hnu).comp
        (langevinDensityResolvent U hU hZ hK γ hγ lam hlam) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let Rl := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  let Rn := langevinDensityResolvent U hU hZ hK γ hγ nu hnu
  refine ContinuousLinearMap.ext_on ((densityCoreSubmodule_dense U hU hZ hK γ hγ lam hlam).mono
    Submodule.subset_span) fun g hg => ?_
  rcases hg with ⟨φ, hφ, hφ_supp, hf, rfl⟩
  obtain ⟨hφ_mem, hA_mem, _⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam (hφ.of_le (by norm_num)) hφ_supp
  have hf_nu : MemLp (fun z => nu * φ z - langevinDensityGen U γ φ z) 2 μ :=
    (hφ_mem.const_mul nu).sub hA_mem
  have hsplit : hf.toLp _ = hf_nu.toLp _ + (lam - nu) • hφ_mem.toLp φ := by
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_add (hf_nu.toLp _) ((lam - nu) • hφ_mem.toLp φ),
      hf_nu.coeFn_toLp, Lp.coeFn_smul (lam - nu) (hφ_mem.toLp φ), hφ_mem.coeFn_toLp]
      with z h0 h1 h2 h3 h4
    rw [h0, h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
    ring
  have hRl_val : Rl (hf.toLp _) = hφ_mem.toLp φ :=
    langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hφ hφ_supp hf hφ_mem
  have hRn_nu : Rn (hf_nu.toLp _) = hφ_mem.toLp φ :=
    langevinDensityResolvent_apply_core U hU hZ hK γ hγ nu hnu hφ hφ_supp hf_nu hφ_mem
  have hRn_lam : Rn (hf.toLp _) = hφ_mem.toLp φ + (lam - nu) • Rn (hφ_mem.toLp φ) := by
    rw [hsplit, map_add, map_smul, hRn_nu]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  change Rl (hf.toLp _) - Rn (hf.toLp _) = (nu - lam) • Rn (Rl (hf.toLp _))
  rw [hRl_val, hRn_lam]
  have hneg : -(lam - nu) = nu - lam := by ring
  calc
    hφ_mem.toLp φ - (hφ_mem.toLp φ + (lam - nu) • Rn (hφ_mem.toLp φ))
      = -((lam - nu) • Rn (hφ_mem.toLp φ)) := by abel
    _ = (-(lam - nu)) • Rn (hφ_mem.toLp φ) := (neg_smul (lam - nu) _).symm
    _ = (nu - lam) • Rn (hφ_mem.toLp φ) := by rw [hneg]

theorem langevinDensityResolvent_commute
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    (langevinDensityResolvent U hU hZ hK γ hγ lam hlam).comp
        (langevinDensityResolvent U hU hZ hK γ hγ nu hnu) =
      (langevinDensityResolvent U hU hZ hK γ hγ nu hnu).comp
        (langevinDensityResolvent U hU hZ hK γ hγ lam hlam) := by
  by_cases hln : lam = nu
  · subst hln; rfl
  · let Rl := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
    let Rn := langevinDensityResolvent U hU hZ hK γ hγ nu hnu
    have h1 := langevinDensityResolvent_sub U hU hZ hK γ hγ hlam hnu
    have h2 := langevinDensityResolvent_sub U hU hZ hK γ hγ hnu hlam
    have h12 : (Rl - Rn) + (Rn - Rl) = 0 := by abel
    have hsum : (nu - lam) • (Rn.comp Rl - Rl.comp Rn) = 0 := by
      have hneg : (lam - nu) • (Rl.comp Rn) = -((nu - lam) • (Rl.comp Rn)) := by
        ext1 f
        simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply]
        rw [show lam - nu = -(nu - lam) by ring, neg_smul]
      rw [h1, h2, hneg] at h12
      rw [smul_sub, sub_eq_add_neg]
      exact h12
    have hne : nu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hln)
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left hne)).symm

theorem langevinObservableResolvent_sub
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    langevinObservableResolvent U hU hZ hK γ hγ lam hlam -
        langevinObservableResolvent U hU hZ hK γ hγ nu hnu =
      (nu - lam) • (langevinObservableResolvent U hU hZ hK γ hγ nu hnu).comp
        (langevinObservableResolvent U hU hZ hK γ hγ lam hlam) := by
  have h1 := langevinDensityResolvent_sub U hU hZ hK γ hγ hlam hnu
  dsimp only [langevinObservableResolvent]
  ext1 f
  have hcomp_id : ∀ x, velFlipCLM U hZ (velFlipCLM U hZ x) = x := fun x => by
    have := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T x) (velFlipCLM_comp_self U hZ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  have h1f := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T (velFlipCLM U hZ f)) h1
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at h1f ⊢
  rw [hcomp_id, ← map_sub, h1f, map_smul]

theorem langevinObservableResolvent_commute
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    (langevinObservableResolvent U hU hZ hK γ hγ lam hlam).comp
        (langevinObservableResolvent U hU hZ hK γ hγ nu hnu) =
      (langevinObservableResolvent U hU hZ hK γ hγ nu hnu).comp
        (langevinObservableResolvent U hU hZ hK γ hγ lam hlam) := by
  have hc := langevinDensityResolvent_commute U hU hZ hK γ hγ hlam hnu
  dsimp only [langevinObservableResolvent]
  ext1 f
  have hcomp_id : ∀ x, velFlipCLM U hZ (velFlipCLM U hZ x) = x := fun x => by
    have := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T x) (velFlipCLM_comp_self U hZ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  simp only [ContinuousLinearMap.comp_apply]
  rw [hcomp_id, hcomp_id]
  have hf := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T (velFlipCLM U hZ f)) hc
  simp only [ContinuousLinearMap.comp_apply] at hf
  rw [hf]

/-! ### Section 1D: Strong convergence `λ R_λ → I`, positivity, Markov properties, and `∇_v R_λ` -/

theorem tendsto_smul_langevinDensityResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
      langevinDensityResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity) f) atTop (𝓝 f) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  have hcore_tendsto : ∀ (φ : P → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
      (hφ_mem : MemLp φ 2 μ),
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
        langevinDensityResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity) (hφ_mem.toLp φ))
        atTop (𝓝 (hφ_mem.toLp φ)) := by
    intro φ hφ hφ_supp hφ_mem
    have hA_mem := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ 1 zero_lt_one
      (hφ.of_le (by norm_num)) hφ_supp).2.1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd_tendsto : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ‖hA_mem.toLp (langevinDensityGen U γ φ)‖)
        atTop (𝓝 0) := by
      have h_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
      simpa only [zero_mul] using h_inv.mul_const _
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbd_tendsto
    let lam : ℝ := (n : ℝ) + 1
    have hlam : 0 < lam := by positivity
    have hdiff_mem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ :=
      (hφ_mem.const_mul lam).sub hA_mem
    have hsplit : lam • hφ_mem.toLp φ = hdiff_mem.toLp _ + hA_mem.toLp (langevinDensityGen U γ φ) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul lam (hφ_mem.toLp φ), hφ_mem.coeFn_toLp,
        Lp.coeFn_add (hdiff_mem.toLp _) (hA_mem.toLp (langevinDensityGen U γ φ)),
        hdiff_mem.coeFn_toLp, hA_mem.coeFn_toLp] with z h0 h1 h2 h3 h4
      rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2, Pi.add_apply, h3, h4]
      ring
    let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
    have hR_eq : lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ = R (hA_mem.toLp (langevinDensityGen U γ φ)) := by
      have happ := congrArg (fun x => R x) hsplit
      rw [map_smul, map_add,
        langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hφ hφ_supp hdiff_mem hφ_mem] at happ
      exact (eq_sub_of_add_eq' happ.symm).symm
    change ‖lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ ≤ lam⁻¹ * ‖hA_mem.toLp _‖
    rw [hR_eq]
    exact (ContinuousLinearMap.le_opNorm R _).trans
      (mul_le_mul_of_nonneg_right (opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ lam hlam)
        (norm_nonneg _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ, hφ_supp, hφ_mem, hdist⟩ :=
    dense_smooth_compact_in_L2 U hU hZ f (by positivity : (0 : ℝ) < ε / 3)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcore_tendsto φ hφ hφ_supp hφ_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  have hRn_norm : ‖lam • R‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    calc
      lam * ‖R‖ ≤ lam * lam⁻¹ :=
        mul_le_mul_of_nonneg_left (opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ lam hlam) hlam.le
      _ = 1 := mul_inv_cancel₀ hlam.ne'
  rw [dist_eq_norm]
  calc
    ‖lam • R f - f‖ = ‖(lam • R) (f - hφ_mem.toLp φ) + (lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ) +
        (hφ_mem.toLp φ - f)‖ := by
      congr 1; simp only [smul_apply, map_sub]; abel
    _ ≤ ‖(lam • R) (f - hφ_mem.toLp φ)‖ + ‖lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ +
        ‖hφ_mem.toLp φ - f‖ := by
      linarith [norm_add_le ((lam • R) (f - hφ_mem.toLp φ) + (lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ))
          (hφ_mem.toLp φ - f),
        norm_add_le ((lam • R) (f - hφ_mem.toLp φ)) (lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ)]
    _ ≤ 1 * ‖f - hφ_mem.toLp φ‖ + ‖lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ + ‖hφ_mem.toLp φ - f‖ := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm (lam • R) _).trans
        (mul_le_mul_of_nonneg_right hRn_norm (norm_nonneg _))
    _ < (ε / 3) + (ε / 3) + (ε / 3) := by
      rw [one_mul, norm_sub_rev f (hφ_mem.toLp φ)]
      have h2 := hN n hn
      rw [dist_eq_norm] at h2
      linarith
    _ = ε := by ring

theorem tendsto_smul_langevinObservableResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
      langevinObservableResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity) f) atTop (𝓝 f) := by
  have ht := tendsto_smul_langevinDensityResolvent U hU hZ hK γ hγ (velFlipCLM U hZ f)
  have ht2 := (velFlipCLM U hZ).continuous.continuousAt.tendsto.comp ht
  have hid : velFlipCLM U hZ (velFlipCLM U hZ f) = f := by
    have := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f) (velFlipCLM_comp_self U hZ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  rw [hid] at ht2
  refine ht2.congr fun n => ?_
  dsimp only [Function.comp_apply, langevinObservableResolvent, ContinuousLinearMap.comp_apply]
  rw [map_smul]

theorem langevinDensityResolvent_nonneg
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hf : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ)) :
    0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      (langevinDensityResolvent U hU hZ hK γ hγ lam hlam f : P → ℝ) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  let u := R f
  let F := negPartPrimitive
  let dF := deriv negPartPrimitive
  have hdF_mem {w : P → ℝ} (hw : MemLp w 2 μ) : MemLp (fun z => dF (w z)) 2 μ := by
    refine hw.mono ((negPartPrimitive_contDiff.continuous_deriv (by simp)).comp_aestronglyMeasurable
      hw.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    have hlip := negPartPrimitive_deriv_lipschitz.dist_le_mul (w z) 0
    rw [dist_eq_norm, dist_eq_norm, negPartPrimitive_deriv_zero, sub_zero, sub_zero,
      NNReal.coe_one, one_mul] at hlip
    exact hlip
  obtain ⟨φ, hφ_cd, hφ_supp, hdiff_mem, hg_tendsto⟩ :
      ∃ φ : ℕ → P → ℝ, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, HasCompactSupport (φ k)) ∧
        (∃ hdiff : ∀ k, MemLp (fun z => lam * φ k z - langevinDensityGen U γ (φ k) z) 2 μ,
          Tendsto (fun k => (hdiff k).toLp _) atTop (𝓝 f)) := by
      have hch (k : ℕ) := dense_range_sub_langevinDensityGen U hU hZ hK γ hγ lam hlam f
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      let φ_s (k : ℕ) := Classical.choose (hch k)
      let hφ_s (k : ℕ) := (Classical.choose_spec (hch k)).1
      let hsupp_s (k : ℕ) := (Classical.choose_spec (hch k)).2.1
      let hd_s (k : ℕ) := (Classical.choose_spec (hch k)).2.2.choose
      have hten : Tendsto (fun k => (hd_s k).toLp _) atTop (𝓝 f) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq_norm]
        have hlt := (Classical.choose_spec (hch k)).2.2.choose_spec
        have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        exact hlt.trans (hle.trans_lt hN)
      exact ⟨φ_s, hφ_s, hsupp_s, hd_s, hten⟩
  have hu_mem (k : ℕ) : MemLp (φ k) 2 μ :=
    (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
      ((hφ_cd k).of_le (by norm_num)) (hφ_supp k)).1
  have hu_tendsto : Tendsto (fun k => (hu_mem k).toLp (φ k)) atTop (𝓝 u) := by
    have h1 := R.continuous.continuousAt.tendsto.comp hg_tendsto
    refine h1.congr fun k => ?_
    exact langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam
      (hφ_cd k) (hφ_supp k) (hdiff_mem k) (hu_mem k)
  have hdFu_mem : MemLp (fun z => dF ((u : P → ℝ) z)) 2 μ := hdF_mem (Lp.memLp u)
  have hdF_tendsto : Tendsto (fun k => (hdF_mem (hu_mem k)).toLp (fun z => dF (φ k z)))
      atTop (𝓝 (hdFu_mem.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hunorm : Tendsto (fun k => ‖(hu_mem k).toLp (φ k) - u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hunorm
    have hsq : ‖(hdF_mem (hu_mem k)).toLp _ - hdFu_mem.toLp _‖ ^ 2 ≤
        ‖(hu_mem k).toLp (φ k) - u‖ ^ 2 := by
      have hsub1 : (hdF_mem (hu_mem k)).toLp _ - hdFu_mem.toLp _ =
          ((hdF_mem (hu_mem k)).sub hdFu_mem).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub ((hdF_mem (hu_mem k)).toLp _) (hdFu_mem.toLp _),
          (hdF_mem (hu_mem k)).coeFn_toLp, hdFu_mem.coeFn_toLp,
          ((hdF_mem (hu_mem k)).sub hdFu_mem).coeFn_toLp] with z h0 h1 h2 h3
        rw [h0, Pi.sub_apply, h1, h2, h3, Pi.sub_apply]
      have hsub2 : (hu_mem k).toLp (φ k) - u =
          ((hu_mem k).sub (Lp.memLp u)).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub ((hu_mem k).toLp (φ k)) u, (hu_mem k).coeFn_toLp,
          ((hu_mem k).sub (Lp.memLp u)).coeFn_toLp] with z h0 h1 h3
        rw [h0, Pi.sub_apply, h1, h3, Pi.sub_apply]
      rw [hsub1, hsub2, norm_toLp_sq_eq_integral_sq_gen, norm_toLp_sq_eq_integral_sq_gen]
      refine integral_mono (((hdF_mem (hu_mem k)).sub hdFu_mem).integrable_sq)
        (((hu_mem k).sub (Lp.memLp u)).integrable_sq) fun z => ?_
      have hlip := negPartPrimitive_deriv_lipschitz.dist_le_mul (φ k z) ((u : P → ℝ) z)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      exact sq_le_sq.mpr hlip
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hineq (k : ℕ) :
      lam * inner ℝ ((hu_mem k).toLp (φ k)) ((hdF_mem (hu_mem k)).toLp _) ≤
        inner ℝ ((hdiff_mem k).toLp _) ((hdF_mem (hu_mem k)).toLp _) := by
    rw [inner_toLp_eq_integral_mul (hu_mem k) (hdF_mem (hu_mem k)),
      inner_toLp_eq_integral_mul (hdiff_mem k) (hdF_mem (hu_mem k))]
    obtain ⟨hi_AdF, hi_ddF, hibp⟩ := integral_langevinDensityGen_mul_deriv_comp U hU hZ γ
      ((hφ_cd k).of_le (by norm_num)) (hφ_supp k) (negPartPrimitive_contDiff.of_le (by norm_num))
    have hi_lam : Integrable (fun z => (lam * φ k z) * dF (φ k z)) μ :=
      ((hu_mem k).const_mul lam).integrable_mul (hdF_mem (hu_mem k))
    have hsplit : (∫ z, (lam * φ k z - langevinDensityGen U γ (φ k) z) * dF (φ k z) ∂μ) =
        lam * (∫ z, φ k z * dF (φ k z) ∂μ) - ∫ z, langevinDensityGen U γ (φ k) z * dF (φ k z) ∂μ := by
      dsimp only [dF]
      rw [← integral_const_mul, ← integral_sub (by simpa only [mul_assoc] using hi_lam) hi_AdF]
      refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    have hdiss_nn : 0 ≤ -∫ z, langevinDensityGen U γ (φ k) z * dF (φ k z) ∂μ := by
      dsimp only [dF]
      rw [hibp, ← neg_mul, neg_neg]
      exact mul_nonneg hγ (integral_nonneg fun z =>
        mul_nonneg (negPartPrimitive_second_deriv_nonneg (φ k z)) (sq_nonneg _))
    linarith [hsplit, hdiss_nn]
  have hlhs_t : Tendsto (fun k => lam * inner ℝ ((hu_mem k).toLp (φ k)) ((hdF_mem (hu_mem k)).toLp _))
      atTop (𝓝 (lam * inner ℝ u (hdFu_mem.toLp _))) :=
    (hu_tendsto.inner hdF_tendsto).const_mul lam
  have hrhs_t : Tendsto (fun k => inner ℝ ((hdiff_mem k).toLp _) ((hdF_mem (hu_mem k)).toLp _))
      atTop (𝓝 (inner ℝ f (hdFu_mem.toLp _))) :=
    hg_tendsto.inner hdF_tendsto
  have hlim_le := le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hineq)
  have hf_dF_nonpos : inner ℝ f (hdFu_mem.toLp _) ≤ 0 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hf, hdFu_mem.coeFn_toLp] with z hfz hdz
    dsimp only [Pi.zero_apply] at hfz
    rw [hdz, RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonpos_of_nonneg (negPartPrimitive_deriv_nonpos _) hfz
  have hlam_u_nonpos : lam * ∫ z, (u : P → ℝ) z * dF ((u : P → ℝ) z) ∂μ ≤ 0 := by
    have hinner : inner ℝ u (hdFu_mem.toLp _) = ∫ z, (u : P → ℝ) z * dF ((u : P → ℝ) z) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdFu_mem.coeFn_toLp] with z hdz
      rw [hdz, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner]
    exact hlim_le.trans hf_dF_nonpos
  have hint_zero : ∫ z, (u : P → ℝ) z * dF ((u : P → ℝ) z) ∂μ = 0 := by
    have hnn : 0 ≤ ∫ z, (u : P → ℝ) z * dF ((u : P → ℝ) z) ∂μ :=
      integral_nonneg fun z => negPartPrimitive_mul_deriv_nonneg ((u : P → ℝ) z)
    nlinarith
  have hae_zero : (fun z => (u : P → ℝ) z * dF ((u : P → ℝ) z)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z => negPartPrimitive_mul_deriv_nonneg ((u : P → ℝ) z))
      ((Lp.memLp u).integrable_mul hdFu_mem)).mp hint_zero
  filter_upwards [hae_zero] with z hz
  by_contra hneg
  rw [not_le] at hneg
  have hpos := negPartPrimitive_mul_deriv_pos_of_neg hneg
  exact hpos.ne' hz

theorem integral_smul_langevinDensityResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, ((lam • langevinDensityResolvent U hU hZ hK γ hγ lam hlam f : Lp ℝ 2 _) : P → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  have hinner_eq (g : Lp ℝ 2 μ) : inner ℝ g one_L2 = ∫ z, (g : P → ℝ) z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, one_mul]
  change ∫ z, ((lam • R f : Lp ℝ 2 μ) : P → ℝ) z ∂μ = ∫ z, (f : P → ℝ) z ∂μ
  rw [← hinner_eq (lam • R f), ← hinner_eq f]
  let L1 : Lp ℝ 2 μ →L[ℝ] ℝ := (innerSL ℝ one_L2).comp (lam • R)
  let L2 : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ one_L2
  have hL12 : L1 = L2 := by
    refine ContinuousLinearMap.ext_on ((densityCoreSubmodule_dense U hU hZ hK γ hγ lam hlam).mono
      Submodule.subset_span) fun g hg => ?_
    rcases hg with ⟨φ, hφ, hφ_supp, hdiff, rfl⟩
    have hφ_mem := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam
      (hφ.of_le (by norm_num)) hφ_supp).1
    dsimp only [L1, L2, ContinuousLinearMap.comp_apply]
    rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    rw [hinner_eq, hinner_eq, smul_apply]
    have hsmul_eq : (lam • R (hdiff.toLp _)) = (hφ_mem.const_mul lam).toLp (fun z => lam * φ z) := by
      rw [langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hφ hφ_supp hdiff hφ_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul lam (hφ_mem.toLp φ), hφ_mem.coeFn_toLp,
        (hφ_mem.const_mul lam).coeFn_toLp] with z h0 h1 h2
      rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2]
    rw [hsmul_eq]
    obtain ⟨hi_La, hLa0⟩ := integrable_and_integral_langevinTransportOp_eq_zero U hU hZ
      (hφ.of_le (by norm_num)) hφ_supp
    obtain ⟨hi_Ls, hLs0⟩ := integrable_and_integral_langevinOUOp_eq_zero U hU hZ
      (hφ.of_le (by norm_num)) hφ_supp
    have hi_A : Integrable (langevinDensityGen U γ φ) μ := by
      refine (hi_La.neg.add (hi_Ls.const_mul γ)).congr (Eventually.of_forall fun z => rfl)
    have hA0 : (∫ z, langevinDensityGen U γ φ z ∂μ) = 0 := by
      have hsub : (∫ z, langevinDensityGen U γ φ z ∂μ) =
          -(∫ z, langevinTransportOp U φ z ∂μ) + γ * ∫ z, langevinOUOp φ z ∂μ := by
        calc
          (∫ z, langevinDensityGen U γ φ z ∂μ)
            = ∫ z, (-langevinTransportOp U φ z + γ * langevinOUOp φ z) ∂μ := rfl
          _ = (∫ z, -langevinTransportOp U φ z ∂μ) + (∫ z, γ * langevinOUOp φ z ∂μ) :=
              integral_add hi_La.neg (hi_Ls.const_mul γ)
          _ = -(∫ z, langevinTransportOp U φ z ∂μ) + γ * ∫ z, langevinOUOp φ z ∂μ := by
              rw [integral_neg, integral_const_mul]
      rw [hsub, hLa0, hLs0, neg_zero, mul_zero, zero_add]
    have hcongr1 : (∫ z, ((hφ_mem.const_mul lam).toLp (fun z => lam * φ z) : P → ℝ) z ∂μ) =
        ∫ z, lam * φ z ∂μ :=
      integral_congr_ae (hφ_mem.const_mul lam).coeFn_toLp
    have hcongr2 : (∫ z, (hdiff.toLp _ : P → ℝ) z ∂μ) =
        ∫ z, (lam * φ z - langevinDensityGen U γ φ z) ∂μ :=
      integral_congr_ae hdiff.coeFn_toLp
    rw [hcongr1, hcongr2, integral_sub ((hφ_mem.integrable one_le_two).const_mul lam) hi_A,
      hA0, sub_zero]
  have hf_eq := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] ℝ => T f) hL12
  dsimp only [L1, L2, ContinuousLinearMap.comp_apply] at hf_eq
  rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_comm] at hf_eq
  conv_rhs at hf_eq => rw [real_inner_comm]
  exact hf_eq

theorem integral_smul_langevinObservableResolvent
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, ((lam • langevinObservableResolvent U hU hZ hK γ hγ lam hlam f : Lp ℝ 2 _) : P → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  have hflip_one : velFlipCLM U hZ one_L2 = one_L2 := by
    simpa only [one_L2] using velFlipCLM_toLp U hZ hone hone
  have hinner_eq (g : Lp ℝ 2 μ) : inner ℝ g one_L2 = ∫ z, (g : P → ℝ) z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, one_mul]
  change ∫ z, ((lam • langevinObservableResolvent U hU hZ hK γ hγ lam hlam f : Lp ℝ 2 μ) : P → ℝ) z ∂μ =
    ∫ z, (f : P → ℝ) z ∂μ
  rw [← hinner_eq, ← hinner_eq f]
  dsimp only [langevinObservableResolvent, ContinuousLinearMap.comp_apply]
  rw [inner_smul_left, inner_velFlipCLM, hflip_one, ← inner_smul_left, hinner_eq,
    integral_smul_langevinDensityResolvent, ← hinner_eq, inner_velFlipCLM, hflip_one]

theorem smul_langevinDensityResolvent_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    lam • langevinDensityResolvent U hU hZ hK γ hγ lam hlam
      ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  refine ext_inner_left ℝ fun g => ?_
  have hinner_eq (w : Lp ℝ 2 μ) : inner ℝ w one_L2 = ∫ z, (w : P → ℝ) z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, one_mul]
  rw [inner_smul_right, real_inner_comm, inner_langevinDensityResolvent, real_inner_comm,
    ← real_inner_smul_left, hinner_eq, integral_smul_langevinObservableResolvent, ← hinner_eq,
    real_inner_comm]

theorem smul_langevinObservableResolvent_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    lam • langevinObservableResolvent U hU hZ hK γ hγ lam hlam
      ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  have hflip_one : velFlipCLM U hZ one_L2 = one_L2 := by
    simpa only [one_L2] using velFlipCLM_toLp U hZ hone hone
  dsimp only [langevinObservableResolvent, ContinuousLinearMap.comp_apply]
  change lam • velFlipCLM U hZ (langevinDensityResolvent U hU hZ hK γ hγ lam hlam (velFlipCLM U hZ one_L2)) =
    one_L2
  rw [hflip_one, ← map_smul, smul_langevinDensityResolvent_one, hflip_one]

private lemma integral_abs_le_of_pos_mass_preserving
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hpos : ∀ {g : Lp ℝ 2 μ}, (0 ≤ᵐ[μ] (g : P → ℝ)) → 0 ≤ᵐ[μ] (T g : P → ℝ))
    (hmass : ∀ g : Lp ℝ 2 μ, (∫ z, (T g : P → ℝ) z ∂μ) = ∫ z, (g : P → ℝ) z ∂μ)
    (f : Lp ℝ 2 μ) :
    (∫ z, |(T f : P → ℝ) z| ∂μ) ≤ ∫ z, |(f : P → ℝ) z| ∂μ := by
  have habs_mem : MemLp (fun z => |(f : P → ℝ) z|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm
  let fabs := habs_mem.toLp (fun z => |(f : P → ℝ) z|)
  have hpos1 : 0 ≤ᵐ[μ] ((fabs - f : Lp ℝ 2 μ) : P → ℝ) := by
    filter_upwards [Lp.coeFn_sub fabs f, habs_mem.coeFn_toLp] with z h0 h1
    dsimp only [Pi.zero_apply]
    rw [h0, Pi.sub_apply, h1, sub_nonneg]
    exact le_abs_self _
  have hpos2 : 0 ≤ᵐ[μ] ((fabs + f : Lp ℝ 2 μ) : P → ℝ) := by
    filter_upwards [Lp.coeFn_add fabs f, habs_mem.coeFn_toLp] with z h0 h1
    dsimp only [Pi.zero_apply]
    rw [h0, Pi.add_apply, h1]
    linarith [neg_le_abs ((f : P → ℝ) z)]
  have hnn1 := hpos hpos1
  have hnn2 := hpos hpos2
  have hae_le : (fun z => |(T f : P → ℝ) z|) ≤ᵐ[μ] (T fabs : P → ℝ) := by
    filter_upwards [hnn1, hnn2, Lp.coeFn_sub (T fabs) (T f), Lp.coeFn_add (T fabs) (T f)]
      with z h1 h2 hsub hadd
    dsimp only [Pi.zero_apply] at h1 h2
    rw [map_sub] at h1
    rw [map_add] at h2
    have h1' : (T f : P → ℝ) z ≤ (T fabs : P → ℝ) z := by
      rw [hsub, Pi.sub_apply, sub_nonneg] at h1
      exact h1
    have h2' : -(T fabs : P → ℝ) z ≤ (T f : P → ℝ) z := by
      rw [hadd, Pi.add_apply] at h2
      linarith
    exact abs_le.mpr ⟨h2', h1'⟩
  calc
    (∫ z, |(T f : P → ℝ) z| ∂μ)
      ≤ ∫ z, (T fabs : P → ℝ) z ∂μ :=
        integral_mono_ae ((Lp.memLp (T f)).integrable one_le_two).abs
          ((Lp.memLp (T fabs)).integrable one_le_two) hae_le
    _ = ∫ z, (fabs : P → ℝ) z ∂μ := hmass fabs
    _ = ∫ z, |(f : P → ℝ) z| ∂μ := integral_congr_ae habs_mem.coeFn_toLp

theorem integral_abs_smul_langevinDensityResolvent_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, |((lam • langevinDensityResolvent U hU hZ hK γ hγ lam hlam f : Lp ℝ 2 _) : P → ℝ) z|
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) ≤
      ∫ z, |(f : P → ℝ) z| ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  refine integral_abs_le_of_pos_mass_preserving
    (lam • langevinDensityResolvent U hU hZ hK γ hγ lam hlam) ?_ ?_ f
  · intro g hg
    filter_upwards [Lp.coeFn_smul lam (langevinDensityResolvent U hU hZ hK γ hγ lam hlam g),
      langevinDensityResolvent_nonneg U hU hZ hK γ hγ lam hlam hg] with z hz1 hz2
    rw [smul_apply, hz1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hlam.le hz2
  · intro g
    exact integral_smul_langevinDensityResolvent U hU hZ hK γ hγ lam hlam g

/-! ### Section 1E: Velocity-gradient resolvent `∇_v R_λ : L²(μ) →L[ℝ] L²(μ; V)` (for `γ > 0`) -/

private lemma inner_phaseVelGrad' {φ : P → ℝ} {z : P} (hφ : DifferentiableAt ℝ φ z) (w : V) :
    ⟪phaseVelGrad φ z, w⟫ = fderiv ℝ φ z (0, w) := by
  have hs : HasFDerivAt (fun v : V => φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ V V)) z.2 :=
    hφ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  rw [phaseVelGrad, inner_gradient_left, hs.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma langevinDensityGen_velGrad_unique
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam)
    {φ₁ φ₂ : P → ℝ} (hφ₁ : ContDiff ℝ 2 φ₁) (hsupp₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 2 φ₂) (hsupp₂ : HasCompactSupport φ₂)
    (hg₁ : MemLp (fun z => lam * φ₁ z - langevinDensityGen U γ φ₁ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg₂ : MemLp (fun z => lam * φ₂ z - langevinDensityGen U γ φ₂ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (heq : hg₁.toLp _ = hg₂.toLp _)
    (hv₁ : MemLp (phaseVelGrad φ₁) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hv₂ : MemLp (phaseVelGrad φ₂) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    hv₁.toLp (phaseVelGrad φ₁) = hv₂.toLp (phaseVelGrad φ₂) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let δ := fun z => φ₁ z - φ₂ z
  have hδ_cd : ContDiff ℝ 2 δ := hφ₁.sub hφ₂
  have hδ_supp : HasCompactSupport δ := hsupp₁.sub hsupp₂
  obtain ⟨hδ_mem, _hAδ_mem, _⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam hδ_cd hδ_supp
  obtain ⟨hδ_A, hgrad_sq_int, hibp⟩ :=
    integral_mul_langevinDensityGen_self U hU hZ γ hδ_cd hδ_supp
  have hae_δ : δ =ᵐ[μ] 0 := by
    have hf1 := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam hφ₁ hsupp₁).1
    have hf2 := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam hφ₂ hsupp₂).1
    have hu := langevinDensityGen_core_unique U hU hZ γ hγ.le lam hlam hφ₁ hsupp₁ hφ₂ hsupp₂ hg₁ hg₂ heq hf1 hf2
    filter_upwards [hf1.coeFn_toLp, hf2.coeFn_toLp] with z hz1 hz2
    have hdiff : ((hf1.toLp φ₁ : P → ℝ) z) = ((hf2.toLp φ₂ : P → ℝ) z) := by rw [hu]
    rw [hz1, hz2] at hdiff
    exact sub_eq_zero.mpr hdiff
  have hint_prod0 : ∫ z, δ z * langevinDensityGen U γ δ z ∂μ = 0 := by
    rw [← integral_zero (α := P) (G := ℝ) (μ := μ)]
    refine integral_congr_ae ?_
    filter_upwards [hae_δ] with z hz
    rw [hz, Pi.zero_apply, zero_mul]
  rw [hint_prod0] at hibp
  have hgrad0 : ∫ z, ‖phaseVelGrad δ z‖ ^ 2 ∂μ = 0 := by
    nlinarith [integral_nonneg (μ := μ) fun z => sq_nonneg ‖phaseVelGrad δ z‖]
  have hae_grad0 : (fun z => ‖phaseVelGrad δ z‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _) hgrad_sq_int).mp hgrad0
  have hgrad_sub (z : P) : phaseVelGrad δ z = phaseVelGrad φ₁ z - phaseVelGrad φ₂ z := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_sub_left, inner_phaseVelGrad' (hδ_cd.differentiable (by norm_num) z) w,
      inner_phaseVelGrad' (hφ₁.differentiable (by norm_num) z) w,
      inner_phaseVelGrad' (hφ₂.differentiable (by norm_num) z) w]
    change fderiv ℝ (fun q => φ₁ q - φ₂ q) z (0, w) = _
    rw [fderiv_fun_sub (hφ₁.differentiable (by norm_num) z) (hφ₂.differentiable (by norm_num) z), sub_apply]
  refine Lp.ext ?_
  filter_upwards [hv₁.coeFn_toLp, hv₂.coeFn_toLp, hae_grad0] with z hz1 hz2 hzg
  rw [hz1, hz2]
  have hn0 : ‖phaseVelGrad δ z‖ = 0 := sq_eq_zero_iff.mp hzg
  rw [norm_eq_zero, hgrad_sub z, sub_eq_zero] at hn0
  exact hn0

private lemma langevinDensityGen_velGrad_norm_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hv_mem : MemLp (phaseVelGrad φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg_mem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    ‖hv_mem.toLp (phaseVelGrad φ)‖ ≤ (2 * Real.sqrt (γ * lam))⁻¹ * ‖hg_mem.toLp _‖ := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  obtain ⟨hφ_mem, _hA_mem, _⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam hφ hsupp
  obtain ⟨hi_self, _hi_grad, hibp⟩ :=
    integral_mul_langevinDensityGen_self U hU hZ γ hφ hsupp
  have hinner_eq : ∫ z, φ z * (lam * φ z - langevinDensityGen U γ φ z) ∂μ =
      lam * ‖hφ_mem.toLp φ‖ ^ 2 + γ * ‖hv_mem.toLp (phaseVelGrad φ)‖ ^ 2 := by
    have hsplit : (∫ z, φ z * (lam * φ z - langevinDensityGen U γ φ z) ∂μ) =
        lam * (∫ z, φ z ^ 2 ∂μ) - ∫ z, φ z * langevinDensityGen U γ φ z ∂μ := by
      rw [← integral_const_mul, ← integral_sub (hφ_mem.integrable_sq.const_mul lam) hi_self]
      refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsplit, norm_toLp_sq_eq_integral_sq_gen hφ_mem, norm_toLp_V_sq_eq_integral_sq hv_mem, hibp]
    ring
  have hcs : ∫ z, φ z * (lam * φ z - langevinDensityGen U γ φ z) ∂μ ≤
      ‖hφ_mem.toLp φ‖ * ‖hg_mem.toLp _‖ := by
    rw [← inner_toLp_eq_integral_mul hφ_mem hg_mem]
    exact real_inner_le_norm _ _
  have hquad : 4 * lam * γ * ‖hv_mem.toLp (phaseVelGrad φ)‖ ^ 2 ≤ ‖hg_mem.toLp _‖ ^ 2 := by
    have hsq := sq_nonneg (2 * lam * ‖hφ_mem.toLp φ‖ - ‖hg_mem.toLp _‖)
    nlinarith [hinner_eq, hcs]
  have hden_pos : 0 < 2 * Real.sqrt (γ * lam) := by positivity
  have hbound_sq : ‖hv_mem.toLp (phaseVelGrad φ)‖ ^ 2 ≤
      ((2 * Real.sqrt (γ * lam))⁻¹ * ‖hg_mem.toLp _‖) ^ 2 := by
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (mul_pos hγ hlam).le]
    have h4 : (2 ^ 2 * (γ * lam))⁻¹ * ‖hg_mem.toLp _‖ ^ 2 = ‖hg_mem.toLp _‖ ^ 2 / (4 * lam * γ) := by
      ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith [hquad]
  exact le_of_sq_le_sq hbound_sq (mul_nonneg (inv_nonneg.mpr hden_pos.le) (norm_nonneg _))

private lemma memLp_phaseVelGrad_of_compact
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ψ : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    MemLp (phaseVelGrad ψ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have hcont : Continuous (phaseVelGrad ψ) := by
    have heq : phaseVelGrad ψ = fun z : P =>
        (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ V V)) := by
      funext z
      apply ext_inner_right ℝ
      intro w
      rw [inner_phaseVelGrad' (hψ.differentiable (by norm_num) z) w,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
      rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ V P ℝ).flip (ContinuousLinearMap.inr ℝ V V)).continuous.comp
        (hψ.continuous_fderiv (by norm_num)))
  have hsupp_v : HasCompactSupport (phaseVelGrad ψ) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz => by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hzd : phaseVelGrad ψ z = 0 := by
        refine ext_inner_right ℝ fun w => ?_
        rw [inner_zero_left, inner_phaseVelGrad' (hψ.differentiable (by norm_num) z) w,
          hev.fderiv_eq, fderiv_const_apply, zero_apply]
      exact hz hzd
  obtain ⟨B, hB⟩ := hsupp_v.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine (memLp_const B).mono hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (phaseVelGrad ψ)
  · exact (hB z hz).trans (le_abs_self B)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact abs_nonneg B

private noncomputable def langevinDensityResolventVelGradCore
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam) :
    densityCoreSubmodule U hU hZ γ lam →L[ℝ]
      Lp V 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  classical
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let S := densityCoreSubmodule U hU hZ γ lam
  have htoLp (y : S) : ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ, y.1 = hmem.toLp _ := by
    rcases y.2 with ⟨φ, hφ, hφ_supp, hmem, hy⟩
    exact ⟨φ, hφ, hφ_supp, hmem, hy⟩
  let φ_fn : S → P → ℝ := fun y => Classical.choose (htoLp y)
  have hφ_cd (y : S) : ContDiff ℝ ∞ (φ_fn y) := (Classical.choose_spec (htoLp y)).1
  have hφ_supp (y : S) : HasCompactSupport (φ_fn y) := (Classical.choose_spec (htoLp y)).2.1
  have hφ_hg (y : S) : MemLp (fun z => lam * φ_fn y z - langevinDensityGen U γ (φ_fn y) z) 2 μ :=
    (Classical.choose_spec (htoLp y)).2.2.choose
  have hy_eq (y : S) : y.1 = (hφ_hg y).toLp _ := (Classical.choose_spec (htoLp y)).2.2.choose_spec
  have hv_mem (y : S) : MemLp (phaseVelGrad (φ_fn y)) 2 μ :=
    memLp_phaseVelGrad_of_compact U hZ ((hφ_cd y).of_le (by norm_num)) (hφ_supp y)
  let map_fn : S → Lp V 2 μ := fun y => (hv_mem y).toLp (phaseVelGrad (φ_fn y))
  have huniq {y : S} {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
      (hgψ : MemLp (fun z => lam * ψ z - langevinDensityGen U γ ψ z) 2 μ) (hyψ : y.1 = hgψ.toLp _)
      (hψ_v : MemLp (phaseVelGrad ψ) 2 μ) : map_fn y = hψ_v.toLp (phaseVelGrad ψ) :=
    langevinDensityGen_velGrad_unique U hU hZ hγ lam hlam
      ((hφ_cd y).of_le (by norm_num)) (hφ_supp y) (hψ.of_le (by norm_num)) hψ_supp
      (hφ_hg y) hgψ ((hy_eq y).symm.trans hyψ) (hv_mem y) hψ_v
  refine LinearMap.mkContinuous
    { toFun := map_fn
      map_add' := fun y₁ y₂ => by
        let φ₁ := φ_fn y₁
        let φ₂ := φ_fn y₂
        let φ₁₂ : P → ℝ := fun z => φ₁ z + φ₂ z
        have h12_cd : ContDiff ℝ ∞ φ₁₂ := (hφ_cd y₁).add (hφ_cd y₂)
        have h12_supp : HasCompactSupport φ₁₂ := (hφ_supp y₁).add (hφ_supp y₂)
        obtain ⟨h12_mem, hA12_mem, _⟩ :=
          memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam
            (h12_cd.of_le (by norm_num)) h12_supp
        have hg12_mem : MemLp (fun z => lam * φ₁₂ z - langevinDensityGen U γ φ₁₂ z) 2 μ :=
          (h12_mem.const_mul lam).sub hA12_mem
        have hv12_mem : MemLp (phaseVelGrad φ₁₂) 2 μ :=
          memLp_phaseVelGrad_of_compact U hZ (h12_cd.of_le (by norm_num)) h12_supp
        have hy12 : (y₁ + y₂).1 = hg12_mem.toLp _ := by
          rw [Submodule.coe_add, hy_eq y₁, hy_eq y₂]
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_add ((hφ_hg y₁).toLp _) ((hφ_hg y₂).toLp _),
            (hφ_hg y₁).coeFn_toLp, (hφ_hg y₂).coeFn_toLp, hg12_mem.coeFn_toLp] with z h0 h1 h2 h3
          rw [h0, Pi.add_apply, h1, h2, h3]
          dsimp only [φ₁₂, φ₁, φ₂]
          rw [langevinDensityGen_add' U γ ((hφ_cd y₁).of_le (m := 2) (by simp))
            ((hφ_cd y₂).of_le (m := 2) (by simp)) z]
          ring
        have hsum_lp : hv12_mem.toLp (phaseVelGrad φ₁₂) = map_fn y₁ + map_fn y₂ := by
          refine Lp.ext ?_
          filter_upwards [hv12_mem.coeFn_toLp, Lp.coeFn_add (map_fn y₁) (map_fn y₂),
            (hv_mem y₁).coeFn_toLp, (hv_mem y₂).coeFn_toLp] with z h0 h1 h2 h3
          rw [h0, h1, Pi.add_apply, h2, h3]
          refine ext_inner_right ℝ fun w => ?_
          rw [inner_add_left,
            inner_phaseVelGrad' (h12_cd.differentiable (by simp) z) w,
            inner_phaseVelGrad' ((hφ_cd y₁).differentiable (by simp) z) w,
            inner_phaseVelGrad' ((hφ_cd y₂).differentiable (by simp) z) w]
          change fderiv ℝ (fun q => φ₁ q + φ₂ q) z (0, w) = _
          rw [fderiv_fun_add ((hφ_cd y₁).differentiable (by simp) z)
            ((hφ_cd y₂).differentiable (by simp) z), add_apply]
        exact (huniq h12_cd h12_supp hg12_mem hy12 hv12_mem).trans hsum_lp
      map_smul' := fun c y => by
        let φ := φ_fn y
        let cφ : P → ℝ := fun z => c * φ z
        have hc_cd : ContDiff ℝ ∞ cφ := contDiff_const.mul (hφ_cd y)
        have hc_supp : HasCompactSupport cφ := (hφ_supp y).comp_left (mul_zero c)
        obtain ⟨hc_mem, hAc_mem, _⟩ :=
          memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ.le lam hlam
            (hc_cd.of_le (by norm_num)) hc_supp
        have hgc_mem : MemLp (fun z => lam * cφ z - langevinDensityGen U γ cφ z) 2 μ :=
          (hc_mem.const_mul lam).sub hAc_mem
        have hvc_mem : MemLp (phaseVelGrad cφ) 2 μ :=
          memLp_phaseVelGrad_of_compact U hZ (hc_cd.of_le (by norm_num)) hc_supp
        have hyc : (c • y).1 = hgc_mem.toLp _ := by
          rw [Submodule.coe_smul, hy_eq y]
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_smul c ((hφ_hg y).toLp _), (hφ_hg y).coeFn_toLp,
            hgc_mem.coeFn_toLp] with z h0 h1 h2
          rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2]
          dsimp only [cφ, φ]
          rw [langevinDensityGen_smul' U γ c ((hφ_cd y).of_le (m := 2) (by simp)) z]
          ring
        have hsmul_lp : hvc_mem.toLp (phaseVelGrad cφ) = c • map_fn y := by
          refine Lp.ext ?_
          filter_upwards [hvc_mem.coeFn_toLp, Lp.coeFn_smul c (map_fn y),
            (hv_mem y).coeFn_toLp] with z h0 h1 h2
          rw [h0, h1, Pi.smul_apply, h2]
          refine ext_inner_right ℝ fun w => ?_
          rw [inner_smul_left, conj_trivial,
            inner_phaseVelGrad' (hc_cd.differentiable (by simp) z) w,
            inner_phaseVelGrad' ((hφ_cd y).differentiable (by simp) z) w]
          change fderiv ℝ (fun q => c * φ q) z (0, w) = _
          rw [fderiv_const_mul ((hφ_cd y).differentiable (by simp) z),
            smul_apply, smul_eq_mul]
        exact (huniq hc_cd hc_supp hgc_mem hyc hvc_mem).trans hsmul_lp }
    ((2 * Real.sqrt (γ * lam))⁻¹) fun y => by
      have hbd := langevinDensityGen_velGrad_norm_le U hU hZ hγ lam hlam
        ((hφ_cd y).of_le (by norm_num)) (hφ_supp y) (hv_mem y) (hφ_hg y)
      change ‖map_fn y‖ ≤ (2 * Real.sqrt (γ * lam))⁻¹ * ‖(y : Lp ℝ 2 μ)‖
      rwa [← hy_eq y] at hbd

private lemma langevinDensityResolventVelGradCore_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hdiff : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hv_mem : MemLp (phaseVelGrad φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinDensityResolventVelGradCore U hU hZ hγ lam hlam
      ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩ = hv_mem.toLp (phaseVelGrad φ) := by
  unfold langevinDensityResolventVelGradCore
  erw [LinearMap.mkContinuous_apply]
  let S := densityCoreSubmodule U hU hZ γ lam
  let x : S := ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩
  have htoLp : ∃ ψ : P → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∃ hmem : MemLp (fun z => lam * ψ z - langevinDensityGen U γ ψ z) 2 _, x.1 = hmem.toLp _ := by
    rcases x.2 with ⟨ψ, hψ, hψ_supp, hmem, hxy⟩
    exact ⟨ψ, hψ, hψ_supp, hmem, hxy⟩
  have hψ_hg := (Classical.choose_spec htoLp).2.2.choose
  have hψ_v : MemLp (phaseVelGrad (Classical.choose htoLp)) 2 _ :=
    memLp_phaseVelGrad_of_compact U hZ ((Classical.choose_spec htoLp).1.of_le (by norm_num))
      (Classical.choose_spec htoLp).2.1
  exact langevinDensityGen_velGrad_unique U hU hZ hγ lam hlam
    ((Classical.choose_spec htoLp).1.of_le (by norm_num)) (Classical.choose_spec htoLp).2.1
    (hφ.of_le (by norm_num)) hφ_supp hψ_hg hdiff
    (Classical.choose_spec htoLp).2.2.choose_spec.symm hψ_v hv_mem

/-- The bounded velocity-gradient resolvent `∇_v R_λ : L²(μ) →L[ℝ] L²(μ; V)` (`γ > 0`, `λ > 0`). -/
noncomputable def langevinDensityResolventVelGrad
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (_hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp V 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  (langevinDensityResolventVelGradCore U hU hZ hγ lam hlam).extend
    (densityCoreSubmodule U hU hZ γ lam).subtypeL

theorem opNorm_langevinDensityResolventVelGrad_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam) :
    ‖langevinDensityResolventVelGrad U hU hZ hK hγ lam hlam‖ ≤ (2 * Real.sqrt (γ * lam))⁻¹ := by
  let S := densityCoreSubmodule U hU hZ γ lam
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :=
    l2_subtype_dense S (densityCoreSubmodule_dense U hU hZ hK γ hγ.le lam hlam)
  have hle : ∀ x : S, ‖x‖ ≤ (1 : ℝ≥0) * ‖(S.subtypeL : S →L[ℝ] Lp ℝ 2 _) x‖ := fun x => by
    simp only [NNReal.coe_one, one_mul, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.norm_coe, le_rfl]
  have h1 := ContinuousLinearMap.opNorm_extend_le
    (langevinDensityResolventVelGradCore U hU hZ hγ lam hlam) (e := S.subtypeL) hdense hle
  have hcore : ‖langevinDensityResolventVelGradCore U hU hZ hγ lam hlam‖ ≤
      (2 * Real.sqrt (γ * lam))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rcases y with ⟨g, hg⟩
    rcases hg with ⟨φ, hφ, hφ_supp, hdiff, rfl⟩
    have hv_mem := memLp_phaseVelGrad_of_compact U hZ (hφ.of_le (by norm_num)) hφ_supp
    rw [langevinDensityResolventVelGradCore_apply U hU hZ hγ lam hlam hφ hφ_supp hdiff hv_mem]
    exact langevinDensityGen_velGrad_norm_le U hU hZ hγ lam hlam
      (hφ.of_le (by norm_num)) hφ_supp hv_mem hdiff
  exact h1.trans (by simpa only [NNReal.coe_one, one_mul] using hcore)

theorem langevinDensityResolventVelGrad_apply_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hdiff : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hv_mem : MemLp (phaseVelGrad φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinDensityResolventVelGrad U hU hZ hK hγ lam hlam (hdiff.toLp _) =
      hv_mem.toLp (phaseVelGrad φ) := by
  let S := densityCoreSubmodule U hU hZ γ lam
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :=
    l2_subtype_dense S (densityCoreSubmodule_dense U hU hZ hK γ hγ.le lam hlam)
  let x : S := ⟨hdiff.toLp _, ⟨φ, hφ, hφ_supp, hdiff, rfl⟩⟩
  change (langevinDensityResolventVelGradCore U hU hZ hγ lam hlam).extend S.subtypeL (S.subtypeL x) = _
  rw [ContinuousLinearMap.extend_eq _ hdense (l2_subtype_isUniformInducing S) x]
  exact langevinDensityResolventVelGradCore_apply U hU hZ hγ lam hlam hφ hφ_supp hdiff hv_mem

end Resolvents

section YosidaAndL2

/-! ### Section 2: Yosida approximations and the strongly continuous `L²(μ)` semigroup -/

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

noncomputable local instance {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    NormedAlgebra ℚ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  { (inferInstance : Algebra ℚ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) with
    norm_smul_le q T := by
      rw [← Rat.cast_smul_eq_qsmul ℝ q T, norm_smul, Rat.norm_cast_real] }

private lemma clm_mul_smul_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (c : ℝ) :
    T * (c • (1 : E →L[ℝ] E)) = c • T := by
  ext1 f
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self, map_smul]

private lemma exp_smul_one_clm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ) :
    NormedSpace.exp (c • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) =
      c.exp • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
  have hcont : Continuous (algebraMap ℝ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) := by
    change Continuous fun r : ℝ => r • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    exact continuous_id.smul continuous_const
  have hmap := NormedSpace.map_exp (algebraMap ℝ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) hcont c
  rw [Real.exp_eq_exp_ℝ]
  change NormedSpace.exp ((algebraMap ℝ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) c) =
    (algebraMap ℝ (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (NormedSpace.exp c)
  exact hmap.symm

private lemma exp_sub_smul_one_clm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (a b : ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    NormedSpace.exp (a • (b • T - (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))) =
      Real.exp (-a) • NormedSpace.exp ((a * b) • T) := by
  have hsplit : a • (b • T - (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) =
      (a * b) • T + (-a) • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
    ext1 f; simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self]; module
  have hcomm : Commute ((a * b) • T) ((-a) • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) := by
    change _ * _ = _ * _; ext1 f
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, map_smul]; rw [smul_comm]
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_one_clm]
  ext1 f; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self, map_smul]

private lemma exp_lam_sub_one_clm
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℕ) (t : ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    let lam : ℝ := (n : ℝ) + 1
    NormedSpace.exp (t • (lam • (lam • T - (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)))) =
      Real.exp (-t * lam) • NormedSpace.exp ((t * lam ^ 2) • T) := by
  intro lam
  have h1 : t • (lam • (lam • T - (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))) =
      (t * lam) • (lam • T - 1) := by rw [smul_smul]
  have h2 := (congrArg NormedSpace.exp h1).trans (exp_sub_smul_one_clm (μ := μ) (t * lam) lam T)
  have hsc : -(t * lam) = -t * lam := by ring
  have hexp_arg : (t * lam * lam) • T = (t * lam ^ 2) • T := by congr 1; ring
  rw [h2, hsc, hexp_arg]

private lemma opNorm_pow_clm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 0 => by
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le (T ^ n) T).trans
        (mul_le_mul_of_nonneg_right (opNorm_pow_clm_le T n) (norm_nonneg T))

private lemma opNorm_exp_clm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) : ‖NormedSpace.exp T‖ ≤ Real.exp ‖T‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hs_real : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖T‖ ^ n := by
    simpa only [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖T‖
  have hs_norm : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • T ^ n‖ := by
    refine hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (opNorm_pow_clm_le T n) (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_tsum_le_tsum_norm hs_norm).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hs_norm hs_real
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (opNorm_pow_clm_le T n) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma exp_hasSum_tsum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • T ^ k)) (NormedSpace.exp T) := by
  have hs_real : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖T‖ ^ k := by
    simpa only [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖T‖
  have hs : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹ • T ^ k) := by
    refine Summable.of_norm_bounded hs_real fun k => ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (opNorm_pow_clm_le T k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hs.hasSum

private lemma isClosed_nonneg_L2
    {μ : Measure P} [IsFiniteMeasure μ] :
    IsClosed {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] (f : P → ℝ)} := by
  let absL2 : Lp ℝ 2 μ → Lp ℝ 2 μ := fun f => (Lp.memLp f).norm.toLp (fun z => ‖(f : P → ℝ) z‖)
  have hcont : Continuous absL2 := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun {g} hfg => ?_⟩
    have hsq : ‖absL2 g - absL2 f‖ ^ 2 ≤ ‖g - f‖ ^ 2 := by
      have hg := Lp.memLp g
      have hf := Lp.memLp f
      have hsub1 : absL2 g - absL2 f = (hg.norm.sub hf.norm).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (absL2 g) (absL2 f), hg.norm.coeFn_toLp,
          hf.norm.coeFn_toLp, (hg.norm.sub hf.norm).coeFn_toLp] with z h0 h1 h2 h3
        dsimp only [absL2] at h0 ⊢
        rw [h0, Pi.sub_apply, h1, h2, h3, Pi.sub_apply]
      have hsub2 : g - f = (hg.sub hf).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub g f, (hg.sub hf).coeFn_toLp] with z h0 h1
        rw [h0, h1]
      rw [hsub1, hsub2, norm_toLp_sq_eq_integral_sq_gen, norm_toLp_sq_eq_integral_sq_gen]
      refine integral_mono (hg.norm.sub hf.norm).integrable_sq (hg.sub hf).integrable_sq fun z => ?_
      change (‖(g : P → ℝ) z‖ - ‖(f : P → ℝ) z‖) ^ 2 ≤ ((g : P → ℝ) z - (f : P → ℝ) z) ^ 2
      have hle : |‖(g : P → ℝ) z‖ - ‖(f : P → ℝ) z‖| ≤ |(g : P → ℝ) z - (f : P → ℝ) z| :=
        abs_norm_sub_norm_le ((g : P → ℝ) z) ((f : P → ℝ) z)
      exact sq_le_sq.mpr hle
    rw [dist_eq_norm] at hfg ⊢
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hfg
  have hset : {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] (f : P → ℝ)} = {f : Lp ℝ 2 μ | absL2 f = f} := by
    ext f
    constructor
    · intro hf
      refine Lp.ext ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp, hf] with z hz hnn
      dsimp only [Pi.zero_apply] at hnn
      dsimp only [absL2]
      rw [hz]
      change ‖(f : P → ℝ) z‖ = (f : P → ℝ) z
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · intro hEq
      have hae := (Lp.memLp f).norm.coeFn_toLp
      have hcoe : (absL2 f : P → ℝ) = (f : P → ℝ) := congrArg (fun u : Lp ℝ 2 μ => (u : P → ℝ)) hEq
      filter_upwards [hae] with z hz
      dsimp only [Pi.zero_apply]
      rw [← hcoe]
      dsimp only [absL2]
      rw [hz]
      exact norm_nonneg _
  rw [hset]
  exact isClosed_eq hcont continuous_id

/-- The `n`-th Yosida approximation `A_n = (n+1) ((n+1) R_{n+1} - I)` on `L²(μ)`. -/
noncomputable def yosidaGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  let lam : ℝ := (n : ℝ) + 1
  lam • (lam • langevinDensityResolvent U hU hZ hK γ hγ lam (by positivity) - 1)

/-- The `n`-th observable Yosida approximation `A_n^* = (n+1) ((n+1) R_{n+1}^* - I)` on `L²(μ)`. -/
noncomputable def yosidaObservableGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  let lam : ℝ := (n : ℝ) + 1
  lam • (lam • langevinObservableResolvent U hU hZ hK γ hγ lam (by positivity) - 1)

/-- The `n`-th Yosida semigroup `T_n(t) = exp(t A_n)` on `L²(μ)`. -/
noncomputable def yosidaSemigroup
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (t : ℝ) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  NormedSpace.exp (t • yosidaGen U hU hZ hK γ hγ n)

theorem yosidaGen_commute
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (m n : ℕ) :
    Commute (yosidaGen U hU hZ hK γ hγ m) (yosidaGen U hU hZ hK γ hγ n) := by
  change _ * _ = _ * _
  ext1 f
  dsimp only [yosidaGen]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    one_apply_eq_self, map_smul, map_sub]
  have hc := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f)
    (langevinDensityResolvent_commute U hU hZ hK γ hγ (lam := (m : ℝ) + 1) (nu := (n : ℝ) + 1)
      (by positivity) (by positivity))
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc]
  module

theorem yosidaGen_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let lam : ℝ := (n : ℝ) + 1
    yosidaGen U hU hZ hK γ hγ n f =
      lam • (lam • langevinDensityResolvent U hU hZ hK γ hγ lam (by positivity) f - f) := by
  dsimp only [yosidaGen]
  simp only [smul_apply, sub_apply, one_apply_eq_self]

theorem inner_yosidaGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    (f g : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    inner ℝ (yosidaGen U hU hZ hK γ hγ n f) g =
      inner ℝ f (yosidaObservableGen U hU hZ hK γ hγ n g) := by
  dsimp only [yosidaGen, yosidaObservableGen]
  simp only [smul_apply, sub_apply, one_apply_eq_self,
    inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left, inner_sub_right]
  rw [inner_langevinDensityResolvent]

theorem yosidaGen_apply_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hA_mem : MemLp (langevinDensityGen U γ φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ) =
      ((n : ℝ) + 1) • langevinDensityResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity)
        (hA_mem.toLp (langevinDensityGen U γ φ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  have hdiff_mem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ :=
    (hφ_mem.const_mul lam).sub hA_mem
  have hsplit : lam • hφ_mem.toLp φ = hdiff_mem.toLp _ + hA_mem.toLp (langevinDensityGen U γ φ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul lam (hφ_mem.toLp φ), hφ_mem.coeFn_toLp,
      Lp.coeFn_add (hdiff_mem.toLp _) (hA_mem.toLp (langevinDensityGen U γ φ)),
      hdiff_mem.coeFn_toLp, hA_mem.coeFn_toLp] with z h0 h1 h2 h3 h4
    rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2, Pi.add_apply, h3, h4]
    ring
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  have happ : lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ = R (hA_mem.toLp (langevinDensityGen U γ φ)) := by
    have h0 := congrArg (fun x => R x) hsplit
    rw [map_smul, map_add,
      langevinDensityResolvent_apply_core U hU hZ hK γ hγ lam hlam hφ hφ_supp hdiff_mem hφ_mem] at h0
    exact (eq_sub_of_add_eq' h0.symm).symm
  dsimp only [yosidaGen]
  simp only [smul_apply, sub_apply, one_apply_eq_self]
  change lam • (lam • R (hφ_mem.toLp φ) - hφ_mem.toLp φ) =
    lam • R (hA_mem.toLp (langevinDensityGen U γ φ))
  rw [happ]

theorem yosidaObservableGen_apply_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_mem : MemLp ψ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hL_mem : MemLp (langevinObservableGen U γ ψ) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    yosidaObservableGen U hU hZ hK γ hγ n (hψ_mem.toLp ψ) =
      ((n : ℝ) + 1) • langevinObservableResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity)
        (hL_mem.toLp (langevinObservableGen U γ ψ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  have hdiff_mem : MemLp (fun z => lam * ψ z - langevinObservableGen U γ ψ z) 2 μ :=
    (hψ_mem.const_mul lam).sub hL_mem
  have hsplit : lam • hψ_mem.toLp ψ =
      hdiff_mem.toLp _ + hL_mem.toLp (langevinObservableGen U γ ψ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul lam (hψ_mem.toLp ψ), hψ_mem.coeFn_toLp,
      Lp.coeFn_add (hdiff_mem.toLp _) (hL_mem.toLp (langevinObservableGen U γ ψ)),
      hdiff_mem.coeFn_toLp, hL_mem.coeFn_toLp] with z h0 h1 h2 h3 h4
    rw [h0, Pi.smul_apply, smul_eq_mul, h1, h2, Pi.add_apply, h3, h4]
    ring
  let R := langevinObservableResolvent U hU hZ hK γ hγ lam hlam
  have happ : lam • R (hψ_mem.toLp ψ) - hψ_mem.toLp ψ =
      R (hL_mem.toLp (langevinObservableGen U γ ψ)) := by
    have h0 := congrArg (fun x => R x) hsplit
    rw [map_smul, map_add,
      langevinObservableResolvent_apply_core U hU hZ hK γ hγ lam hlam hψ hψ_supp hdiff_mem hψ_mem] at h0
    exact (eq_sub_of_add_eq' h0.symm).symm
  dsimp only [yosidaObservableGen]
  simp only [smul_apply, sub_apply, one_apply_eq_self]
  change lam • (lam • R (hψ_mem.toLp ψ) - hψ_mem.toLp ψ) =
    lam • R (hL_mem.toLp (langevinObservableGen U γ ψ))
  rw [happ]

theorem norm_yosidaGen_core_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hA_mem : MemLp (langevinDensityGen U γ φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    ‖yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ)‖ ≤
      ‖hA_mem.toLp (langevinDensityGen U γ φ)‖ := by
  rw [yosidaGen_apply_core U hU hZ hK γ hγ n hφ hφ_supp hφ_mem hA_mem]
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [norm_smul, Real.norm_of_nonneg hlam.le]
  calc
    lam * ‖langevinDensityResolvent U hU hZ hK γ hγ lam hlam (hA_mem.toLp _)‖
      ≤ lam * (lam⁻¹ * ‖hA_mem.toLp (langevinDensityGen U γ φ)‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ lam hlam)
              (norm_nonneg _))
    _ = ‖hA_mem.toLp (langevinDensityGen U γ φ)‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

theorem tendsto_yosidaGen_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_mem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hA_mem : MemLp (langevinDensityGen U γ φ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ))
      atTop (𝓝 (hA_mem.toLp (langevinDensityGen U γ φ))) := by
  refine (tendsto_smul_langevinDensityResolvent U hU hZ hK γ hγ (hA_mem.toLp _)).congr fun n => ?_
  rw [yosidaGen_apply_core U hU hZ hK γ hγ n hφ hφ_supp hφ_mem hA_mem]

theorem tendsto_yosidaObservableGen_core
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_mem : MemLp ψ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hL_mem : MemLp (langevinObservableGen U γ ψ) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => yosidaObservableGen U hU hZ hK γ hγ n (hψ_mem.toLp ψ))
      atTop (𝓝 (hL_mem.toLp (langevinObservableGen U γ ψ))) := by
  refine (tendsto_smul_langevinObservableResolvent U hU hZ hK γ hγ (hL_mem.toLp _)).congr fun n => ?_
  rw [yosidaObservableGen_apply_core U hU hZ hK γ hγ n hψ hψ_supp hψ_mem hL_mem]

theorem yosidaSemigroup_eq_smul_exp
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (t : ℝ) :
    let lam : ℝ := (n : ℝ) + 1
    yosidaSemigroup U hU hZ hK γ hγ n t =
      Real.exp (-t * lam) •
        NormedSpace.exp ((t * lam ^ 2) •
          langevinDensityResolvent U hU hZ hK γ hγ lam (by positivity)) :=
  exp_lam_sub_one_clm n t (langevinDensityResolvent U hU hZ hK γ hγ ((n : ℝ) + 1) (by positivity))

theorem opNorm_yosidaSemigroup_le_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖yosidaSemigroup U hU hZ hK γ hγ n t‖ ≤ 1 := by
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [yosidaSemigroup_eq_smul_exp]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have harg : ‖(t * lam ^ 2) • langevinDensityResolvent U hU hZ hK γ hγ lam hlam‖ ≤ t * lam := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht (sq_nonneg lam))]
    calc
      (t * lam ^ 2) * ‖langevinDensityResolvent U hU hZ hK γ hγ lam hlam‖
        ≤ (t * lam ^ 2) * lam⁻¹ :=
          mul_le_mul_of_nonneg_left (opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ lam hlam)
            (mul_nonneg ht (sq_nonneg lam))
      _ = t * lam := by field_simp [hlam.ne']
  calc
    Real.exp (-t * lam) * ‖NormedSpace.exp ((t * lam ^ 2) •
        langevinDensityResolvent U hU hZ hK γ hγ lam hlam)‖
      ≤ Real.exp (-t * lam) * Real.exp ‖(t * lam ^ 2) •
          langevinDensityResolvent U hU hZ hK γ hγ lam hlam‖ :=
          mul_le_mul_of_nonneg_left (opNorm_exp_clm_le _) (Real.exp_pos _).le
    _ ≤ Real.exp (-t * lam) * Real.exp (t * lam) := by
          gcongr
    _ = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

theorem yosidaSemigroup_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    yosidaSemigroup U hU hZ hK γ hγ n 0 = 1 := by
  dsimp only [yosidaSemigroup]
  exact (congrArg NormedSpace.exp (zero_smul ℝ _)).trans NormedSpace.exp_zero

theorem yosidaSemigroup_add
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (s t : ℝ) :
    yosidaSemigroup U hU hZ hK γ hγ n (s + t) =
      (yosidaSemigroup U hU hZ hK γ hγ n s).comp (yosidaSemigroup U hU hZ hK γ hγ n t) := by
  dsimp only [yosidaSemigroup]
  have hadd : (s + t) • yosidaGen U hU hZ hK γ hγ n =
      s • yosidaGen U hU hZ hK γ hγ n + t • yosidaGen U hU hZ hK γ hγ n := by
    ext1 f; simp only [add_apply, smul_apply, add_smul]
  have hcomm : Commute (s • yosidaGen U hU hZ hK γ hγ n) (t • yosidaGen U hU hZ hK γ hγ n) := by
    change _ * _ = _ * _
    ext1 f
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
    rw [smul_comm]
  rw [hadd, NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def]

theorem yosidaSemigroup_commute_yosidaGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (m n : ℕ) (t : ℝ) :
    Commute (yosidaSemigroup U hU hZ hK γ hγ m t) (yosidaGen U hU hZ hK γ hγ n) := by
  dsimp only [yosidaSemigroup]
  have hc : Commute (t • yosidaGen U hU hZ hK γ hγ m) (yosidaGen U hU hZ hK γ hγ n) := by
    change _ * _ = _ * _
    ext1 f
    have hmn := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f)
      (yosidaGen_commute U hU hZ hK γ hγ m n).eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, map_smul] at hmn ⊢
    rw [hmn]
  exact hc.exp_left

theorem yosidaSemigroup_commute
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (m n : ℕ) (s t : ℝ) :
    Commute (yosidaSemigroup U hU hZ hK γ hγ m s) (yosidaSemigroup U hU hZ hK γ hγ n t) := by
  dsimp only [yosidaSemigroup]
  have hc : Commute (s • yosidaGen U hU hZ hK γ hγ m) (t • yosidaGen U hU hZ hK γ hγ n) := by
    change _ * _ = _ * _
    ext1 f
    have hmn := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f)
      (yosidaGen_commute U hU hZ hK γ hγ m n).eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, map_smul] at hmn ⊢
    rw [hmn, smul_comm]
  exact hc.exp

theorem hasDerivAt_yosidaSemigroup
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => yosidaSemigroup U hU hZ hK γ hγ n s)
      (yosidaSemigroup U hU hZ hK γ hγ n t * yosidaGen U hU hZ hK γ hγ n) t :=
  _root_.hasDerivAt_exp_smul_const (𝕂 := ℝ) (yosidaGen U hU hZ hK γ hγ n) t

theorem hasDerivAt_yosidaSemigroup_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) (t : ℝ) :
    HasDerivAt (fun s => yosidaSemigroup U hU hZ hK γ hγ n s f)
      (yosidaSemigroup U hU hZ hK γ hγ n t (yosidaGen U hU hZ hK γ hγ n f)) t := by
  have h := (hasDerivAt_yosidaSemigroup U hU hZ hK γ hγ n t).clm_apply (hasDerivAt_const t f)
  simpa only [map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    using h

private lemma continuous_yosidaSemigroup
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    Continuous (fun s => yosidaSemigroup U hU hZ hK γ hγ n s) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_yosidaSemigroup U hU hZ hK γ hγ n s).continuousAt

private lemma continuous_yosidaSemigroup_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Continuous (fun s => yosidaSemigroup U hU hZ hK γ hγ n s f) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ n f s).continuousAt

private lemma finset_sum_nonneg_L2
    {μ : Measure P} [IsFiniteMeasure μ] (u : ℕ → Lp ℝ 2 μ)
    (hu : ∀ k, 0 ≤ᵐ[μ] (u k : P → ℝ)) (s : Finset ℕ) :
    0 ≤ᵐ[μ] ((∑ k ∈ s, u k : Lp ℝ 2 μ) : P → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with z hz
      rw [hz]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (u a) (∑ k ∈ s, u k), hu a, ih] with z h0 h1 h2
      dsimp only [Pi.zero_apply] at h1 h2 ⊢
      rw [h0, Pi.add_apply]
      exact add_nonneg h1 h2

private lemma exp_nonneg_of_nonneg
    {μ : Measure P} [IsFiniteMeasure μ]
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ {g : Lp ℝ 2 μ}, (0 ≤ᵐ[μ] (g : P → ℝ)) → 0 ≤ᵐ[μ] (T g : P → ℝ))
    {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] (f : P → ℝ)) :
    0 ≤ᵐ[μ] (NormedSpace.exp T f : P → ℝ) := by
  have hpow : ∀ k : ℕ, 0 ≤ᵐ[μ] ((T ^ k) f : P → ℝ) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hf
    | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hT ih
  have hterm : ∀ k : ℕ, 0 ≤ᵐ[μ] ((((k.factorial : ℝ)⁻¹ • T ^ k) f : Lp ℝ 2 μ) : P → ℝ) := by
    intro k
    filter_upwards [Lp.coeFn_smul (k.factorial : ℝ)⁻¹ ((T ^ k) f), hpow k] with z h0 h1
    dsimp only [Pi.zero_apply] at h1 ⊢
    rw [smul_apply, h0, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) h1
  have hsum_T : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • T ^ k)) (NormedSpace.exp T) :=
    exp_hasSum_tsum T
  have hsum_f : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ • T ^ k) f)
      atTop (𝓝 (NormedSpace.exp T f)) :=
    ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f).hasSum hsum_T).tendsto_sum_nat
  exact isClosed_nonneg_L2.mem_of_tendsto hsum_f
    (Eventually.of_forall fun n => finset_sum_nonneg_L2 (fun k => ((k.factorial : ℝ)⁻¹ • T ^ k) f)
      hterm (Finset.range n))

theorem yosidaSemigroup_nonneg
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hf : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ)) :
    0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      (yosidaSemigroup U hU hZ hK γ hγ n t f : P → ℝ) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  let R := langevinDensityResolvent U hU hZ hK γ hγ lam hlam
  let A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (t * lam ^ 2) • R
  have hR_nonneg : ∀ {g : Lp ℝ 2 μ}, (0 ≤ᵐ[μ] (g : P → ℝ)) → 0 ≤ᵐ[μ] (A g : P → ℝ) := by
    intro g hg
    filter_upwards [Lp.coeFn_smul (t * lam ^ 2) (R g),
      langevinDensityResolvent_nonneg U hU hZ hK γ hγ lam hlam hg] with z h0 h1
    dsimp only [Pi.zero_apply] at h1 ⊢
    rw [smul_apply, h0, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg ht (sq_nonneg lam)) h1
  have hexpA_nonneg : 0 ≤ᵐ[μ] (NormedSpace.exp A f : P → ℝ) :=
    exp_nonneg_of_nonneg A hR_nonneg hf
  rw [yosidaSemigroup_eq_smul_exp]
  filter_upwards [Lp.coeFn_smul (Real.exp (-t * lam)) (NormedSpace.exp A f), hexpA_nonneg]
    with z h0 h1
  dsimp only [Pi.zero_apply] at h1 ⊢
  rw [smul_apply, h0, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le h1

theorem integral_yosidaSemigroup
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, (yosidaSemigroup U hU hZ hK γ hγ n t f : P → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  have hinner_eq (g : Lp ℝ 2 μ) : inner ℝ g one_L2 = ∫ z, (g : P → ℝ) z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, one_mul]
  have hAn_zero (g : Lp ℝ 2 μ) : inner ℝ (yosidaGen U hU hZ hK γ hγ n g) one_L2 = 0 := by
    dsimp only [yosidaGen]
    simp only [smul_apply, sub_apply, one_apply_eq_self,
      inner_smul_left, conj_trivial, inner_sub_left]
    rw [← real_inner_smul_left, hinner_eq (((n : ℝ) + 1) • _), hinner_eq g,
      integral_smul_langevinDensityResolvent]
    ring
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n u f) one_L2) 0 s := fun s => by
    have hd := (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ n f s).inner ℝ (hasDerivAt_const s one_L2)
    simp only [inner_zero_right, zero_add] at hd
    have hcomm := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f)
      (yosidaSemigroup_commute_yosidaGen U hU hZ hK γ hγ n n s).eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, hAn_zero] at hd
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hderiv s) (continuous_const.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_zero, yosidaSemigroup_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply] at hftc
  have heq := (sub_eq_zero.mp hftc.symm)
  rwa [hinner_eq, hinner_eq] at heq

theorem yosidaSemigroup_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) (t : ℝ) :
    yosidaSemigroup U hU hZ hK γ hγ n t ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let one_L2 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp _
  have hAn_one : yosidaGen U hU hZ hK γ hγ n one_L2 = 0 := by
    dsimp only [yosidaGen]
    simp only [smul_apply, sub_apply, one_apply_eq_self]
    rw [smul_langevinDensityResolvent_one, sub_self, smul_zero]
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u => yosidaSemigroup U hU hZ hK γ hγ n u one_L2) 0 s := fun s => by
    have hd := hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ n one_L2 s
    rwa [hAn_one, map_zero] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hderiv s) (continuous_const.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_zero, yosidaSemigroup_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply] at hftc
  exact sub_eq_zero.mp hftc.symm

theorem integral_abs_yosidaSemigroup_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, |(yosidaSemigroup U hU hZ hK γ hγ n t f : P → ℝ) z|
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) ≤
      ∫ z, |(f : P → ℝ) z| ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  integral_abs_le_of_pos_mass_preserving (yosidaSemigroup U hU hZ hK γ hγ n t)
    (fun hg => yosidaSemigroup_nonneg U hU hZ hK γ hγ n ht hg)
    (fun g => integral_yosidaSemigroup U hU hZ hK γ hγ n t g) f

private lemma duhamel_sub_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Tm Tn : ℝ → E →L[ℝ] E) (Am An : E →L[ℝ] E)
    (hTm0 : Tm 0 = 1) (hTn0 : Tn 0 = 1)
    (hTm_cont : Continuous Tm) (hTn_cont : Continuous Tn)
    (hTm_deriv : ∀ u, HasDerivAt Tm (Tm u * Am) u)
    (hTn_deriv : ∀ u, HasDerivAt Tn (Tn u * An) u)
    (hTm_bd : ∀ {u}, 0 ≤ u → ‖Tm u‖ ≤ 1) (hTn_bd : ∀ {u}, 0 ≤ u → ‖Tn u‖ ≤ 1)
    (hcomm : ∀ u, Commute (Tn u) Am)
    {t : ℝ} (ht : 0 ≤ t) (f : E) :
    ‖Tm t f - Tn t f‖ ≤ t * ‖Am f - An f‖ := by
  let H : ℝ → E := fun s => Tm (t - s) (Tn s f)
  have hderiv_apply (s : ℝ) : HasDerivAt (fun u => Tn u f) (Tn s (An f)) s := by
    have h := (hTn_deriv s).clm_apply (hasDerivAt_const s f)
    simpa only [map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      using h
  have hTm_rev (s : ℝ) : HasDerivAt (fun u => Tm (t - u)) (-(Tm (t - s) * Am)) s := by
    have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
    have hcomp := (hTm_deriv (t - s)).hasFDerivAt.comp_hasDerivAt s hsub
    change HasDerivAt (fun u => Tm (t - u)) _ s at hcomp
    convert hcomp using 1
    rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul]
  have hH_deriv (s : ℝ) : HasDerivAt H (Tm (t - s) (Tn s (An f - Am f))) s := by
    have h1 := (hTm_rev s).clm_apply (hderiv_apply s)
    have hc := congrArg (fun T : E →L[ℝ] E => T f) (hcomm s).eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc
    have hval : (-(Tm (t - s) * Am)) (Tn s f) + Tm (t - s) (Tn s (An f)) =
        Tm (t - s) (Tn s (An f - Am f)) := by
      rw [neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        map_sub, map_sub, ← hc]
      abel
    rwa [hval] at h1
  have hH_cont : Continuous fun s => Tm (t - s) (Tn s (An f - Am f)) :=
    (hTm_cont.comp (continuous_const.sub continuous_id)).clm_apply
      ((ContinuousLinearMap.apply ℝ E (An f - Am f)).continuous.comp hTn_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hH_deriv s) (hH_cont.intervalIntegrable 0 t)
  have hdiff_H : H t - H 0 = Tn t f - Tm t f := by
    dsimp only [H]
    rw [sub_self, sub_zero, hTm0, hTn0,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hbd : ∀ s ∈ Set.uIoc 0 t, ‖Tm (t - s) (Tn s (An f - Am f))‖ ≤ ‖An f - Am f‖ := by
    intro s hs
    rw [Set.uIoc_of_le ht, Set.mem_Ioc] at hs
    have h1 := ContinuousLinearMap.le_opNorm (Tm (t - s)) (Tn s (An f - Am f))
    have h2 := ContinuousLinearMap.le_opNorm (Tn s) (An f - Am f)
    have hn1 := hTm_bd (sub_nonneg.mpr hs.2)
    have hn2 := hTn_bd hs.1.le
    calc
      ‖Tm (t - s) (Tn s (An f - Am f))‖
        ≤ ‖Tm (t - s)‖ * ‖Tn s (An f - Am f)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖Tn s (An f - Am f)‖ := mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)
      _ ≤ 1 * (‖Tn s‖ * ‖An f - Am f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ ≤ 1 * (1 * ‖An f - Am f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 (norm_nonneg (An f - Am f)))
            zero_le_one
      _ = ‖An f - Am f‖ := by rw [one_mul, one_mul]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [hftc, hdiff_H, sub_zero, abs_of_nonneg ht, mul_comm] at hint_le
  rw [norm_sub_rev (Tm t f) (Tn t f), norm_sub_rev (Am f) (An f)]
  exact hint_le

theorem norm_yosidaSemigroup_sub_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    ‖yosidaSemigroup U hU hZ hK γ hγ m t f - yosidaSemigroup U hU hZ hK γ hγ n t f‖ ≤
      t * ‖yosidaGen U hU hZ hK γ hγ m f - yosidaGen U hU hZ hK γ hγ n f‖ :=
  duhamel_sub_norm_le
    (yosidaSemigroup U hU hZ hK γ hγ m)
    (yosidaSemigroup U hU hZ hK γ hγ n)
    (yosidaGen U hU hZ hK γ hγ m)
    (yosidaGen U hU hZ hK γ hγ n)
    (yosidaSemigroup_zero U hU hZ hK γ hγ m)
    (yosidaSemigroup_zero U hU hZ hK γ hγ n)
    (continuous_yosidaSemigroup U hU hZ hK γ hγ m)
    (continuous_yosidaSemigroup U hU hZ hK γ hγ n)
    (hasDerivAt_yosidaSemigroup U hU hZ hK γ hγ m)
    (hasDerivAt_yosidaSemigroup U hU hZ hK γ hγ n)
    (fun {_} hu => opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ m hu)
    (fun {_} hu => opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n hu)
    (fun u => yosidaSemigroup_commute_yosidaGen U hU hZ hK γ hγ n m u)
    ht f

theorem yosidaSemigroup_uniform_cauchy
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖yosidaSemigroup U hU hZ hK γ hγ m t f - yosidaSemigroup U hU hZ hK γ hγ n t f‖ < ε := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  obtain ⟨φ, hφ, hφ_supp, hφ_mem, hdist⟩ :=
    dense_smooth_compact_in_L2 U hU hZ f (by positivity : (0 : ℝ) < ε / 3)
  have hA_mem := (memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ 1 zero_lt_one
    (hφ.of_le (by norm_num)) hφ_supp).2.1
  have hten := tendsto_yosidaGen_core U hU hZ hK γ hγ hφ hφ_supp hφ_mem hA_mem
  have hcauchy := hten.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  let T1 : ℝ := T + 1
  have hT1_pos : 0 < T1 := by positivity
  obtain ⟨N, hN⟩ := hcauchy (ε / (3 * T1)) (by positivity)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have hcore_diff : ‖yosidaGen U hU hZ hK γ hγ m (hφ_mem.toLp φ) -
      yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ)‖ < ε / (3 * T1) := by
    rw [← dist_eq_norm]
    exact hN m hm n hn
  have hTmn : ‖yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
      yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ)‖ < ε / 3 := by
    calc
      ‖yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
          yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ)‖
        ≤ t * ‖yosidaGen U hU hZ hK γ hγ m (hφ_mem.toLp φ) -
            yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ)‖ :=
            norm_yosidaSemigroup_sub_le U hU hZ hK γ hγ m n ht.1 (hφ_mem.toLp φ)
      _ ≤ T1 * ‖yosidaGen U hU hZ hK γ hγ m (hφ_mem.toLp φ) -
            yosidaGen U hU hZ hK γ hγ n (hφ_mem.toLp φ)‖ :=
          mul_le_mul_of_nonneg_right (ht.2.trans (by linarith)) (norm_nonneg _)
      _ < T1 * (ε / (3 * T1)) := mul_lt_mul_of_pos_left hcore_diff hT1_pos
      _ = ε / 3 := by field_simp [hT1_pos.ne']
  have hm_bd : ‖yosidaSemigroup U hU hZ hK γ hγ m t (f - hφ_mem.toLp φ)‖ ≤ ‖hφ_mem.toLp φ - f‖ := by
    rw [norm_sub_rev (hφ_mem.toLp φ) f]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ m ht.1)
        (norm_nonneg _)) |>.trans (by rw [one_mul])
  have hn_bd : ‖yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ - f)‖ ≤ ‖hφ_mem.toLp φ - f‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n ht.1)
        (norm_nonneg _)) |>.trans (by rw [one_mul])
  have hsplit : yosidaSemigroup U hU hZ hK γ hγ m t f - yosidaSemigroup U hU hZ hK γ hγ n t f =
      yosidaSemigroup U hU hZ hK γ hγ m t (f - hφ_mem.toLp φ) +
      (yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
        yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ)) +
      yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ - f) := by
    simp only [map_sub]; abel
  calc
    ‖yosidaSemigroup U hU hZ hK γ hγ m t f - yosidaSemigroup U hU hZ hK γ hγ n t f‖
      ≤ ‖yosidaSemigroup U hU hZ hK γ hγ m t (f - hφ_mem.toLp φ)‖ +
          ‖yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
            yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ)‖ +
          ‖yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ - f)‖ := by
          rw [hsplit]
          linarith [norm_add_le
            (yosidaSemigroup U hU hZ hK γ hγ m t (f - hφ_mem.toLp φ) +
              (yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
                yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ)))
            (yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ - f)),
            norm_add_le
              (yosidaSemigroup U hU hZ hK γ hγ m t (f - hφ_mem.toLp φ))
              (yosidaSemigroup U hU hZ hK γ hγ m t (hφ_mem.toLp φ) -
                yosidaSemigroup U hU hZ hK γ hγ n t (hφ_mem.toLp φ))]
    _ < (ε / 3) + (ε / 3) + (ε / 3) := by linarith
    _ = ε := by ring

private lemma yosidaSemigroup_cauchySeq
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    CauchySeq (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := yosidaSemigroup_uniform_cauchy U hU hZ hK γ hγ f (le_max_right t 0) hε
  exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn (max t 0) ⟨le_max_right t 0, le_rfl⟩⟩

private lemma yosidaSemigroup_tendsto_limUnder
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f)
      atTop (𝓝 (limUnder atTop (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f))) :=
  (yosidaSemigroup_cauchySeq U hU hZ hK γ hγ t f).tendsto_limUnder

/-- The strongly continuous Markov contraction semigroup `P_t^*` on `L²(μ)` (clamped to `t ≥ 0`). -/
noncomputable def langevinDensitySemigroupL2
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  LinearMap.mkContinuous
    { toFun := fun f => limUnder atTop (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f)
      map_add' := fun f g => by
        have hf := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
        have hg := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t g
        have hfg := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t (f + g)
        have hsum : Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) (f + g))
            atTop (𝓝 (limUnder atTop (fun n => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f) +
              limUnder atTop (fun n => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) g))) := by
          simpa only [map_add] using hf.add hg
        exact tendsto_nhds_unique hfg hsum
      map_smul' := fun c f => by
        have hf := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
        have hcf := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t (c • f)
        have hsm : Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) (c • f))
            atTop (𝓝 (c • limUnder atTop (fun n => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f))) := by
          simpa only [map_smul] using hf.const_smul c
        exact tendsto_nhds_unique hcf hsm }
    1 fun f => by
      have hf := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
      have hnorm : Tendsto (fun n : ℕ => ‖yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f‖)
          atTop (𝓝 ‖limUnder atTop (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f)‖) :=
        hf.norm
      have hbd : ∀ n : ℕ, ‖yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f‖ ≤ 1 * ‖f‖ := fun n =>
        (ContinuousLinearMap.le_opNorm _ f).trans
          (mul_le_mul_of_nonneg_right
            (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n (le_max_right t 0)) (norm_nonneg f))
      exact le_of_tendsto hnorm (Eventually.of_forall hbd)

private lemma langevinDensitySemigroupL2_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    langevinDensitySemigroupL2 U hU hZ hK γ hγ t f =
      limUnder atTop (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f) := by
  unfold langevinDensitySemigroupL2
  erw [LinearMap.mkContinuous_apply]
  rfl

theorem tendsto_yosidaSemigroup_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n t f)
      atTop (𝓝 (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)) := by
  rw [langevinDensitySemigroupL2_apply]
  simpa only [max_eq_left ht] using yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f

theorem tendsto_yosidaSemigroup_uniform_Icc
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun n t => yosidaSemigroup U hU hZ hK γ hγ n t f)
      (fun t => langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := yosidaSemigroup_uniform_cauchy U hU hZ hK γ hγ f hT (by positivity : (0 : ℝ) < ε / 2)
  refine eventually_atTop.mpr ⟨N, fun n hn t ht => ?_⟩
  rw [dist_eq_norm]
  have hlim : Tendsto (fun m : ℕ => ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ t f -
      yosidaSemigroup U hU hZ hK γ hγ n t f‖) atTop
      (𝓝 ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ t f - yosidaSemigroup U hU hZ hK γ hγ n t f‖) :=
    tendsto_const_nhds
  have hlim2 : Tendsto (fun m : ℕ => ‖yosidaSemigroup U hU hZ hK γ hγ m t f -
      yosidaSemigroup U hU hZ hK γ hγ n t f‖) atTop
      (𝓝 ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ t f - yosidaSemigroup U hU hZ hK γ hγ n t f‖) :=
    ((tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ ht.1 f).sub tendsto_const_nhds).norm
  have hle : ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ t f -
      yosidaSemigroup U hU hZ hK γ hγ n t f‖ ≤ ε / 2 := by
    refine le_of_tendsto hlim2 (eventually_atTop.mpr ⟨N, fun m hm => (hN m hm n hn t ht).le⟩)
  linarith

theorem opNorm_langevinDensitySemigroupL2_le_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [langevinDensitySemigroupL2_apply]
  have hf := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
  refine le_of_tendsto hf.norm (Eventually.of_forall fun n => ?_)
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n (le_max_right t 0)) (norm_nonneg f))

theorem langevinDensitySemigroupL2_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    langevinDensitySemigroupL2 U hU hZ hK γ hγ 0 = 1 := by
  ext1 f
  have h1 := tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ le_rfl f
  have h2 : Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n 0 f) atTop (𝓝 f) := by
    simpa only [yosidaSemigroup_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      using tendsto_const_nhds (x := f)
  exact tendsto_nhds_unique h1 h2

theorem langevinDensitySemigroupL2_add
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    langevinDensitySemigroupL2 U hU hZ hK γ hγ (s + t) =
      (langevinDensitySemigroupL2 U hU hZ hK γ hγ s).comp
        (langevinDensitySemigroupL2 U hU hZ hK γ hγ t) := by
  ext1 f
  have hadd := tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ (add_nonneg hs ht) f
  have ht_lim := tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ ht f
  have hs_lim := tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ hs
    (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)
  have hcomp_lim : Tendsto (fun n : ℕ => yosidaSemigroup U hU hZ hK γ hγ n (s + t) f) atTop
      (𝓝 (langevinDensitySemigroupL2 U hU hZ hK γ hγ s
        (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub_t := tendsto_iff_norm_sub_tendsto_zero.mp ht_lim
    have hsub_s := tendsto_iff_norm_sub_tendsto_zero.mp hs_lim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [add_zero] using hsub_t.add hsub_s)
    rw [yosidaSemigroup_add, ContinuousLinearMap.comp_apply]
    have h1 := ContinuousLinearMap.le_opNorm (yosidaSemigroup U hU hZ hK γ hγ n s)
      (yosidaSemigroup U hU hZ hK γ hγ n t f - langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)
    calc
      ‖yosidaSemigroup U hU hZ hK γ hγ n s (yosidaSemigroup U hU hZ hK γ hγ n t f) -
          langevinDensitySemigroupL2 U hU hZ hK γ hγ s (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)‖
        = ‖yosidaSemigroup U hU hZ hK γ hγ n s
            (yosidaSemigroup U hU hZ hK γ hγ n t f - langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) +
            (yosidaSemigroup U hU hZ hK γ hγ n s (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) -
              langevinDensitySemigroupL2 U hU hZ hK γ hγ s
                (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f))‖ := by
          congr 1; simp only [map_sub]; abel
      _ ≤ ‖yosidaSemigroup U hU hZ hK γ hγ n s
            (yosidaSemigroup U hU hZ hK γ hγ n t f - langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)‖ +
            ‖yosidaSemigroup U hU hZ hK γ hγ n s (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) -
              langevinDensitySemigroupL2 U hU hZ hK γ hγ s
                (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)‖ := norm_add_le _ _
      _ ≤ ‖yosidaSemigroup U hU hZ hK γ hγ n t f -
            langevinDensitySemigroupL2 U hU hZ hK γ hγ t f‖ +
            ‖yosidaSemigroup U hU hZ hK γ hγ n s (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) -
              langevinDensitySemigroupL2 U hU hZ hK γ hγ s
                (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)‖ := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right
            (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n hs) (norm_nonneg _)) |>.trans
            (by rw [one_mul])
  exact tendsto_nhds_unique hadd hcomp_lim

theorem continuous_langevinDensitySemigroupL2_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Continuous (fun t : ℝ => langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) := by
  have heq : (fun t : ℝ => langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) =
      fun t : ℝ => langevinDensitySemigroupL2 U hU hZ hK γ hγ (max t 0) f := by
    funext t
    rw [langevinDensitySemigroupL2_apply, langevinDensitySemigroupL2_apply]
    simp only [max_eq_left (le_max_right t 0)]
  rw [heq]
  have hcont_nonneg : ContinuousOn (fun t : ℝ => langevinDensitySemigroupL2 U hU hZ hK γ hγ t f)
      (Ici 0) := by
    intro t ht
    let T : ℝ := t + 1
    have hT : 0 ≤ T := by linarith [Set.mem_Ici.mp ht]
    have hunif := tendsto_yosidaSemigroup_uniform_Icc U hU hZ hK γ hγ f hT
    have hcont_seq : ∀ n : ℕ, ContinuousOn (fun s => yosidaSemigroup U hU hZ hK γ hγ n s f)
        (Icc 0 T) := fun n =>
      (continuous_yosidaSemigroup_apply U hU hZ hK γ hγ n f).continuousOn
    have hcon := hunif.continuousOn (Frequently.of_forall hcont_seq)
    have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio T, isOpen_Iio, show t < T by dsimp [T]; linarith,
        fun s hs => ⟨hs.2, hs.1.le⟩⟩
    exact (hcon t ⟨ht, show t ≤ T by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin hnhds
  exact hcont_nonneg.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

theorem langevinDensitySemigroupL2_nonneg
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    {f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hf : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ)) :
    0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f : P → ℝ) := by
  have ht0 := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
  rw [langevinDensitySemigroupL2_apply]
  exact isClosed_nonneg_L2.mem_of_tendsto ht0
    (Eventually.of_forall fun n => yosidaSemigroup_nonneg U hU hZ hK γ hγ n (le_max_right t 0) hf)

theorem integral_langevinDensitySemigroupL2
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f : P → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 := hone.toLp (fun _ : P => (1 : ℝ))
  have hinner_eq (g : Lp ℝ 2 μ) : inner ℝ g one_L2 = ∫ z, (g : P → ℝ) z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, one_mul]
  change ∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f : P → ℝ) z ∂μ = ∫ z, (f : P → ℝ) z ∂μ
  rw [← hinner_eq, ← hinner_eq f]
  have ht0 := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t f
  have hlim_in : Tendsto (fun n : ℕ => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f) one_L2)
      atTop (𝓝 (inner ℝ (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) one_L2)) := by
    rw [langevinDensitySemigroupL2_apply]
    exact ht0.inner tendsto_const_nhds
  have hconst : (fun n : ℕ => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n (max t 0) f) one_L2) =
      fun _ => inner ℝ f one_L2 := funext fun n => by
    rw [hinner_eq, integral_yosidaSemigroup, ← hinner_eq]
  rw [hconst] at hlim_in
  exact tendsto_nhds_unique hlim_in tendsto_const_nhds

theorem langevinDensitySemigroupL2_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    langevinDensitySemigroupL2 U hU hZ hK γ hγ t
      ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let one_L2 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))
  change langevinDensitySemigroupL2 U hU hZ hK γ hγ t one_L2 = one_L2
  have ht0 := yosidaSemigroup_tendsto_limUnder U hU hZ hK γ hγ t one_L2
  rw [langevinDensitySemigroupL2_apply]
  have ht1 := ht0.congr fun n => yosidaSemigroup_one U hU hZ hK γ hγ n (max t 0)
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

theorem integral_abs_langevinDensitySemigroupL2_le
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, |(langevinDensitySemigroupL2 U hU hZ hK γ hγ t f : P → ℝ) z|
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) ≤
      ∫ z, |(f : P → ℝ) z| ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  integral_abs_le_of_pos_mass_preserving (langevinDensitySemigroupL2 U hU hZ hK γ hγ t)
    (fun hg => langevinDensitySemigroupL2_nonneg U hU hZ hK γ hγ t hg)
    (fun g => integral_langevinDensitySemigroupL2 U hU hZ hK γ hγ t g) f

theorem langevinDensitySemigroupL2_weak_pde
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f : P → ℝ) z * ψ z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) -
      (∫ z, (f : P → ℝ) z * ψ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ s in (0 : ℝ)..t,
        ∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ s f : P → ℝ) z *
          langevinObservableGen U γ ψ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  obtain ⟨hψ_mem, hL_mem, _⟩ :=
    memLp_langevinObservableGen_and_dissipative U hU hZ γ hγ 1 zero_lt_one
      (hψ.of_le (by norm_num)) hψ_supp
  let ψ_L2 := hψ_mem.toLp ψ
  let Lψ_L2 := hL_mem.toLp (langevinObservableGen U γ ψ)
  have hinner_psi (g : Lp ℝ 2 μ) : inner ℝ g ψ_L2 = ∫ z, (g : P → ℝ) z * ψ z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_Lpsi (g : Lp ℝ 2 μ) : inner ℝ g Lψ_L2 =
      ∫ z, (g : P → ℝ) z * langevinObservableGen U γ ψ z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hL_mem.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hinner_psi, ← hinner_psi f]
  have hrhs_eq : (∫ s in (0 : ℝ)..t,
      ∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ s f : P → ℝ) z *
        langevinObservableGen U γ ψ z ∂μ) =
      ∫ s in (0 : ℝ)..t, inner ℝ (langevinDensitySemigroupL2 U hU hZ hK γ hγ s f) Lψ_L2 :=
    intervalIntegral.integral_congr fun s _ => (hinner_Lpsi _).symm
  rw [hrhs_eq]
  have hftc_n (n : ℕ) :
      inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n t f) ψ_L2 - inner ℝ f ψ_L2 =
        ∫ s in (0 : ℝ)..t, inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n s f)
          (yosidaObservableGen U hU hZ hK γ hγ n ψ_L2) := by
    have hderiv (s : ℝ) : HasDerivAt
        (fun u => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n u f) ψ_L2)
        (inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n s f)
          (yosidaObservableGen U hU hZ hK γ hγ n ψ_L2)) s := by
      have hd := (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ n f s).inner ℝ
        (hasDerivAt_const s ψ_L2)
      simp only [inner_zero_right, zero_add] at hd
      have hcomm := congrArg (fun T : Lp ℝ 2 _ →L[ℝ] Lp ℝ 2 _ => T f)
        (yosidaSemigroup_commute_yosidaGen U hU hZ hK γ hγ n n s).eq
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hcomm
      rw [hcomm, inner_yosidaGen] at hd
      exact hd
    have hcont : Continuous fun s => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n s f)
        (yosidaObservableGen U hU hZ hK γ hγ n ψ_L2) :=
      (continuous_yosidaSemigroup_apply U hU hZ hK γ hγ n f).inner continuous_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
    rw [yosidaSemigroup_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hlhs_ten : Tendsto
      (fun n : ℕ => inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n t f) ψ_L2 - inner ℝ f ψ_L2)
      atTop (𝓝 (inner ℝ (langevinDensitySemigroupL2 U hU hZ hK γ hγ t f) ψ_L2 -
        inner ℝ f ψ_L2)) :=
    ((tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ ht f).inner tendsto_const_nhds).sub
      tendsto_const_nhds
  have hrhs_ten : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..t,
      inner ℝ (yosidaSemigroup U hU hZ hK γ hγ n s f)
        (yosidaObservableGen U hU hZ hK γ hγ n ψ_L2)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, inner ℝ (langevinDensitySemigroupL2 U hU hZ hK γ hγ s f) Lψ_L2)) := by
    have hL_ten := tendsto_yosidaObservableGen_core U hU hZ hK γ hγ hψ hψ_supp hψ_mem hL_mem
    obtain ⟨B, hB⟩ := hL_ten.cauchySeq.isBounded_range.exists_norm_le
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖ * B)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (continuous_const.intervalIntegrable 0 t) ?_
    · exact ((continuous_yosidaSemigroup_apply U hU hZ hK γ hγ n f).inner
        continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le ht, Set.mem_Ioc] at hs
      have h1 : ‖yosidaSemigroup U hU hZ hK γ hγ n s f‖ ≤ ‖f‖ :=
        (ContinuousLinearMap.le_opNorm _ f).trans
          (mul_le_mul_of_nonneg_right
            (opNorm_yosidaSemigroup_le_one U hU hZ hK γ hγ n hs.1.le) (norm_nonneg f)) |>.trans
          (by rw [one_mul])
      have h2 : ‖yosidaObservableGen U hU hZ hK γ hγ n ψ_L2‖ ≤ B := hB _ ⟨n, rfl⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
    · refine Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le ht, Set.mem_Ioc] at hs
      exact (tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ hs.1.le f).inner hL_ten
  have hrhs_ten' := hrhs_ten.congr fun n => (hftc_n n).symm
  exact tendsto_nhds_unique hlhs_ten hrhs_ten'

end YosidaAndL2

section L1AndCurve

/-! ### Section 3: `L¹(μ)` Markov extension and narrowly continuous probability curve -/

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma norm_L1_eq_integral_abs
    {μ : Measure P} [IsFiniteMeasure μ] (f : Lp ℝ 1 μ) :
    ‖f‖ = ∫ z, |(f : P → ℝ) z| ∂μ := by
  have hdef := Lp.norm_def f
  have he : eLpNorm (f : P → ℝ) 1 μ = ∫⁻ z, ENNReal.ofReal |(f : P → ℝ) z| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact lintegral_congr_ae (Eventually.of_forall fun z => Real.eNorm_eq_ofReal_abs ((f : P → ℝ) z))
  have hint : (∫ z, |(f : P → ℝ) z| ∂μ) = (∫⁻ z, ENNReal.ofReal |(f : P → ℝ) z| ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg _)
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  rw [hdef, he, hint]

private lemma norm_toLp_L1_eq_integral_abs
    {μ : Measure P} [IsFiniteMeasure μ] {f : P → ℝ} (hf : MemLp f 1 μ) :
    ‖hf.toLp f‖ = ∫ z, |f z| ∂μ := by
  rw [norm_L1_eq_integral_abs]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

private lemma isClosed_nonneg_L1
    {μ : Measure P} [IsFiniteMeasure μ] :
    IsClosed {f : Lp ℝ 1 μ | 0 ≤ᵐ[μ] (f : P → ℝ)} := by
  let absL1 : Lp ℝ 1 μ → Lp ℝ 1 μ := fun f => (Lp.memLp f).norm.toLp (fun z => ‖(f : P → ℝ) z‖)
  have hcont : Continuous absL1 := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun {g} hfg => ?_⟩
    have hg := Lp.memLp g
    have hf := Lp.memLp f
    have hsub1 : absL1 g - absL1 f = (hg.norm.sub hf.norm).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (absL1 g) (absL1 f), hg.norm.coeFn_toLp,
        hf.norm.coeFn_toLp, (hg.norm.sub hf.norm).coeFn_toLp] with z h0 h1 h2 h3
      dsimp only [absL1] at h0 ⊢
      rw [h0, Pi.sub_apply, h1, h2, h3, Pi.sub_apply]
    have hsub2 : g - f = (hg.sub hf).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub g f, (hg.sub hf).coeFn_toLp] with z h0 h1
      rw [h0, h1]
    have hle : ‖absL1 g - absL1 f‖ ≤ ‖g - f‖ := by
      rw [hsub1, hsub2, norm_toLp_L1_eq_integral_abs, norm_toLp_L1_eq_integral_abs]
      refine integral_mono ((hg.norm.sub hf.norm).integrable le_rfl).abs
        ((hg.sub hf).integrable le_rfl).abs fun z => ?_
      exact abs_norm_sub_norm_le ((g : P → ℝ) z) ((f : P → ℝ) z)
    rw [dist_eq_norm] at hfg ⊢
    exact hle.trans_lt hfg
  have hset : {f : Lp ℝ 1 μ | 0 ≤ᵐ[μ] (f : P → ℝ)} = {f : Lp ℝ 1 μ | absL1 f = f} := by
    ext f
    constructor
    · intro hf
      refine Lp.ext ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp, hf] with z hz hnn
      dsimp only [Pi.zero_apply] at hnn
      dsimp only [absL1]
      rw [hz]
      change ‖(f : P → ℝ) z‖ = (f : P → ℝ) z
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · intro hEq
      have hae := (Lp.memLp f).norm.coeFn_toLp
      have hcoe : (absL1 f : P → ℝ) = (f : P → ℝ) := congrArg (fun u : Lp ℝ 1 μ => (u : P → ℝ)) hEq
      filter_upwards [hae] with z hz
      dsimp only [Pi.zero_apply]
      rw [← hcoe]
      dsimp only [absL1]
      rw [hz]
      exact norm_nonneg _
  rw [hset]
  exact isClosed_eq hcont continuous_id

private lemma integrable_mul_bounded_L1
    {μ : Measure P} [IsFiniteMeasure μ] (f : Lp ℝ 1 μ)
    {w : P → ℝ} (hw_meas : AEStronglyMeasurable w μ) {B : ℝ} (hw_bd : ∀ᵐ z ∂μ, |w z| ≤ B) :
    Integrable (fun z => (f : P → ℝ) z * w z) μ := by
  have hi := ((Lp.memLp f).integrable le_rfl).bdd_mul hw_meas (by simpa only [Real.norm_eq_abs] using hw_bd)
  exact hi.congr (Eventually.of_forall fun z => mul_comm _ _)

private noncomputable def weightedIntegralCLM_L1
    {μ : Measure P} [IsFiniteMeasure μ]
    (w : P → ℝ) (hw_meas : AEStronglyMeasurable w μ)
    {B : ℝ} (_hB : 0 ≤ B) (hw_bd : ∀ᵐ z ∂μ, |w z| ≤ B) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, (f : P → ℝ) z * w z ∂μ
      map_add' := fun f g => by
        have hfg : (fun z => ((f + g : Lp ℝ 1 μ) : P → ℝ) z * w z) =ᵐ[μ]
            fun z => (f : P → ℝ) z * w z + (g : P → ℝ) z * w z := by
          filter_upwards [Lp.coeFn_add f g] with z hz
          rw [hz, Pi.add_apply, add_mul]
        rw [integral_congr_ae hfg]
        exact integral_add (integrable_mul_bounded_L1 f hw_meas hw_bd)
          (integrable_mul_bounded_L1 g hw_meas hw_bd)
      map_smul' := fun c f => by
        have hcf : (fun z => ((c • f : Lp ℝ 1 μ) : P → ℝ) z * w z) =ᵐ[μ]
            fun z => c * ((f : P → ℝ) z * w z) := by
          filter_upwards [Lp.coeFn_smul c f] with z hz
          rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hcf, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    B fun f => by
      change ‖∫ z, (f : P → ℝ) z * w z ∂μ‖ ≤ B * ‖f‖
      rw [norm_L1_eq_integral_abs f, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (integrable_mul_bounded_L1 f hw_meas hw_bd).norm
        (((Lp.memLp f).integrable le_rfl).abs.const_mul B) ?_
      filter_upwards [hw_bd] with z hz
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private lemma weightedIntegralCLM_L1_apply
    {μ : Measure P} [IsFiniteMeasure μ]
    (w : P → ℝ) (hw_meas : AEStronglyMeasurable w μ)
    {B : ℝ} (hB : 0 ≤ B) (hw_bd : ∀ᵐ z ∂μ, |w z| ≤ B) (f : Lp ℝ 1 μ) :
    weightedIntegralCLM_L1 w hw_meas hB hw_bd f = ∫ z, (f : P → ℝ) z * w z ∂μ := by
  unfold weightedIntegralCLM_L1
  erw [LinearMap.mkContinuous_apply]
  rfl

private lemma opNorm_weightedIntegralCLM_L1_le
    {μ : Measure P} [IsFiniteMeasure μ]
    (w : P → ℝ) (hw_meas : AEStronglyMeasurable w μ)
    {B : ℝ} (hB : 0 ≤ B) (hw_bd : ∀ᵐ z ∂μ, |w z| ≤ B) :
    ‖weightedIntegralCLM_L1 w hw_meas hB hw_bd‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun f => ?_
  rw [weightedIntegralCLM_L1_apply, norm_L1_eq_integral_abs f, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (integrable_mul_bounded_L1 f hw_meas hw_bd).norm
    (((Lp.memLp f).integrable le_rfl).abs.const_mul B) ?_
  filter_upwards [hw_bd] with z hz
  rw [Real.norm_eq_abs, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private noncomputable def L2SubmoduleL1Gen (μ : Measure P) :
    Submodule ℝ (Lp ℝ 1 μ) where
  carrier := { f | MemLp (f : P → ℝ) 2 μ }
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 1 _).symm
  add_mem' := fun {f g} hf hg => (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  smul_mem' := fun c {f} hf => (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

private lemma L2SubmoduleL1Gen_dense
    (μ : Measure P) [IsFiniteMeasure μ] :
    Dense ((L2SubmoduleL1Gen μ : Submodule ℝ (Lp ℝ 1 μ)) : Set (Lp ℝ 1 μ)) := by
  refine (Lp.simpleFunc.dense ENNReal.one_ne_top).mono fun g hg => ?_
  have hmem : MemLp _ 2 μ :=
    (Lp.simpleFunc.toSimpleFunc ⟨g, hg⟩).memLp_top μ |>.mono_exponent le_top
  exact hmem.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩)

private noncomputable def L2SubmoduleL1
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    Submodule ℝ (Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :=
  L2SubmoduleL1Gen _

private lemma L2SubmoduleL1_dense
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    Dense ((L2SubmoduleL1 U hZ : Submodule ℝ (Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))) :
      Set (Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))) :=
  L2SubmoduleL1Gen_dense _

private noncomputable def l2SubmoduleToL2
    {μ : Measure P} (y : L2SubmoduleL1Gen μ) : Lp ℝ 2 μ :=
  MemLp.toLp (y.1 : P → ℝ) y.2

private noncomputable def l2ToL1
    {μ : Measure P} [IsFiniteMeasure μ] (g : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  ((Lp.memLp g).mono_exponent one_le_two).toLp (g : P → ℝ)

private lemma l2SubmoduleToL2_add
    {μ : Measure P} (y₁ y₂ : L2SubmoduleL1Gen μ) :
    l2SubmoduleToL2 (y₁ + y₂) = l2SubmoduleToL2 y₁ + l2SubmoduleToL2 y₂ := by
  refine Lp.ext ?_
  filter_upwards [(y₁ + y₂).2.coeFn_toLp, Lp.coeFn_add (y₁ : Lp ℝ 1 μ) (y₂ : Lp ℝ 1 μ),
    Lp.coeFn_add (l2SubmoduleToL2 y₁) (l2SubmoduleToL2 y₂),
    y₁.2.coeFn_toLp, y₂.2.coeFn_toLp] with z h0 h1 h2 h3 h4
  have h0' : (l2SubmoduleToL2 (y₁ + y₂) : P → ℝ) z = (((y₁ + y₂ : L2SubmoduleL1Gen μ) : Lp ℝ 1 μ) : P → ℝ) z := h0
  have h3' : (l2SubmoduleToL2 y₁ : P → ℝ) z = ((y₁ : Lp ℝ 1 μ) : P → ℝ) z := h3
  have h4' : (l2SubmoduleToL2 y₂ : P → ℝ) z = ((y₂ : Lp ℝ 1 μ) : P → ℝ) z := h4
  rw [h2, Pi.add_apply, h0', Submodule.coe_add, h1, Pi.add_apply, h3', h4']

private lemma l2SubmoduleToL2_smul
    {μ : Measure P} (c : ℝ) (y : L2SubmoduleL1Gen μ) :
    l2SubmoduleToL2 (c • y) = c • l2SubmoduleToL2 y := by
  refine Lp.ext ?_
  filter_upwards [(c • y).2.coeFn_toLp, Lp.coeFn_smul c (y : Lp ℝ 1 μ),
    Lp.coeFn_smul c (l2SubmoduleToL2 y), y.2.coeFn_toLp] with z h0 h1 h2 h3
  have h0' : (l2SubmoduleToL2 (c • y) : P → ℝ) z = (((c • y : L2SubmoduleL1Gen μ) : Lp ℝ 1 μ) : P → ℝ) z := h0
  have h3' : (l2SubmoduleToL2 y : P → ℝ) z = ((y : Lp ℝ 1 μ) : P → ℝ) z := h3
  rw [h2, Pi.smul_apply, smul_eq_mul, h0', Submodule.coe_smul, h1, Pi.smul_apply, smul_eq_mul, h3']

private lemma l2ToL1_add
    {μ : Measure P} [IsFiniteMeasure μ] (g₁ g₂ : Lp ℝ 2 μ) :
    l2ToL1 (g₁ + g₂) = l2ToL1 g₁ + l2ToL1 g₂ := by
  refine Lp.ext ?_
  filter_upwards [((Lp.memLp (g₁ + g₂)).mono_exponent one_le_two).coeFn_toLp,
    Lp.coeFn_add (l2ToL1 g₁) (l2ToL1 g₂),
    ((Lp.memLp g₁).mono_exponent one_le_two).coeFn_toLp,
    ((Lp.memLp g₂).mono_exponent one_le_two).coeFn_toLp,
    Lp.coeFn_add g₁ g₂] with z h0 h1 h2 h3 h4
  have h0' : (l2ToL1 (g₁ + g₂) : P → ℝ) z = ((g₁ + g₂ : Lp ℝ 2 μ) : P → ℝ) z := h0
  have h2' : (l2ToL1 g₁ : P → ℝ) z = (g₁ : P → ℝ) z := h2
  have h3' : (l2ToL1 g₂ : P → ℝ) z = (g₂ : P → ℝ) z := h3
  rw [h0', h1, Pi.add_apply, h2', h3', h4, Pi.add_apply]

private lemma l2ToL1_smul
    {μ : Measure P} [IsFiniteMeasure μ] (c : ℝ) (g : Lp ℝ 2 μ) :
    l2ToL1 (c • g) = c • l2ToL1 g := by
  refine Lp.ext ?_
  filter_upwards [((Lp.memLp (c • g)).mono_exponent one_le_two).coeFn_toLp,
    Lp.coeFn_smul c (l2ToL1 g),
    ((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp,
    Lp.coeFn_smul c g] with z h0 h1 h2 h3
  have h0' : (l2ToL1 (c • g) : P → ℝ) z = ((c • g : Lp ℝ 2 μ) : P → ℝ) z := h0
  have h2' : (l2ToL1 g : P → ℝ) z = (g : P → ℝ) z := h2
  rw [h0', h1, Pi.smul_apply, smul_eq_mul, h2', h3, Pi.smul_apply, smul_eq_mul]

private lemma extendL2ContractionToL1Core_add
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (y₁ y₂ : L2SubmoduleL1Gen μ) :
    l2ToL1 (T (l2SubmoduleToL2 (y₁ + y₂))) =
      l2ToL1 (T (l2SubmoduleToL2 y₁)) + l2ToL1 (T (l2SubmoduleToL2 y₂)) := by
  rw [l2SubmoduleToL2_add, map_add, l2ToL1_add]

private lemma extendL2ContractionToL1Core_smul
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (c : ℝ) (y : L2SubmoduleL1Gen μ) :
    l2ToL1 (T (l2SubmoduleToL2 (c • y))) = c • l2ToL1 (T (l2SubmoduleToL2 y)) := by
  rw [l2SubmoduleToL2_smul, map_smul, l2ToL1_smul]

private lemma norm_extendL2ContractionToL1Core_le
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ)
    (y : L2SubmoduleL1Gen μ) :
    ‖l2ToL1 (T (l2SubmoduleToL2 y))‖ ≤ 1 * ‖(y : Lp ℝ 1 μ)‖ := by
  rw [one_mul, l2ToL1, norm_toLp_L1_eq_integral_abs, norm_L1_eq_integral_abs (y : Lp ℝ 1 μ)]
  calc
    (∫ z, |(T (l2SubmoduleToL2 y) : P → ℝ) z| ∂μ)
      ≤ ∫ z, |(l2SubmoduleToL2 y : P → ℝ) z| ∂μ := hT (l2SubmoduleToL2 y)
    _ = ∫ z, |((y : Lp ℝ 1 μ) : P → ℝ) z| ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [y.2.coeFn_toLp] with z hz
        dsimp only [l2SubmoduleToL2]
        rw [hz]

private noncomputable def extendL2ContractionToL1Core
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ) :
    L2SubmoduleL1Gen μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun y => l2ToL1 (T (l2SubmoduleToL2 y))
      map_add' := fun y₁ y₂ => extendL2ContractionToL1Core_add T y₁ y₂
      map_smul' := fun c y => by
        rw [RingHom.id_apply]
        exact extendL2ContractionToL1Core_smul T c y }
    1 (norm_extendL2ContractionToL1Core_le T hT)

private lemma extendL2ContractionToL1Core_coeFn
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ)
    (y : L2SubmoduleL1Gen μ) :
    (extendL2ContractionToL1Core T hT y : P → ℝ) =ᵐ[μ] (T (l2SubmoduleToL2 y) : P → ℝ) := by
  unfold extendL2ContractionToL1Core
  erw [LinearMap.mkContinuous_apply]
  exact ((Lp.memLp (T (l2SubmoduleToL2 y))).mono_exponent one_le_two).coeFn_toLp

private noncomputable def extendL2ContractionToL1
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (extendL2ContractionToL1Core T hT).extend (L2SubmoduleL1Gen μ).subtypeL

private lemma opNorm_extendL2ContractionToL1_le_one
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ) :
    ‖extendL2ContractionToL1 T hT‖ ≤ 1 := by
  let S := L2SubmoduleL1Gen μ
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 1 μ) :=
    l2_subtype_dense S (L2SubmoduleL1Gen_dense μ)
  have hle : ∀ x : S, ‖x‖ ≤ (1 : ℝ≥0) * ‖(S.subtypeL : S →L[ℝ] Lp ℝ 1 μ) x‖ := fun x => by
    simp only [NNReal.coe_one, one_mul, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.norm_coe, le_rfl]
  have h1 := ContinuousLinearMap.opNorm_extend_le
    (extendL2ContractionToL1Core T hT) (e := S.subtypeL) hdense hle
  have hcore : ‖extendL2ContractionToL1Core T hT‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    change ‖l2ToL1 (T (l2SubmoduleToL2 y))‖ ≤ 1 * ‖y‖
    simpa only [Submodule.norm_coe] using norm_extendL2ContractionToL1Core_le T hT y
  exact h1.trans (by simpa only [NNReal.coe_one, one_mul] using hcore)

private lemma extendL2ContractionToL1_apply_L2
    {μ : Measure P} [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (∫ z, |(T g : P → ℝ) z| ∂μ) ≤ ∫ z, |(g : P → ℝ) z| ∂μ)
    (f : Lp ℝ 1 μ) (hf2 : MemLp (f : P → ℝ) 2 μ) :
    (extendL2ContractionToL1 T hT f : P → ℝ) =ᵐ[μ] (T (hf2.toLp _) : P → ℝ) := by
  let S := L2SubmoduleL1Gen μ
  have hdense : DenseRange (S.subtypeL : S → Lp ℝ 1 μ) :=
    l2_subtype_dense S (L2SubmoduleL1Gen_dense μ)
  let x : S := ⟨f, hf2⟩
  have hext : extendL2ContractionToL1 T hT f = extendL2ContractionToL1Core T hT x := by
    change (extendL2ContractionToL1Core T hT).extend S.subtypeL (S.subtypeL x) = _
    exact ContinuousLinearMap.extend_eq _ hdense (l2_subtype_isUniformInducing S) x
  rw [hext]
  exact extendL2ContractionToL1Core_coeFn T hT x

/-- The Markov contraction semigroup `P_t^*` extended from `L²(μ)` to `L¹(μ)`. -/
noncomputable def langevinDensitySemigroupL1
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) →L[ℝ]
      Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
  extendL2ContractionToL1 (langevinDensitySemigroupL2 U hU hZ hK γ hγ t)
    (integral_abs_langevinDensitySemigroupL2_le U hU hZ hK γ hγ t)

theorem opNorm_langevinDensitySemigroupL1_le_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ t‖ ≤ 1 :=
  opNorm_extendL2ContractionToL1_le_one _ _

theorem langevinDensitySemigroupL1_apply_L2
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf2 : MemLp (f : P → ℝ) 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ)
      =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      (langevinDensitySemigroupL2 U hU hZ hK γ hγ t (hf2.toLp _) : P → ℝ) :=
  extendL2ContractionToL1_apply_L2 _ _ f hf2

theorem langevinDensitySemigroupL1_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    langevinDensitySemigroupL1 U hU hZ hK γ hγ 0 = 1 := by
  refine ContinuousLinearMap.ext_on ((L2SubmoduleL1_dense U hZ).mono Submodule.subset_span) fun f hf => ?_
  change MemLp (f : P → ℝ) 2 _ at hf
  rw [one_apply_eq_self]
  refine Lp.ext ?_
  filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ 0 f hf,
    hf.coeFn_toLp] with z h0 h1
  rw [h0, langevinDensitySemigroupL2_zero, one_apply_eq_self, h1]

theorem langevinDensitySemigroupL1_add
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    langevinDensitySemigroupL1 U hU hZ hK γ hγ (s + t) =
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ s).comp
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ t) := by
  refine ContinuousLinearMap.ext_on ((L2SubmoduleL1_dense U hZ).mono Submodule.subset_span) fun f hf => ?_
  change MemLp (f : P → ℝ) 2 _ at hf
  rw [ContinuousLinearMap.comp_apply]
  have ht_mem : MemLp ((langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ)) 2 _ :=
    (Lp.memLp (langevinDensitySemigroupL2 U hU hZ hK γ hγ t (hf.toLp _))).ae_eq
      (langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t f hf).symm
  have htoLp : ht_mem.toLp _ = langevinDensitySemigroupL2 U hU hZ hK γ hγ t (hf.toLp _) :=
    Lp.ext ((ht_mem.coeFn_toLp).trans (langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t f hf))
  refine Lp.ext ?_
  filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ (s + t) f hf,
    langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ s
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f) ht_mem] with z h0 h1
  rw [h0, h1, htoLp, langevinDensitySemigroupL2_add U hU hZ hK γ hγ hs ht,
    ContinuousLinearMap.comp_apply]

private lemma integral_abs_sub_le_norm_L2
    {μ : Measure P} [IsProbabilityMeasure μ] (u v : Lp ℝ 2 μ) :
    (∫ z, |(u : P → ℝ) z - (v : P → ℝ) z| ∂μ) ≤ ‖u - v‖ := by
  let w : Lp ℝ 2 μ := u - v
  have hL1_w : (∫ z, |(u : P → ℝ) z - (v : P → ℝ) z| ∂μ) = ∫ z, |(w : P → ℝ) z| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with z hz
    dsimp only [w]
    rw [hz, Pi.sub_apply]
  let habs_mem : MemLp (fun z => ‖(w : P → ℝ) z‖) 2 μ := (Lp.memLp w).norm
  let abs_w : Lp ℝ 2 μ := habs_mem.toLp _
  let hone_mem : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 : Lp ℝ 2 μ := hone_mem.toLp _
  have hone_norm : ‖one_L2‖ = 1 := by
    have hsq : ‖one_L2‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_integral_sq_gen]
      simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg one_L2]
  have habs_norm : ‖abs_w‖ = ‖w‖ := by
    have hsq : ‖abs_w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hw_lp : w = (Lp.memLp w).toLp (w : P → ℝ) := (Lp.toLp_coeFn w (Lp.memLp w)).symm
      rw [norm_toLp_sq_eq_integral_sq_gen]
      conv_rhs => rw [hw_lp, norm_toLp_sq_eq_integral_sq_gen]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg abs_w, norm_nonneg w]
  have hint_eq : (∫ z, |(w : P → ℝ) z| ∂μ) = inner ℝ abs_w one_L2 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [habs_mem.coeFn_toLp, hone_mem.coeFn_toLp] with z h0 h1
    dsimp only [abs_w, one_L2]
    rw [h0, h1, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rw [hL1_w, hint_eq, ← habs_norm]
  calc
    inner ℝ abs_w one_L2 ≤ ‖abs_w‖ * ‖one_L2‖ := real_inner_le_norm _ _
    _ = ‖abs_w‖ := by rw [hone_norm, mul_one]

theorem continuous_langevinDensitySemigroupL1_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Continuous (fun t : ℝ => langevinDensitySemigroupL1 U hU hZ hK γ hγ t f) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨g, hg_mem, hdist_fg⟩ := Metric.mem_closure_iff.mp
    ((L2SubmoduleL1_dense U hZ).closure_eq.symm ▸ Set.mem_univ f) (ε / 3) (by positivity)
  change MemLp (g : P → ℝ) 2 μ at hg_mem
  have hg_cont : Continuous fun s : ℝ => langevinDensitySemigroupL2 U hU hZ hK γ hγ s (hg_mem.toLp _) :=
    continuous_langevinDensitySemigroupL2_apply U hU hZ hK γ hγ (hg_mem.toLp _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t₀))
    (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun {t} ht => ?_⟩
  have hP_eq (s : ℝ) : ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ s g -
      langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g‖ ≤
      ‖langevinDensitySemigroupL2 U hU hZ hK γ hγ s (hg_mem.toLp _) -
        langevinDensitySemigroupL2 U hU hZ hK γ hγ t₀ (hg_mem.toLp _)‖ := by
    have hL1 : ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ s g -
        langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g‖ =
        ∫ z, |(langevinDensitySemigroupL2 U hU hZ hK γ hγ s (hg_mem.toLp _) : P → ℝ) z -
          (langevinDensitySemigroupL2 U hU hZ hK γ hγ t₀ (hg_mem.toLp _) : P → ℝ) z| ∂μ := by
      rw [norm_L1_eq_integral_abs]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (langevinDensitySemigroupL1 U hU hZ hK γ hγ s g)
          (langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g),
        langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ s g hg_mem,
        langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t₀ g hg_mem] with z h0 h1 h2
      rw [h0, Pi.sub_apply, h1, h2]
    rw [hL1]
    exact integral_abs_sub_le_norm_L2
      (langevinDensitySemigroupL2 U hU hZ hK γ hγ s (hg_mem.toLp _))
      (langevinDensitySemigroupL2 U hU hZ hK γ hγ t₀ (hg_mem.toLp _))
  have hg_diff := (hP_eq t).trans_lt (by simpa only [dist_eq_norm] using hδ ht)
  have hfg_t : ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ t (f - g)‖ ≤ ‖f - g‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (opNorm_langevinDensitySemigroupL1_le_one U hU hZ hK γ hγ t)
        (norm_nonneg _)).trans_eq (one_mul _))
  have hfg_t0 : ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ (g - f)‖ ≤ ‖f - g‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (opNorm_langevinDensitySemigroupL1_le_one U hU hZ hK γ hγ t₀)
        (norm_nonneg _)).trans_eq (by rw [one_mul, norm_sub_rev]))
  have hfg_norm : ‖f - g‖ < ε / 3 := by simpa only [dist_eq_norm] using hdist_fg
  rw [dist_eq_norm]
  have hsplit : langevinDensitySemigroupL1 U hU hZ hK γ hγ t f -
      langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ f =
      langevinDensitySemigroupL1 U hU hZ hK γ hγ t (f - g) +
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t g -
        langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g) +
      langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ (g - f) := by
    simp only [map_sub]; abel
  rw [hsplit]
  linarith [norm_add_le
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (f - g) +
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t g -
        langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g))
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ (g - f)),
    norm_add_le
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (f - g))
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t g -
        langevinDensitySemigroupL1 U hU hZ hK γ hγ t₀ g)]

theorem langevinDensitySemigroupL1_nonneg
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    {f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hf : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ)) :
    0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let fn : ℕ → P → ℝ := fun k z => max (min ((f : P → ℝ) z) (k : ℝ)) 0
  have hfn_meas (k : ℕ) : AEStronglyMeasurable (fn k) μ :=
    ((Lp.aestronglyMeasurable f).inf aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have hfn_mem2 (k : ℕ) : MemLp (fn k) 2 μ := by
    refine MemLp.of_bound (hfn_meas k) (k : ℝ) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨by linarith [le_max_right (min ((f : P → ℝ) z) (k : ℝ)) 0],
      max_le (min_le_right _ _) (Nat.cast_nonneg k)⟩
  have hfn_mem1 (k : ℕ) : MemLp (fn k) 1 μ := (hfn_mem2 k).mono_exponent one_le_two
  let g : ℕ → Lp ℝ 1 μ := fun k => (hfn_mem1 k).toLp (fn k)
  have hg_nonneg (k : ℕ) : 0 ≤ᵐ[μ] (g k : P → ℝ) := by
    filter_upwards [(hfn_mem1 k).coeFn_toLp] with z hz
    dsimp only [Pi.zero_apply]
    rw [hz]
    exact le_max_right _ _
  have hg_mem2 (k : ℕ) : MemLp (g k : P → ℝ) 2 μ := (hfn_mem2 k).ae_eq (hfn_mem1 k).coeFn_toLp.symm
  have hPg_nonneg (k : ℕ) : 0 ≤ᵐ[μ] (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (g k) : P → ℝ) := by
    have hL2 : 0 ≤ᵐ[μ] ((hg_mem2 k).toLp _ : P → ℝ) := by
      filter_upwards [(hg_mem2 k).coeFn_toLp, hg_nonneg k] with z h0 h1
      rwa [h0]
    filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t (g k) (hg_mem2 k),
      langevinDensitySemigroupL2_nonneg U hU hZ hK γ hγ t hL2] with z h0 h1
    dsimp only [Pi.zero_apply] at h1 ⊢
    rwa [h0]
  have hg_tendsto : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Integrable (fun z => |(f : P → ℝ) z|) μ := ((Lp.memLp f).integrable le_rfl).abs
    have hdom : Tendsto (fun k : ℕ => ∫ z, |fn k z - (f : P → ℝ) z| ∂μ) atTop (𝓝 0) := by
      have h0 : (∫ _ : P, (0 : ℝ) ∂μ) = 0 := integral_zero (α := P) (G := ℝ) (μ := μ)
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun z => |(f : P → ℝ) z|)
        (fun k => continuous_abs.comp_aestronglyMeasurable ((hfn_meas k).sub (Lp.aestronglyMeasurable f)))
        hbound ?_ ?_
      · intro k
        filter_upwards [hf] with z hfz
        dsimp only [Pi.zero_apply] at hfz
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_of_nonneg hfz]
        have hlo : 0 ≤ fn k z := le_max_right _ _
        have hhi : fn k z ≤ (f : P → ℝ) z := max_le (min_le_left _ _) hfz
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · filter_upwards [hf] with z hfz
        dsimp only [Pi.zero_apply] at hfz
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((f : P → ℝ) z)
        refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk => ?_
        have hle : (f : P → ℝ) z ≤ (k : ℝ) := hK₀.trans (Nat.cast_le.mpr hk)
        have heq : fn k z = (f : P → ℝ) z := by
          dsimp only [fn]
          rw [min_eq_left hle, max_eq_left hfz]
        rw [heq, sub_self, abs_zero]
    refine hdom.congr fun k => ?_
    have hsub : g k - f = ((hfn_mem1 k).sub (Lp.memLp f)).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (g k) f, (hfn_mem1 k).coeFn_toLp,
        ((hfn_mem1 k).sub (Lp.memLp f)).coeFn_toLp] with z h0 h1 h2
      rw [h0, Pi.sub_apply, h1, h2, Pi.sub_apply]
    rw [hsub, norm_toLp_L1_eq_integral_abs]
    rfl
  have hPt_tendsto : Tendsto (fun k => langevinDensitySemigroupL1 U hU hZ hK γ hγ t (g k))
      atTop (𝓝 (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f)) :=
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ t).continuous.continuousAt.tendsto.comp hg_tendsto
  exact isClosed_nonneg_L1.mem_of_tendsto hPt_tendsto (Eventually.of_forall hPg_nonneg)

theorem integral_langevinDensitySemigroupL1
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    (∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let I_clm : Lp ℝ 1 μ →L[ℝ] ℝ :=
    weightedIntegralCLM_L1 (fun _ => (1 : ℝ)) aestronglyMeasurable_const zero_le_one
      (Eventually.of_forall fun _ => by norm_num)
  have hI_eq (g : Lp ℝ 1 μ) : ∫ z, (g : P → ℝ) z ∂μ = I_clm g := by
    rw [weightedIntegralCLM_L1_apply]
    simp only [mul_one]
  rw [hI_eq, hI_eq f]
  have hclm : I_clm.comp (langevinDensitySemigroupL1 U hU hZ hK γ hγ t) = I_clm := by
    refine ContinuousLinearMap.ext_on ((L2SubmoduleL1_dense U hZ).mono Submodule.subset_span)
      fun g hg => ?_
    change MemLp (g : P → ℝ) 2 μ at hg
    rw [ContinuousLinearMap.comp_apply, ← hI_eq, ← hI_eq g]
    have hl := integral_congr_ae (langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t g hg)
    have hr := integral_congr_ae hg.coeFn_toLp
    rw [hl, integral_langevinDensitySemigroupL2, ← hr]
  exact congrArg (fun T : Lp ℝ 1 μ →L[ℝ] ℝ => T f) hclm

theorem langevinDensitySemigroupL1_one
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) :
    langevinDensitySemigroupL1 U hU hZ hK γ hγ t
      ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let hone1 : MemLp (fun _ : P => (1 : ℝ)) 1 μ := memLp_const (1 : ℝ)
  let hone2 : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L1 : Lp ℝ 1 μ := hone1.toLp (fun _ : P => (1 : ℝ))
  let one_L2 : Lp ℝ 2 μ := hone2.toLp (fun _ : P => (1 : ℝ))
  have hone_mem2 : MemLp (one_L1 : P → ℝ) 2 μ := hone2.ae_eq hone1.coeFn_toLp.symm
  have htoLp : hone_mem2.toLp _ = one_L2 :=
    Lp.ext (hone_mem2.coeFn_toLp.trans (hone1.coeFn_toLp.trans hone2.coeFn_toLp.symm))
  change langevinDensitySemigroupL1 U hU hZ hK γ hγ t one_L1 = one_L1
  refine Lp.ext ?_
  filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t one_L1 hone_mem2,
    hone1.coeFn_toLp, hone2.coeFn_toLp] with z h0 h1 h2
  rw [h0, htoLp]
  change (langevinDensitySemigroupL2 U hU hZ hK γ hγ t one_L2 : P → ℝ) z = (one_L1 : P → ℝ) z
  rw [langevinDensitySemigroupL2_one]
  exact h2.trans h1.symm

private lemma continuous_and_compact_langevinObservableGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (γ : ℝ) {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    Continuous (langevinObservableGen U γ ψ) ∧
      HasCompactSupport (langevinObservableGen U γ ψ) := by
  have hgradU : ContDiff ℝ ∞ (gradient U) := by
    have heq : gradient U = fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ U x) := by
      funext x
      apply ext_inner_right ℝ
      intro w
      rw [inner_gradient_left, InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (hU.fderiv_right (m := ∞) (by simp))
  have hLa_cont : Continuous (langevinTransportOp U ψ) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply
      (continuous_snd.prodMk (hgradU.continuous.comp continuous_fst).neg)
  have hOU_cont : Continuous (langevinOUOp ψ) := by
    refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_)
      ((hψ.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))
    exact (((hψ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hcont : Continuous (langevinObservableGen U γ ψ) := by
    unfold langevinObservableGen
    exact hLa_cont.add (continuous_const.mul hOU_cont)
  have hsupp_fderiv : HasCompactSupport (fderiv ℝ ψ) :=
    hψ_supp.fderiv ℝ
  have hsupp_gen : HasCompactSupport (langevinObservableGen U γ ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun z hz => ?_
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev_fd : (fun q => fderiv ℝ ψ q) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with q hq
      rw [hq.fderiv_eq, fderiv_const_apply]
    have h0_La : langevinTransportOp U ψ z = 0 := by
      dsimp only [langevinTransportOp]
      rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]
    have h0_OU : langevinOUOp ψ z = 0 := by
      dsimp only [langevinOUOp, phaseVelLaplacian]
      rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, sub_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hfd_i : (fun q => fderiv ℝ ψ q (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) := by
        filter_upwards [hev_fd] with q hq
        rw [hq, zero_apply]
      rw [hfd_i.fderiv_eq, fderiv_const_apply, zero_apply]
    have h0 : langevinObservableGen U γ ψ z = 0 := by
      simp [langevinObservableGen, h0_La, h0_OU]
    exact hz h0
  exact ⟨hcont, hsupp_gen⟩

theorem langevinDensitySemigroupL1_weak_pde
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ψ : P → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ) z * ψ z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) -
      (∫ z, (f : P → ℝ) z * ψ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) =
      ∫ s in (0 : ℝ)..t,
        ∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ s f : P → ℝ) z *
          langevinObservableGen U γ ψ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  obtain ⟨B₁, hB₁⟩ := hψ_supp.exists_bound_of_continuous hψ.continuous
  obtain ⟨hL_cont, hL_supp⟩ := continuous_and_compact_langevinObservableGen U hU γ hψ hψ_supp
  obtain ⟨B₂, hB₂⟩ := hL_supp.exists_bound_of_continuous hL_cont
  let C₁ := max B₁ 0
  let C₂ := max B₂ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hψ_bd : ∀ᵐ z ∂μ, |ψ z| ≤ C₁ :=
    Eventually.of_forall fun z => (Real.norm_eq_abs (ψ z) ▸ hB₁ z).trans (le_max_left _ _)
  have hL_bd : ∀ᵐ z ∂μ, |langevinObservableGen U γ ψ z| ≤ C₂ :=
    Eventually.of_forall fun z =>
      (Real.norm_eq_abs (langevinObservableGen U γ ψ z) ▸ hB₂ z).trans (le_max_left _ _)
  let I_psi := weightedIntegralCLM_L1 ψ hψ.continuous.aestronglyMeasurable hC₁ hψ_bd
  let I_L := weightedIntegralCLM_L1 (langevinObservableGen U γ ψ) hL_cont.aestronglyMeasurable hC₂ hL_bd
  let Φ_L : Lp ℝ 1 μ → ℝ := fun h => I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t h) - I_psi h
  let Φ_R : Lp ℝ 1 μ → ℝ := fun h => ∫ s in (0 : ℝ)..t, I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s h)
  have hΦ_eq_core : ∀ g : Lp ℝ 1 μ, MemLp (g : P → ℝ) 2 μ → Φ_L g = Φ_R g := by
    intro g hg2
    dsimp only [Φ_L, Φ_R]
    rw [weightedIntegralCLM_L1_apply, weightedIntegralCLM_L1_apply]
    have hL : (∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ t g : P → ℝ) z * ψ z ∂μ) -
        (∫ z, (g : P → ℝ) z * ψ z ∂μ) =
        (∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ t (hg2.toLp _) : P → ℝ) z * ψ z ∂μ) -
          (∫ z, (hg2.toLp _ : P → ℝ) z * ψ z ∂μ) := by
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ t g hg2] with z hz
        rw [hz]
      · refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with z hz
        rw [hz]
    have hR : (∫ s in (0 : ℝ)..t, I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s g)) =
        ∫ s in (0 : ℝ)..t,
          ∫ z, (langevinDensitySemigroupL2 U hU hZ hK γ hγ s (hg2.toLp _) : P → ℝ) z *
            langevinObservableGen U γ ψ z ∂μ := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [weightedIntegralCLM_L1_apply]
      refine integral_congr_ae ?_
      filter_upwards [langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ s g hg2] with z hz
      rw [hz]
    rw [hL, hR]
    exact langevinDensitySemigroupL2_weak_pde U hU hZ hK γ hγ (hg2.toLp _) hψ hψ_supp ht
  have hΦ_diff_bd (h₁ h₂ : Lp ℝ 1 μ) :
      |Φ_L h₁ - Φ_L h₂ - (Φ_R h₁ - Φ_R h₂)| ≤ (2 * C₁ + t * C₂) * ‖h₁ - h₂‖ := by
    have hP_le (s : ℝ) : ‖langevinDensitySemigroupL1 U hU hZ hK γ hγ s (h₁ - h₂)‖ ≤ ‖h₁ - h₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (opNorm_langevinDensitySemigroupL1_le_one U hU hZ hK γ hγ s)
          (norm_nonneg _)).trans_eq (one_mul _))
    have hL1 : |Φ_L h₁ - Φ_L h₂| ≤ (2 * C₁) * ‖h₁ - h₂‖ := by
      have hsplit : Φ_L h₁ - Φ_L h₂ =
          I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (h₁ - h₂)) - I_psi (h₁ - h₂) := by
        dsimp only [Φ_L]
        simp only [map_sub]
        ring
      rw [hsplit]
      have ha1 : ‖I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (h₁ - h₂))‖ ≤ C₁ * ‖h₁ - h₂‖ :=
        (ContinuousLinearMap.le_opNorm I_psi _).trans
          (mul_le_mul (opNorm_weightedIntegralCLM_L1_le _ _ _ _) (hP_le t) (norm_nonneg _) hC₁)
      have ha2 : ‖I_psi (h₁ - h₂)‖ ≤ C₁ * ‖h₁ - h₂‖ :=
        (ContinuousLinearMap.le_opNorm I_psi (h₁ - h₂)).trans
          (mul_le_mul_of_nonneg_right (opNorm_weightedIntegralCLM_L1_le _ _ _ _) (norm_nonneg _))
      rw [Real.norm_eq_abs] at ha1 ha2
      calc
        |I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (h₁ - h₂)) - I_psi (h₁ - h₂)|
          ≤ |I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t (h₁ - h₂))| + |I_psi (h₁ - h₂)| :=
              abs_sub _ _
        _ ≤ C₁ * ‖h₁ - h₂‖ + C₁ * ‖h₁ - h₂‖ := add_le_add ha1 ha2
        _ = (2 * C₁) * ‖h₁ - h₂‖ := by ring
    have hR1 : |Φ_R h₁ - Φ_R h₂| ≤ (t * C₂) * ‖h₁ - h₂‖ := by
      have hcont_s (h : Lp ℝ 1 μ) : Continuous fun s =>
          I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s h) :=
        I_L.continuous.comp (continuous_langevinDensitySemigroupL1_apply U hU hZ hK γ hγ h)
      have hsub : Φ_R h₁ - Φ_R h₂ =
          ∫ s in (0 : ℝ)..t, I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s (h₁ - h₂)) := by
        dsimp only [Φ_R]
        rw [← intervalIntegral.integral_sub ((hcont_s h₁).intervalIntegrable 0 t)
          ((hcont_s h₂).intervalIntegrable 0 t)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [← map_sub, ← map_sub]
      rw [hsub]
      have hbd : ∀ s ∈ Set.uIoc 0 t,
          ‖I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s (h₁ - h₂))‖ ≤ C₂ * ‖h₁ - h₂‖ := fun s _ =>
        (ContinuousLinearMap.le_opNorm I_L _).trans
          (mul_le_mul (opNorm_weightedIntegralCLM_L1_le _ _ _ _) (hP_le s) (norm_nonneg _) hC₂)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
      linarith
    calc
      |Φ_L h₁ - Φ_L h₂ - (Φ_R h₁ - Φ_R h₂)|
        ≤ |Φ_L h₁ - Φ_L h₂| + |Φ_R h₁ - Φ_R h₂| := abs_sub _ _
      _ ≤ (2 * C₁) * ‖h₁ - h₂‖ + (t * C₂) * ‖h₁ - h₂‖ := add_le_add hL1 hR1
      _ = (2 * C₁ + t * C₂) * ‖h₁ - h₂‖ := by ring
  have hzero : Φ_L f - Φ_R f = 0 := by
    rw [← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (abs_nonneg _)
    let K_bd : ℝ := 2 * C₁ + t * C₂ + 1
    have hK_pos : 0 < K_bd := by positivity
    obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp
      ((L2SubmoduleL1_dense U hZ).closure_eq.symm ▸ Set.mem_univ f) (ε / K_bd) (by positivity)
    have hfg := hΦ_diff_bd f g
    rw [hΦ_eq_core g hg_mem, sub_sub_sub_cancel_right] at hfg
    rw [dist_eq_norm] at hdist
    calc
      |Φ_L f - Φ_R f|
        ≤ (2 * C₁ + t * C₂) * ‖f - g‖ := hfg
      _ ≤ K_bd * ‖f - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < K_bd * (ε / K_bd) := mul_lt_mul_of_pos_left hdist hK_pos
      _ = 0 + ε := by rw [mul_div_cancel₀ _ hK_pos.ne', zero_add]
  have hfin := sub_eq_zero.mp hzero
  change I_psi (langevinDensitySemigroupL1 U hU hZ hK γ hγ t f) - I_psi f =
      ∫ s in (0 : ℝ)..t, I_L (langevinDensitySemigroupL1 U hU hZ hK γ hγ s f) at hfin
  rw [weightedIntegralCLM_L1_apply, weightedIntegralCLM_L1_apply] at hfin
  rw [hfin]
  exact intervalIntegral.integral_congr fun s _ => weightedIntegralCLM_L1_apply _ _ _ _ _

private lemma integral_withDensity_ofReal_Lp
    {μ : Measure P} [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) (hg0 : 0 ≤ᵐ[μ] (g : P → ℝ))
    (b : BoundedContinuousFunction P ℝ) :
    (∫ z, b z ∂(μ.withDensity (fun z => ENNReal.ofReal ((g : P → ℝ) z)))) =
      ∫ z, (g : P → ℝ) z * b z ∂μ := by
  let gm := (Lp.aestronglyMeasurable g).mk (g : P → ℝ)
  have hgm_meas : Measurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hgm_ae : (g : P → ℝ) =ᵐ[μ] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hwd : μ.withDensity (fun z => ENNReal.ofReal ((g : P → ℝ) z)) =
      μ.withDensity (fun z => ENNReal.ofReal (gm z)) :=
    withDensity_congr_ae (hgm_ae.mono fun z hz => congrArg ENNReal.ofReal hz)
  rw [hwd, integral_withDensity_eq_integral_toReal_smul hgm_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hg0, hgm_ae] with z hz0 hz
  dsimp only [Pi.zero_apply] at hz0
  rw [← hz, ENNReal.toReal_ofReal hz0, smul_eq_mul]

private lemma isProbabilityMeasure_withDensity_Lp
    {μ : Measure P} [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) (hg0 : 0 ≤ᵐ[μ] (g : P → ℝ))
    (hg1 : (∫ z, (g : P → ℝ) z ∂μ) = 1) :
    IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal ((g : P → ℝ) z))) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integral_eq_lintegral_of_nonneg_ae hg0 (Lp.aestronglyMeasurable g)
  rw [hg1] at hint
  have hlt : (∫⁻ z, ENNReal.ofReal ((g : P → ℝ) z) ∂μ) < ⊤ := by
    have hle : (∫⁻ z, ENNReal.ofReal ((g : P → ℝ) z) ∂μ) ≤ ∫⁻ z, ‖(g : P → ℝ) z‖ₑ ∂μ := by
      refine lintegral_mono fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)] at hle
    exact lt_of_le_of_lt hle (Lp.memLp g).eLpNorm_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne, ← hint, ENNReal.ofReal_one]

/-- The narrowly continuous curve of Gibbs probability densities `t ↦ (P_t^* f) μ` on `[0, T]`. -/
noncomputable def langevinProbabilityCurve
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {T : ℝ} (_hT : 0 ≤ T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    C(Icc (0 : ℝ) T, ProbabilityMeasure P) :=
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let g_s : Icc (0 : ℝ) T → Lp ℝ 1 μ := fun s =>
    langevinDensitySemigroupL1 U hU hZ hK γ hγ s.1 f
  have hg0 : ∀ s : Icc (0 : ℝ) T, 0 ≤ᵐ[μ] (g_s s : P → ℝ) := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ s.1 hf0
  have hg1 : ∀ s : Icc (0 : ℝ) T, (∫ z, (g_s s : P → ℝ) z ∂μ) = 1 := fun s => by
    dsimp only [g_s]
    rw [integral_langevinDensitySemigroupL1, hf1]
  let curve_fn : Icc (0 : ℝ) T → ProbabilityMeasure P := fun s =>
    ⟨μ.withDensity (fun z => ENNReal.ofReal ((g_s s : P → ℝ) z)),
      isProbabilityMeasure_withDensity_Lp (g_s s) (hg0 s) (hg1 s)⟩
  have hcont : Continuous curve_fn := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro b
    let I_b := weightedIntegralCLM_L1 (μ := μ) b b.continuous.aestronglyMeasurable (norm_nonneg b)
      (Eventually.of_forall fun z =>
        (Real.norm_eq_abs (b z) ▸ b.norm_coe_le_norm z))
    have heq (s : Icc (0 : ℝ) T) :
        (∫ z, b z ∂(curve_fn s : Measure P)) = I_b (g_s s) := by
      change ∫ z, b z ∂(μ.withDensity fun z => ENNReal.ofReal ((g_s s : P → ℝ) z)) = I_b (g_s s)
      rw [integral_withDensity_ofReal_Lp (g_s s) (hg0 s) b, weightedIntegralCLM_L1_apply]
    have hten : Tendsto (fun s : Icc (0 : ℝ) T => I_b (g_s s)) (𝓝 s₀) (𝓝 (I_b (g_s s₀))) :=
      I_b.continuous.continuousAt.tendsto.comp
        (((continuous_langevinDensitySemigroupL1_apply U hU hZ hK γ hγ f).comp
          continuous_subtype_val).continuousAt)
    rw [heq s₀]
    exact hten.congr fun s => (heq s).symm
  ⟨curve_fn, hcont⟩

theorem langevinProbabilityCurve_apply_coe
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (s : Icc (0 : ℝ) T) :
    (langevinProbabilityCurve U hU hZ hK γ hγ hT f hf0 hf1 s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ s.1 f : P → ℝ) z)) := by
  unfold langevinProbabilityCurve
  rfl

end L1AndCurve

end SpaceTimeHWI.Kinetic

end