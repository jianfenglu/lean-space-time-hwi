/-
Li--Lu, arXiv:2611.04831v2, Section 3 (`sec:identity`):
Proposition 3.1 (`thm:exact`), smooth second-derivative identity for the Wasserstein current.
-/
module

public import SpaceTimeHWI.Frozen.GaussianEntropy
public import SpaceTimeHWI.Algebra.MatrixLogDet
public import SpaceTimeHWI.Analysis.ConvexAlexandrov
public import SpaceTimeHWI.Analysis.Semiconvex
public import SpaceTimeHWI.Probability.ConditionalEntropy
public import SpaceTimeHWI.Probability.Gibbs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import SpaceTimeHWI.Probability.Entropy
import SpaceTimeHWI.Probability.StrongConvexTalagrand
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolution of the Wasserstein current (Section 3, Proposition 3.1)

This module formalizes the smooth second-derivative identity for the Wasserstein current
of Li--Lu (`arXiv:2611.04831v2`, Section 3, `sec:identity`, Proposition 3.1 `thm:exact`,
equations `(3.2)`–`(3.13)`):

1. `potentialRemainder`: the Gibbs potential remainder `R_U(q, σ)` (`eq:potential-remainder`).
2. `jacobianMatrix`: matrix representation `G = DT` in the Euclidean orthonormal basis.
3. `condVelDensity`, `condVelMeasure`, `condVelMean`, `condVelCov`: conditional velocity
   density, probability measure, mean `m_x`, and covariance `Σ_x` at spatial point `x`.
4. `exactErrorTarget`, `exactErrorMatrix`, `exactErrorGaussian`, `exactErrorTotal`:
   the three nonnegative error integrals in `E_σ(t)` (`eq:exact-error`).
5. Steps 1–4 (`psi_derivatives`, `velocity_quadratic_moment_identity`,
   `map_orthogonality_identity`, `smooth_transport_entropy_identity`,
   `matrix_cancellation_and_gaussian_decomp`) following TeX lines 634–749.
6. `second_derivative_identity` (**Proposition 3.1**, `thm:exact`, `eq:exact`):
   nonnegativity of all three error integrals and
   `d/dt C_σ(g) + Ent_μ(g) - Ent(σ | μ_X) + R_U(q, σ) + E_σ = 3 Ent_v(g) + ∫ W · ξ dμ`.
7. `smooth_comparison_of_second_derivative_identity` (`eq:smooth-comparison`, TeX lines 751–758):
   under `∇²U ⪰ K I`, `R_U ≥ K D_σ`, yielding the smooth comparison inequality.

As noted in `arXiv:2611.04831v2` lines 838–856, Section 4's finite-action proof is
independent of this smooth route.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Paper
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

section Definitions

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **Potential remainder** `R_U(q, σ)` (`eq:potential-remainder`, TeX line 621):
`∫ q(x) [U(T(x)) - U(x) + ⟪∇U(x), x - T(x)⟫] dμ_X(x)`. -/
@[expose] noncomputable def potentialRemainder
    (U : V → ℝ) (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    (q : V → ℝ) (T : V → V) : ℝ :=
  ∫ x : V, q x * (U (T x) - U x + ⟪gradient U x, x - T x⟫) ∂(gibbsMeasure volume U hZ)

/-- **Wasserstein current** `C_σ(g) = ∫ g(x, v) ⟪v, x - T(x)⟫ dμ` (`eq:exact`, TeX line 619). -/
@[expose] noncomputable def wassersteinCurrent
    (U : V → ℝ) (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    (g : P → ℝ) (T : V → V) : ℝ :=
  ∫ z : P, g z * ⟪z.2, z.1 - T z.1⟫ ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))

/-- The spatial marginal `(∫ v, g(x, v) dκ_v) μ_X` of a probability density on phase space
is a probability measure. -/
theorem isProbabilityMeasure_gibbs_spatial_marginal
    {U : V → ℝ} (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hg_mass : (∫ z : P, g z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    IsProbabilityMeasure ((gibbsMeasure volume U hZ).withDensity
      (fun x => ENNReal.ofReal (∫ v : V, g (x, v) ∂(stdGaussian V)))) := by
  have hmarg := density_marginal_properties hg_m hg_nn hg_mass
  exact isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hmarg.2.1) hmarg.2.2.1

/-- A nonnegative measurable density of integral `1` with respect to `gibbsMeasure volume U hZ`
defines a probability measure. -/
theorem isProbabilityMeasure_gibbs_density
    {U : V → ℝ} (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {s : V → ℝ} (hs_nn : ∀ y : V, 0 ≤ s y)
    (hs_mass : (∫ y : V, s y ∂(gibbsMeasure volume U hZ)) = 1) :
    IsProbabilityMeasure ((gibbsMeasure volume U hZ).withDensity
      (fun y => ENNReal.ofReal (s y))) :=
  isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hs_nn) hs_mass

/-- **Jacobian matrix** `G(x) = DT(x)` in the standard Euclidean orthonormal basis. -/
@[expose] noncomputable def jacobianMatrix (T : V → V) (x : V) : Matrix (Fin d) (Fin d) ℝ :=
  toMatrixEuclidean (fderiv ℝ T x)

/-- Conditional velocity density `h_x(v) = g(x, v) / q(x)` with `h_x = 1` on `{q = 0}`. -/
@[expose] noncomputable def condVelDensity (g : P → ℝ) (x v : V) : ℝ :=
  if (∫ y : V, g (x, y) ∂(stdGaussian V)) = 0 then 1
  else g (x, v) / ∫ y : V, g (x, y) ∂(stdGaussian V)

/-- Conditional velocity measure `h_x κ_v` at spatial point `x`. -/
@[expose] noncomputable def condVelMeasure (g : P → ℝ) (x : V) : Measure V :=
  (stdGaussian V).withDensity (fun v => ENNReal.ofReal (condVelDensity g x v))

/-- Conditional velocity mean `m(x) = ∫ v d(h_x κ_v)`. -/
@[expose] noncomputable def condVelMean (g : P → ℝ) (x : V) : V :=
  ∫ v : V, v ∂(condVelMeasure g x)

/-- Conditional velocity covariance matrix `Σ(x) = ∫ (v - m(x)) ⊗ (v - m(x)) d(h_x κ_v)`. -/
@[expose] noncomputable def condVelCov (g : P → ℝ) (x : V) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ v : V, (v i - condVelMean g x i) * (v j - condVelMean g x j) ∂(condVelMeasure g x)

/-- First nonnegative error integral in `eq:exact-error` (TeX line 626):
`∫ q (∂_t T + G m) · G⁻¹ (∂_t T + G m) dμ_X`. -/
@[expose] noncomputable def exactErrorTarget
    (q : V → ℝ) (G : V → Matrix (Fin d) (Fin d) ℝ) (dtT m : V → V) (μ_X : Measure V) : ℝ :=
  ∫ x : V, q x * (((dtT x).ofLp + (G x) *ᵥ (m x).ofLp) ⬝ᵥ
    ((G x)⁻¹ *ᵥ ((dtT x).ofLp + (G x) *ᵥ (m x).ofLp))) ∂μ_X

/-- Second nonnegative error integral in `eq:exact-error` (TeX line 627):
`∫ q [tr(S G) - d - log det(S G)] dμ_X`. -/
@[expose] noncomputable def exactErrorMatrix
    (q : V → ℝ) (S G : V → Matrix (Fin d) (Fin d) ℝ) (μ_X : Measure V) : ℝ :=
  ∫ x : V, q x * ((S x * G x).trace - (d : ℝ) - Real.log (S x * G x).det) ∂μ_X

/-- Third nonnegative error integral in `eq:exact-error` (TeX line 628):
`2 ∫ q(x) Ent(h_x κ_v | N(m(x), S(x))) dμ_X(x)`. -/
@[expose] noncomputable def exactErrorGaussian
    (q : V → ℝ) (h : V → V → ℝ) (m : V → V) (S : V → Matrix (Fin d) (Fin d) ℝ)
    (μ_X : Measure V) : ℝ :=
  2 * ∫ x : V, q x * (klDiv ((stdGaussian V).withDensity (fun v => ENNReal.ofReal (h x v)))
    (multivariateGaussian (m x) (S x))).toReal ∂μ_X

/-- Total nonnegative error remainder `E_σ` (`eq:exact-error`, TeX lines 624–630). -/
@[expose] noncomputable def exactErrorTotal
    (q : V → ℝ) (G : V → Matrix (Fin d) (Fin d) ℝ) (dtT : V → V)
    (h : V → V → ℝ) (m : V → V) (S : V → Matrix (Fin d) (Fin d) ℝ)
    (μ_X : Measure V) : ℝ :=
  exactErrorTarget q G dtT m μ_X + exactErrorMatrix q S G μ_X + exactErrorGaussian q h m S μ_X

end Definitions

section MatrixHelpers

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma toMatrixEuclidean_apply_mulVec (L : V →L[ℝ] V) (v : V) :
    (L v).ofLp = toMatrixEuclidean L *ᵥ v.ofLp := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : v = ∑ j : Fin d, v j • b j := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  ext i
  simp only [Matrix.mulVec, dotProduct, toMatrixEuclidean_apply]
  symm
  calc
    ∑ j : Fin d, ⟪b i, L (b j)⟫ * v j = ∑ j : Fin d, ⟪b i, v j • L (b j)⟫ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    _ = ⟪b i, ∑ j : Fin d, v j • L (b j)⟫ := (inner_sum _ _ _).symm
    _ = ⟪b i, L (∑ j : Fin d, v j • b j)⟫ := by simp [map_sum]
    _ = ⟪b i, L v⟫ := by rw [← hv]
    _ = L v i := (b.repr_apply_apply (L v) i).symm

private lemma toMatrixEuclidean_id :
    toMatrixEuclidean (ContinuousLinearMap.id ℝ V) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [toMatrixEuclidean_apply]
  simp only [ContinuousLinearMap.id_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, Matrix.one_apply]
  simp [eq_comm]

private lemma toMatrixEuclidean_comp (L₁ L₂ : V →L[ℝ] V) :
    toMatrixEuclidean (L₁.comp L₂) = toMatrixEuclidean L₁ * toMatrixEuclidean L₂ := by
  dsimp only [toMatrixEuclidean]
  have hlin : (L₁.comp L₂).toLinearMap = L₁.toLinearMap * L₂.toLinearMap := rfl
  rw [hlin, LinearMap.toMatrix_mul]

private lemma inner_eq_dotProduct (u v : V) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma self_adjoint_matrix_transpose {φ : V → ℝ} {T : V → V}
    (hφ : ∀ y : V, HasGradientAt φ (T y) y)
    {x : V} (hT : DifferentiableAt ℝ T x) :
    (jacobianMatrix T x)ᵀ = jacobianMatrix T x := by
  ext i j
  dsimp only [jacobianMatrix]
  rw [Matrix.transpose_apply, toMatrixEuclidean_apply, toMatrixEuclidean_apply]
  have hsym := schwarz_symmetry_of_hasGradientAt hφ hT.hasFDerivAt
    (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [real_inner_comm]
  exact hsym

private lemma dotProduct_inv_mulVec_nonneg_of_posDef
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (u : Fin d → ℝ) :
    0 ≤ u ⬝ᵥ (G⁻¹ *ᵥ u) := by
  let w : Fin d → ℝ := G⁻¹ *ᵥ u
  have hu : G *ᵥ w = u := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.one_mulVec]
  calc
    0 ≤ (star w) ⬝ᵥ (G *ᵥ w) := hG.posSemidef.dotProduct_mulVec_nonneg w
    _ = w ⬝ᵥ u := by rw [hu, star_trivial]
    _ = u ⬝ᵥ w := dotProduct_comm w u

private lemma measurable_det_jacobianMatrix (T : V → V) :
    Measurable (fun x : V => (jacobianMatrix T x).det) := by
  have hentry_m (i j : Fin d) : Measurable (fun x : V => jacobianMatrix T x i j) := by
    have heq : (fun x : V => jacobianMatrix T x i j) =
        fun x => ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
          fderiv ℝ T x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫ := by
      funext x
      rw [jacobianMatrix, toMatrixEuclidean_apply]
    rw [heq]
    have hcont : Continuous (fun w : V => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, w⟫) :=
      continuous_const.inner continuous_id
    exact hcont.measurable.comp
      (measurable_fderiv_apply_const (𝕜 := ℝ) (f := T) (EuclideanSpace.basisFun (Fin d) ℝ j))
  have hdet_eq : (fun x : V => (jacobianMatrix T x).det) =
      fun x => ∑ p : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i : Fin d, jacobianMatrix T x (p i) i := by
    funext x
    rw [Matrix.det_apply']
  rw [hdet_eq]
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => hentry_m (p i) i)

end MatrixHelpers

section Step1And2

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **Step 1a** (`eq:derivative`, `eq:expressham`, TeX lines 645–656):
along `ψ t (x, v) = ⟪v, x - T t x⟫` with `T t x = gradient (φ t) x`, the time derivative and
spatial/velocity gradients satisfy
`(∂_t + L_a) ψ = -⟪∇U(x), x - T(x)⟫ + |v|² - ⟪v, ∂_t T(x) + DT(x) v⟫`. -/
theorem psi_derivatives
    (φ₀ : V → ℝ) (T : ℝ → V → V)
    (t₀ : ℝ)
    (hgrad₀ : ∀ x, HasGradientAt φ₀ (T t₀ x) x)
    (dtT : V → V)
    (hT_t : ∀ x, HasDerivAt (fun t => T t x) (dtT x) t₀)
    (hT_x : Differentiable ℝ (T t₀))
    (U : V → ℝ) (x v : V) :
    HasDerivAt (fun t => ⟪v, x - T t x⟫) (-⟪v, dtT x⟫) t₀ ∧
      HasGradientAt (fun y => ⟪v, y - T t₀ y⟫) (v - fderiv ℝ (T t₀) x v) x ∧
      HasGradientAt (fun w => ⟪w, x - T t₀ x⟫) (x - T t₀ x) v ∧
      (deriv (fun t => ⟪v, x - T t x⟫) t₀ +
          ⟪v, gradient (fun y => ⟪v, y - T t₀ y⟫) x⟫ -
          ⟪gradient U x, gradient (fun w => ⟪w, x - T t₀ x⟫) v⟫ =
        -⟪gradient U x, x - T t₀ x⟫ + ‖v‖ ^ 2 -
          ⟪v, dtT x + fderiv ℝ (T t₀) x v⟫) := by
  have hdt : HasDerivAt (fun t => ⟪v, x - T t x⟫) (-⟪v, dtT x⟫) t₀ := by
    have h1 := HasDerivAt.inner ℝ (hasDerivAt_const t₀ v) ((hasDerivAt_const t₀ x).sub (hT_t x))
    convert h1 using 1
    simp
  have hgx : HasGradientAt (fun y => ⟪v, y - T t₀ y⟫) (v - fderiv ℝ (T t₀) x v) x := by
    have hsub : HasFDerivAt (fun y => y - T t₀ y)
        (ContinuousLinearMap.id ℝ V - fderiv ℝ (T t₀) x) x :=
      (hasFDerivAt_id x).sub (hT_x x).hasFDerivAt
    have hinner : HasFDerivAt (fun y => ⟪v, y - T t₀ y⟫)
        ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ V - fderiv ℝ (T t₀) x)) x :=
      (innerSL ℝ v).hasFDerivAt.comp x hsub
    have heq : ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ V - fderiv ℝ (T t₀) x)) =
        InnerProductSpace.toDual ℝ V (v - fderiv ℝ (T t₀) x v) := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_right, inner_sub_left]
      have hsym : ⟪fderiv ℝ (T t₀) x u, v⟫ = ⟪fderiv ℝ (T t₀) x v, u⟫ := by
        have hT_sym := schwarz_symmetry_of_hasGradientAt hgrad₀ (hT_x x).hasFDerivAt u v
        simpa only [real_inner_comm] using hT_sym
      rw [real_inner_comm (fderiv ℝ (T t₀) x u) v, hsym]
    rw [heq] at hinner
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hinner.hasGradientAt
  have hgv : HasGradientAt (fun w => ⟪w, x - T t₀ x⟫) (x - T t₀ x) v := by
    have hfn : (fun w : V => ⟪w, x - T t₀ x⟫) = InnerProductSpace.toDual ℝ V (x - T t₀ x) := by
      funext w
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hderiv : HasFDerivAt (fun w : V => ⟪w, x - T t₀ x⟫)
        (InnerProductSpace.toDual ℝ V (x - T t₀ x)) v := by
      rw [hfn]
      exact (InnerProductSpace.toDual ℝ V (x - T t₀ x)).hasFDerivAt
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hderiv.hasGradientAt
  refine ⟨hdt, hgx, hgv, ?_⟩
  rw [hdt.deriv, hgx.gradient, hgv.gradient, inner_sub_right, inner_add_right,
    real_inner_self_eq_norm_sq]
  ring

private lemma velocity_quadratic_moment_core
    (η : Measure V) [IsProbabilityMeasure η]
    (hη2 : Integrable (fun v : V => ‖v‖ ^ 2) η)
    (L : V →L[ℝ] V) :
    let m : V := ∫ v : V, v ∂η
    let S : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ v : V, (v i - m i) * (v j - m j) ∂η
    Integrable (fun v : V => ⟪v, L v⟫) η ∧
      (∫ v : V, ⟪v, L v⟫ ∂η) = ⟪m, L m⟫ + (S * toMatrixEuclidean L).trace := by
  intro m S
  have hv1 : Integrable (fun v : V => v) η := by
    refine ((integrable_const (1 : ℝ)).add hη2).mono' aestronglyMeasurable_id ?_
    filter_upwards with v
    dsimp only [Pi.add_apply, id_eq]
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have hcoord1 (i : Fin d) : Integrable (fun v : V => v i) η := by
    have hi_eq : (fun v : V => v i) = fun v => (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) v := by
      funext v; simp only [innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hi_eq]
    exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hv1
  have hm_coord (i : Fin d) : (∫ v : V, v i ∂η) = m i := by
    calc
      ∫ v : V, v i ∂η = ∫ v : V, ⟪EuclideanSpace.single i (1 : ℝ), v⟫ ∂η := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      _ = ⟪EuclideanSpace.single i (1 : ℝ), m⟫ := integral_inner hv1 _
      _ = m i := by rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have hcoord_sq (i j : Fin d) : Integrable (fun v : V => v i * v j) η := by
    refine hη2.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, EuclideanSpace.norm_sq_eq]
    have hi : |v i| ^ 2 ≤ ∑ k : Fin d, ‖v k‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ i)
    have hj : |v j| ^ 2 ≤ ∑ k : Fin d, ‖v k‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ j)
    calc
      |v i * v j| = |v i| * |v j| := abs_mul _ _
      _ ≤ (|v i| ^ 2 + |v j| ^ 2) / 2 := by nlinarith [sq_nonneg (|v i| - |v j|)]
      _ ≤ ∑ k : Fin d, ‖v k‖ ^ 2 := by linarith
  have hS_entry (i j : Fin d) : S i j = (∫ v : V, v i * v j ∂η) - m i * m j := by
    dsimp only [S]
    have hexp : (fun v : V => (v i - m i) * (v j - m j)) =
        fun v : V => v i * v j - m i * v j - m j * v i + m i * m j := by
      funext v; ring
    have hi1 : Integrable (fun v : V => v i * v j - m i * v j) η :=
      (hcoord_sq i j).sub ((hcoord1 j).const_mul (m i))
    have hi2 : Integrable (fun v : V => v i * v j - m i * v j - m j * v i) η :=
      hi1.sub ((hcoord1 i).const_mul (m j))
    rw [hexp, integral_add hi2 (integrable_const _), integral_sub hi1 ((hcoord1 i).const_mul _),
      integral_sub (hcoord_sq i j) ((hcoord1 j).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hm_coord i, hm_coord j]
    ring
  let M : Matrix (Fin d) (Fin d) ℝ := toMatrixEuclidean L
  have hpt_sum (v : V) :
      ⟪v, L v⟫ = ∑ i : Fin d, ∑ j : Fin d, M i j * (v i * v j) := by
    rw [inner_eq_dotProduct, toMatrixEuclidean_apply_mulVec]
    simp only [M, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hL_int : Integrable (fun v : V => ⟪v, L v⟫) η := by
    have hsum_int : Integrable (fun v : V => ∑ i : Fin d, ∑ j : Fin d, M i j * (v i * v j)) η :=
      integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => (hcoord_sq i j).const_mul (M i j)
    refine hsum_int.congr (Eventually.of_forall fun v => (hpt_sum v).symm)
  have hS_sym (i j : Fin d) : S i j = S j i := by
    dsimp only [S]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    ring
  have hmain_eq : (∫ v : V, ⟪v, L v⟫ ∂η) = ⟪m, L m⟫ + (S * M).trace := by
    have h1 : (fun v : V => ⟪v, L v⟫) = fun v : V => ∑ i : Fin d, ∑ j : Fin d, M i j * (v i * v j) :=
      funext hpt_sum
    rw [h1, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hcoord_sq i j).const_mul (M i j)]
    simp_rw [integral_finsetSum Finset.univ fun j _ => (hcoord_sq _ j).const_mul _,
      integral_const_mul]
    have hsplit : ∀ i j : Fin d, M i j * ∫ v : V, v i * v j ∂η =
        M i j * (m i * m j) + M i j * S i j := by
      intro i j; rw [hS_entry i j]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hm_part : (∑ i : Fin d, ∑ j : Fin d, M i j * (m i * m j)) = ⟪m, L m⟫ := by
      rw [hpt_sum m]
    have htr_part : (∑ i : Fin d, ∑ j : Fin d, M i j * S i j) = (S * M).trace := by
      rw [Matrix.trace_mul_comm]
      dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hS_sym i j, mul_comm]
    rw [hm_part, htr_part]
  exact ⟨hL_int, hmain_eq⟩

/-- **Step 1b** (`eq:current-velocity-moments`, TeX lines 670–675):
for any probability measure `η` on `V` with finite second moment, mean `m = ∫ v dη`, and
covariance `S i j = ∫ (v_i - m_i)(v_j - m_j) dη`, and any continuous linear operator
`L : V →L[ℝ] V`, `∫ ⟪v, L v⟫ dη = ⟪m, L m⟫ + (S * toMatrixEuclidean L).trace`.
Taking `L = id` yields `∫ ‖v‖² dη = ‖m‖² + S.trace`. -/
theorem velocity_quadratic_moment_identity
    (η : Measure V) [IsProbabilityMeasure η]
    (hη2 : Integrable (fun v : V => ‖v‖ ^ 2) η)
    (L : V →L[ℝ] V) :
    let m : V := ∫ v : V, v ∂η
    let S : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ v : V, (v i - m i) * (v j - m j) ∂η
    Integrable (fun v : V => ⟪v, L v⟫) η ∧
      (∫ v : V, ⟪v, L v⟫ ∂η) = ⟪m, L m⟫ + (S * toMatrixEuclidean L).trace ∧
      (∫ v : V, ‖v‖ ^ 2 ∂η) = ‖m‖ ^ 2 + S.trace := by
  intro m S
  obtain ⟨hL_int, hmain_eq⟩ := velocity_quadratic_moment_core η hη2 L
  obtain ⟨_, hid_eq⟩ := velocity_quadratic_moment_core η hη2 (ContinuousLinearMap.id ℝ V)
  have hnorm_eq : (∫ v : V, ‖v‖ ^ 2 ∂η) = ‖m‖ ^ 2 + S.trace := by
    have hpt : (fun v : V => ‖v‖ ^ 2) = fun v => ⟪v, ContinuousLinearMap.id ℝ V v⟫ := by
      funext v; simp
    rw [hpt]
    change (∫ v : V, ⟪v, ContinuousLinearMap.id ℝ V v⟫ ∂η) =
      ⟪m, ContinuousLinearMap.id ℝ V m⟫ +
        (S * toMatrixEuclidean (ContinuousLinearMap.id ℝ V)).trace at hid_eq
    rw [toMatrixEuclidean_id, Matrix.mul_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] at hid_eq
    exact hid_eq
  exact ⟨hL_int, hmain_eq, hnorm_eq⟩

/-- **Step 2** (`eq:map-orthogonality`, TeX lines 688–708):
writing `f = φ_dt ∘ T₀⁻¹` where `T₀ = ∇φ₀` is a diffeomorphism and `∇φ_dt = ∂_t T`, we have
`∇f(T₀ x) = G(x)⁻¹ ∂_t T(x)`, so pushforward orthogonality
`∫ q ⟪∇f(T₀), ∂_t T + G m⟫ dμ_X = 0` yields `∫ q ⟪m, ∂_t T + G m⟫ dμ_X = exactErrorTarget`. -/
theorem map_orthogonality_identity
    {q : V → ℝ} {μ_X : Measure V}
    {φ₀ : V → ℝ} {T₀ T₀_inv : V → V}
    (hφ₀ : ∀ x : V, HasGradientAt φ₀ (T₀ x) x)
    (hT₀_diff : Differentiable ℝ T₀)
    (hInv_left : ∀ x : V, T₀_inv (T₀ x) = x)
    (hInv_diff : ∀ x : V, DifferentiableAt ℝ T₀_inv (T₀ x))
    (hG_posDef : ∀ x : V, (jacobianMatrix T₀ x).PosDef)
    {φ_dt : V → ℝ} {dtT : V → V}
    (hφ_dt : ∀ x : V, HasGradientAt φ_dt (dtT x) x)
    (m : V → V)
    (horth_int : Integrable (fun x : V =>
      q x * ⟪gradient (φ_dt ∘ T₀_inv) (T₀ x), dtT x + fderiv ℝ T₀ x (m x)⟫) μ_X)
    (horth : (∫ x : V,
      q x * ⟪gradient (φ_dt ∘ T₀_inv) (T₀ x), dtT x + fderiv ℝ T₀ x (m x)⟫ ∂μ_X) = 0)
    (hm_int : Integrable (fun x : V => q x * ⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫) μ_X) :
    (∫ x : V, q x * ⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ ∂μ_X) =
      exactErrorTarget q (jacobianMatrix T₀) dtT m μ_X := by
  let G : V → Matrix (Fin d) (Fin d) ℝ := jacobianMatrix T₀
  have hG_inv (x : V) :
      toMatrixEuclidean (fderiv ℝ T₀_inv (T₀ x)) = (G x)⁻¹ := by
    have hid_deriv : fderiv ℝ (T₀_inv ∘ T₀) x = ContinuousLinearMap.id ℝ V := by
      have heq : T₀_inv ∘ T₀ = id := funext hInv_left
      rw [heq]
      exact (hasFDerivAt_id x).fderiv
    have hcomp : (fderiv ℝ T₀_inv (T₀ x)).comp (fderiv ℝ T₀ x) = ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp x (hInv_diff x) (hT₀_diff x)]
      exact hid_deriv
    have hmat := congrArg toMatrixEuclidean hcomp
    rw [toMatrixEuclidean_comp, toMatrixEuclidean_id] at hmat
    exact (Matrix.inv_eq_left_inv hmat).symm
  have hG_inv_sym (x : V) : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by
    have hG_sym : (G x)ᵀ = G x := self_adjoint_matrix_transpose hφ₀ (hT₀_diff x)
    rw [Matrix.transpose_nonsing_inv, hG_sym]
  have hgrad_f (x : V) :
      (gradient (φ_dt ∘ T₀_inv) (T₀ x)).ofLp = (G x)⁻¹ *ᵥ (dtT x).ofLp := by
    have hf_deriv : HasFDerivAt (φ_dt ∘ T₀_inv)
        ((innerSL ℝ (dtT x)).comp (fderiv ℝ T₀_inv (T₀ x))) (T₀ x) := by
      have h1 : HasFDerivAt φ_dt (innerSL ℝ (dtT x)) (T₀_inv (T₀ x)) := by
        rw [hInv_left x]
        exact (hφ_dt x).hasFDerivAt
      exact h1.comp (T₀ x) (hInv_diff x).hasFDerivAt
    have hgrad_eq : ∀ u : V, ⟪gradient (φ_dt ∘ T₀_inv) (T₀ x), u⟫ =
        ((G x)⁻¹ *ᵥ (dtT x).ofLp) ⬝ᵥ u.ofLp := by
      intro u
      have hfg := hf_deriv.differentiableAt.hasGradientAt
      have hval : ⟪gradient (φ_dt ∘ T₀_inv) (T₀ x), u⟫ = ⟪dtT x, fderiv ℝ T₀_inv (T₀ x) u⟫ := by
        have huniq := hfg.hasFDerivAt.unique hf_deriv
        have hlin := congrArg (fun L : V →L[ℝ] ℝ => L u) huniq
        simpa only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply] using hlin
      rw [hval, inner_eq_dotProduct, toMatrixEuclidean_apply_mulVec, hG_inv x,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_inv_sym x]
    ext i
    have h0 := hgrad_eq (EuclideanSpace.basisFun (Fin d) ℝ i)
    rw [inner_eq_dotProduct] at h0
    have hbasis : (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp = Pi.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    simpa only [hbasis, dotProduct_single, mul_one] using h0
  have hpt_id (x : V) :
      ⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ +
        ⟪gradient (φ_dt ∘ T₀_inv) (T₀ x), dtT x + fderiv ℝ T₀ x (m x)⟫ =
      ((dtT x).ofLp + (G x) *ᵥ (m x).ofLp) ⬝ᵥ
        ((G x)⁻¹ *ᵥ ((dtT x).ofLp + (G x) *ᵥ (m x).ofLp)) := by
    let v : Fin d → ℝ := (dtT x).ofLp + (G x) *ᵥ (m x).ofLp
    have hv_eq : (dtT x + fderiv ℝ T₀ x (m x)).ofLp = v := by
      dsimp only [v, G, jacobianMatrix]
      simp [toMatrixEuclidean_apply_mulVec]
    have hG_inv_vec : (G x)⁻¹ *ᵥ v = (G x)⁻¹ *ᵥ (dtT x).ofLp + (m x).ofLp := by
      dsimp only [v]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (G x) (isUnit_iff_ne_zero.mpr (hG_posDef x).det_pos.ne'),
        Matrix.one_mulVec]
    rw [inner_eq_dotProduct, inner_eq_dotProduct, hv_eq, hgrad_f x,
      dotProduct_comm v ((G x)⁻¹ *ᵥ v), hG_inv_vec, add_dotProduct,
      dotProduct_comm ((m x).ofLp) v, dotProduct_comm ((G x)⁻¹ *ᵥ (dtT x).ofLp) v]
    ring
  have hadd := (integral_add hm_int horth_int).symm
  rw [horth, add_zero] at hadd
  rw [hadd]
  dsimp only [exactErrorTarget]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_add, hpt_id x]

end Step1And2

section Step3And4

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **Step 3** (`eq:transport-entropy`, TeX lines 713–725):
if a differentiable injective map `T₀` with positive Jacobian determinant `(G x).det > 0`
pushes `q μ_X` to `σ = s μ_X`, then
`Ent_{μ_X}(q) - Ent(σ | μ_X) + R_U(q, σ) = ∫ q [log det G + ⟪∇U, x - T₀⟫] dμ_X`. -/
theorem smooth_transport_entropy_identity
    {U : V → ℝ} (hU_meas : Measurable U)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {q s : V → ℝ}
    (hq_m : Measurable q) (hq_nn : ∀ x : V, 0 ≤ q x) (hq_mass : ∫ x : V, q x ∂(gibbsMeasure volume U hZ) = 1)
    (hs_m : Measurable s) (hs_nn : ∀ y : V, 0 ≤ s y) (hs_mass : ∫ y : V, s y ∂(gibbsMeasure volume U hZ) = 1)
    {T₀ : V → V}
    (hT₀_diff : Differentiable ℝ T₀)
    (hT₀_inj : Function.Injective T₀)
    (hG_pos : ∀ x : V, 0 < (jacobianMatrix T₀ x).det)
    (hpush : ((gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (q x))).map T₀ =
      (gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
    (hkl_q : klDiv ((gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (q x)))
      (gibbsMeasure volume U hZ) ≠ ⊤)
    (hkl_s : klDiv ((gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
      (gibbsMeasure volume U hZ) ≠ ⊤)
    (hqU_int : Integrable (fun x : V => q x * U x) (gibbsMeasure volume U hZ))
    (hqUT_int : Integrable (fun x : V => q x * U (T₀ x)) (gibbsMeasure volume U hZ))
    (hq_force_int : Integrable (fun x : V => q x * ⟪gradient U x, x - T₀ x⟫)
      (gibbsMeasure volume U hZ)) :
    Integrable (fun x : V => q x * Real.log (jacobianMatrix T₀ x).det) (gibbsMeasure volume U hZ) ∧
      (klDiv ((gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (q x)))
          (gibbsMeasure volume U hZ)).toReal -
        (klDiv ((gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
          (gibbsMeasure volume U hZ)).toReal +
        potentialRemainder U hZ q T₀ =
      ∫ x : V, q x * (Real.log (jacobianMatrix T₀ x).det + ⟪gradient U x, x - T₀ x⟫)
        ∂(gibbsMeasure volume U hZ) := by
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let Z_x : ℝ := ∫ x : V, Real.exp (-U x)
  have hZ_pos : 0 < Z_x := gibbs_partition_pos hZ
  let w_X : V → ℝ := fun x => Real.exp (-U x) / Z_x
  have hw_pos : ∀ x : V, 0 < w_X x := fun x => gibbs_density_pos hZ x
  have hw_m : Measurable w_X := ((measurable_neg.comp hU_meas).exp).div_const Z_x
  let ν_x : Measure V := μ_X.withDensity (fun x => ENNReal.ofReal (q x))
  let σ : Measure V := μ_X.withDensity (fun y => ENNReal.ofReal (s y))
  let _hν_prob : IsProbabilityMeasure ν_x :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hq_nn) hq_mass
  let _hσ_prob : IsProbabilityMeasure σ :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hs_nn) hs_mass
  have hμX_wd : μ_X = (volume : Measure V).withDensity (fun x => ENNReal.ofReal (w_X x)) := rfl
  have hν_wd : ν_x = (volume : Measure V).withDensity (fun x => ENNReal.ofReal (q x * w_X x)) := by
    dsimp only [ν_x]
    rw [hμX_wd, ← withDensity_mul _ hw_m.ennreal_ofReal hq_m.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hw_pos x).le, mul_comm]
  have hσ_wd : σ = (volume : Measure V).withDensity (fun y => ENNReal.ofReal (s y * w_X y)) := by
    dsimp only [σ]
    rw [hμX_wd, ← withDensity_mul _ hw_m.ennreal_ofReal hs_m.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hw_pos y).le, mul_comm]
  have hset_eq : ∀ E : Set V, MeasurableSet E → (volume : Measure V) E < ∞ →
      ∫⁻ x in E, ENNReal.ofReal (q x * w_X x) ∂volume =
        ∫⁻ x in E, ENNReal.ofReal (s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det) ∂volume := by
    intro E hE_meas _
    have hf'_E : ∀ x ∈ E, HasFDerivWithinAt T₀ (fderiv ℝ T₀ x) E x := fun x _ =>
      (hT₀_diff x).hasFDerivAt.hasFDerivWithinAt
    have hImg_meas : MeasurableSet (T₀ '' E) :=
      measurable_image_of_fderivWithin hE_meas hf'_E hT₀_inj.injOn
    have hpre : T₀ ⁻¹' (T₀ '' E) = E := hT₀_inj.preimage_image E
    have hLHS : ν_x E = ∫⁻ x in E, ENNReal.ofReal (q x * w_X x) ∂volume := by
      rw [hν_wd, withDensity_apply _ hE_meas]
    have hRHS : ν_x (T₀ ⁻¹' (T₀ '' E)) =
        ∫⁻ x in E, ENNReal.ofReal (s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det) ∂volume := by
      calc
        ν_x (T₀ ⁻¹' (T₀ '' E)) = (ν_x.map T₀) (T₀ '' E) :=
            (Measure.map_apply hT₀_diff.continuous.measurable hImg_meas).symm
        _ = σ (T₀ '' E) := by rw [hpush]
        _ = ∫⁻ y in T₀ '' E, ENNReal.ofReal (s y * w_X y) ∂volume := by
            rw [hσ_wd, withDensity_apply _ hImg_meas]
        _ = ∫⁻ x in E, ENNReal.ofReal |(fderiv ℝ T₀ x).toLinearMap.det| *
              ENNReal.ofReal (s (T₀ x) * w_X (T₀ x)) ∂volume :=
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE_meas hf'_E
              hT₀_inj.injOn (fun y => ENNReal.ofReal (s y * w_X y))
        _ = ∫⁻ x in E, ENNReal.ofReal (s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det) ∂volume := by
            refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            have hdet_eq : (fderiv ℝ T₀ x).toLinearMap.det = (jacobianMatrix T₀ x).det :=
              (det_toMatrixEuclidean (fderiv ℝ T₀ x)).symm
            rw [hdet_eq, abs_of_nonneg (hG_pos x).le, ← ENNReal.ofReal_mul (hG_pos x).le, mul_comm]
    rw [← hLHS, ← hRHS, hpre]
  have hLHS_m : AEMeasurable (fun x => ENNReal.ofReal (q x * w_X x)) volume :=
    (hq_m.mul hw_m).ennreal_ofReal.aemeasurable
  have hdet_m : Measurable (fun x : V => (jacobianMatrix T₀ x).det) :=
    measurable_det_jacobianMatrix T₀
  have hT₀_m : Measurable T₀ := hT₀_diff.continuous.measurable
  have hRHS_m : AEMeasurable
      (fun x => ENNReal.ofReal (s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det)) volume :=
    (((hs_m.comp hT₀_m).mul (hw_m.comp hT₀_m)).mul hdet_m).ennreal_ofReal.aemeasurable
  have heq_vol := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hLHS_m hRHS_m hset_eq
  have hν_ac_μX : ν_x ≪ μ_X := withDensity_absolutelyContinuous _ _
  have hμX_ac_vol : μ_X ≪ volume := gibbsMeasure_absolutelyContinuous hZ
  have hν_ac_vol : ν_x ≪ volume := hν_ac_μX.trans hμX_ac_vol
  have heq_ν : (fun x => ENNReal.ofReal (q x * w_X x)) =ᵐ[ν_x]
      fun x => ENNReal.ofReal (s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det) :=
    hν_ac_vol.ae_eq heq_vol
  have hq_pos : ∀ᵐ x ∂ν_x, 0 < q x := by
    let Nq : Set V := {x | q x ≤ 0}
    have hNq_meas : MeasurableSet Nq := measurableSet_le hq_m measurable_const
    have hNq_zero : ν_x Nq = 0 := by
      rw [withDensity_apply _ hNq_meas]
      have hcongr : ∫⁻ x in Nq, ENNReal.ofReal (q x) ∂μ_X = ∫⁻ _ in Nq, (0 : ℝ≥0∞) ∂μ_X :=
        setLIntegral_congr_fun hNq_meas fun x hx => ENNReal.ofReal_of_nonpos hx
      rw [hcongr]
      simp
    have hnot : ∀ᵐ x ∂ν_x, ¬ (q x ≤ 0) := ae_iff.mpr (by simpa [Nq] using hNq_zero)
    exact hnot.mono fun x hx => lt_of_not_ge hx
  have hlog_ae : (fun x => Real.log (jacobianMatrix T₀ x).det) =ᵐ[ν_x]
      fun x => Real.log (q x) - Real.log (s (T₀ x)) - U x + U (T₀ x) := by
    filter_upwards [heq_ν, hq_pos] with x heq hqpos
    have h1 : q x * w_X x = s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det := by
      have htr := congrArg ENNReal.toReal heq
      have hnn1 : 0 ≤ q x * w_X x := mul_nonneg (hq_nn x) (hw_pos x).le
      have hnn2 : 0 ≤ s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det :=
        mul_nonneg (mul_nonneg (hs_nn (T₀ x)) (hw_pos (T₀ x)).le) (hG_pos x).le
      simpa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] using htr
    have hprod_pos : 0 < s (T₀ x) * w_X (T₀ x) * (jacobianMatrix T₀ x).det := by
      rw [← h1]
      exact mul_pos hqpos (hw_pos x)
    have hs_pos : 0 < s (T₀ x) :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hprod_pos (hG_pos x).le) (hw_pos (T₀ x)).le
    have hexp_eq : q x * Real.exp (-U x) =
        s (T₀ x) * Real.exp (-U (T₀ x)) * (jacobianMatrix T₀ x).det := by
      dsimp only [w_X] at h1
      field_simp [hZ_pos.ne'] at h1 ⊢
      linarith
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_mul hqpos.ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hs_pos (Real.exp_pos _)).ne' (hG_pos x).ne',
      Real.log_mul hs_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
    linarith
  have hq_log_μX : Integrable (fun x => q x * Real.log (q x)) μ_X :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hq_m.aemeasurable
      (Eventually.of_forall hq_nn) hq_mass).mp hkl_q
  have hs_log_μX : Integrable (fun y => s y * Real.log (s y)) μ_X :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hs_m.aemeasurable
      (Eventually.of_forall hs_nn) hs_mass).mp hkl_s
  have hlog_q_ν : Integrable (fun x => Real.log (q x)) ν_x := by
    rw [integrable_withDensity_iff_integrable_smul₀' hq_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hq_log_μX.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hlog_s_σ : Integrable (fun y => Real.log (s y)) σ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hs_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hs_log_μX.congr (Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hs_nn y), smul_eq_mul]
  have hpush' : ν_x.map T₀ = σ := hpush
  have hlog_s_T_ν : Integrable (fun x => Real.log (s (T₀ x))) ν_x := by
    have hlog_s_map : Integrable (fun y => Real.log (s y)) (ν_x.map T₀) := hpush' ▸ hlog_s_σ
    exact (integrable_map_measure hlog_s_map.aestronglyMeasurable hT₀_m.aemeasurable).mp hlog_s_map
  have hU_ν : Integrable U ν_x := by
    rw [integrable_withDensity_iff_integrable_smul₀' hq_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hqU_int.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hUT_ν : Integrable (fun x => U (T₀ x)) ν_x := by
    rw [integrable_withDensity_iff_integrable_smul₀' hq_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hqUT_int.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hlog_det_ν : Integrable (fun x => Real.log (jacobianMatrix T₀ x).det) ν_x :=
    (((hlog_q_ν.sub hlog_s_T_ν).sub hU_ν).add hUT_ν).congr hlog_ae.symm
  have hlog_det_μX : Integrable (fun x => q x * Real.log (jacobianMatrix T₀ x).det) μ_X := by
    have h1 := hlog_det_ν
    rw [integrable_withDensity_iff_integrable_smul₀' hq_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  refine ⟨hlog_det_μX, ?_⟩
  have hEnt_q : (klDiv ν_x μ_X).toReal = ∫ x : V, Real.log (q x) ∂ν_x := by
    dsimp only [ν_x]
    rw [toReal_klDiv_withDensity_ofReal hq_m.aemeasurable (Eventually.of_forall hq_nn) hq_mass hkl_q,
      integral_withDensity_eq_integral_toReal_smul hq_m.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hEnt_s : (klDiv σ μ_X).toReal = ∫ x : V, Real.log (s (T₀ x)) ∂ν_x := by
    have hσ_int : ∫ y : V, s y * Real.log (s y) ∂μ_X = ∫ y : V, Real.log (s y) ∂σ := by
      dsimp only [σ]
      rw [integral_withDensity_eq_integral_toReal_smul hs_m.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [ENNReal.toReal_ofReal (hs_nn y), smul_eq_mul]
    have hlog_s_map : Integrable (fun y => Real.log (s y)) (ν_x.map T₀) := hpush' ▸ hlog_s_σ
    dsimp only [σ]
    rw [toReal_klDiv_withDensity_ofReal hs_m.aemeasurable (Eventually.of_forall hs_nn) hs_mass hkl_s,
      hσ_int, ← hpush']
    exact integral_map hT₀_m.aemeasurable hlog_s_map.aestronglyMeasurable
  have hU_eq : ∫ x : V, q x * U x ∂μ_X = ∫ x : V, U x ∂ν_x := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hUT_eq : ∫ x : V, q x * U (T₀ x) ∂μ_X = ∫ x : V, U (T₀ x) ∂ν_x := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hdet_eq : ∫ x : V, q x * Real.log (jacobianMatrix T₀ x).det ∂μ_X =
      ∫ x : V, Real.log (jacobianMatrix T₀ x).det ∂ν_x := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  have hpot_split : potentialRemainder U hZ q T₀ =
      (∫ x : V, q x * U (T₀ x) ∂μ_X) - (∫ x : V, q x * U x ∂μ_X) +
        ∫ x : V, q x * ⟪gradient U x, x - T₀ x⟫ ∂μ_X := by
    dsimp only [potentialRemainder]
    have hpt : (fun x : V => q x * (U (T₀ x) - U x + ⟪gradient U x, x - T₀ x⟫)) =
        fun x => (q x * U (T₀ x) - q x * U x) + q x * ⟪gradient U x, x - T₀ x⟫ := by
      funext x; ring
    have hsub_pot : Integrable (fun x : V => q x * U (T₀ x) - q x * U x) μ_X :=
      hqUT_int.sub hqU_int
    rw [hpt, integral_add hsub_pot hq_force_int, integral_sub hqUT_int hqU_int]
  have hlog_eq_ν : ∫ x : V, Real.log (jacobianMatrix T₀ x).det ∂ν_x =
      (∫ x : V, Real.log (q x) ∂ν_x) - (∫ x : V, Real.log (s (T₀ x)) ∂ν_x) -
        (∫ x : V, U x ∂ν_x) + ∫ x : V, U (T₀ x) ∂ν_x := by
    have hsub1 : Integrable (fun x : V => Real.log (q x) - Real.log (s (T₀ x))) ν_x :=
      hlog_q_ν.sub hlog_s_T_ν
    have hsub2 : Integrable (fun x : V => Real.log (q x) - Real.log (s (T₀ x)) - U x) ν_x :=
      hsub1.sub hU_ν
    rw [integral_congr_ae hlog_ae, integral_add hsub2 hUT_ν,
      integral_sub hsub1 hU_ν, integral_sub hlog_q_ν hlog_s_T_ν]
  have hadd_rhs : (∫ x : V, q x * (Real.log (jacobianMatrix T₀ x).det + ⟪gradient U x, x - T₀ x⟫) ∂μ_X) =
      (∫ x : V, q x * Real.log (jacobianMatrix T₀ x).det ∂μ_X) +
        ∫ x : V, q x * ⟪gradient U x, x - T₀ x⟫ ∂μ_X := by
    simp_rw [mul_add]
    exact integral_add hlog_det_μX hq_force_int
  change (klDiv ν_x μ_X).toReal - (klDiv σ μ_X).toReal + potentialRemainder U hZ q T₀ =
    ∫ x : V, q x * (Real.log (jacobianMatrix T₀ x).det + ⟪gradient U x, x - T₀ x⟫) ∂μ_X
  rw [hEnt_q, hEnt_s, hpot_split, hadd_rhs, hUT_eq, hU_eq, hdet_eq, hlog_eq_ν]
  ring

/-- **Step 4 pointwise identity** (`eq:matrix-cancellation`, TeX lines 733–743):
combining matrix cancellation with sealed **Lemma 2.1** (`gaussian_entropy_decomposition`). -/
theorem matrix_cancellation_and_gaussian_decomp
    (η : Measure V) [IsProbabilityMeasure η]
    (hη2 : Integrable (fun v : V => ‖v‖ ^ 2) η)
    (hη_kl : klDiv η (stdGaussian V) ≠ ⊤)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    let m : V := ∫ v : V, v ∂η
    let S : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ v : V, (v i - m i) * (v j - m j) ∂η
    S.PosDef ∧ klDiv η (multivariateGaussian m S) ≠ ⊤ ∧
      0 ≤ (S * G).trace - (d : ℝ) - Real.log (S * G).det ∧
      0 ≤ (klDiv η (multivariateGaussian m S)).toReal ∧
      (‖m‖ ^ 2 + S.trace - (S * G).trace + Real.log G.det =
        2 * (klDiv η (stdGaussian V)).toReal -
          2 * (klDiv η (multivariateGaussian m S)).toReal -
          ((S * G).trace - (d : ℝ) - Real.log (S * G).det)) := by
  intro m S
  obtain ⟨hS_pos, hkl_mv, hdecomp⟩ := gaussian_entropy_decomposition η hη2 hη_kl
  have hlog_bd : (d : ℝ) + Real.log S.det + Real.log G.det ≤ (S * G).trace := by
    simpa only [Fintype.card_fin] using card_add_log_det_add_log_det_le_trace_mul hS_pos hG
  have hlog_mul : Real.log (S * G).det = Real.log S.det + Real.log G.det := by
    rw [Matrix.det_mul, Real.log_mul hS_pos.det_pos.ne' hG.det_pos.ne']
  have hmat_nn : 0 ≤ (S * G).trace - (d : ℝ) - Real.log (S * G).det := by
    rw [hlog_mul]; linarith
  have hkl_nn : 0 ≤ (klDiv η (multivariateGaussian m S)).toReal := ENNReal.toReal_nonneg
  refine ⟨hS_pos, hkl_mv, hmat_nn, hkl_nn, ?_⟩
  rw [hlog_mul]
  linarith [hdecomp]

end Step3And4

section Proposition31

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma fiber_second_moment_identities
    (μ_X : Measure V) [SFinite μ_X]
    {g : P → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hg_mass : (∫ z : P, g z ∂(μ_X.prod (stdGaussian V))) = 1)
    (hg_v2_μ : Integrable (fun z : P => g z * ‖z.2‖ ^ 2) (μ_X.prod (stdGaussian V)))
    (T₀ : V → V) (dtT : V → V)
    (hg_gv_G : Integrable (fun z : P => g z * ⟪z.2, dtT z.1 + fderiv ℝ T₀ z.1 z.2⟫)
      (μ_X.prod (stdGaussian V))) :
    let q : V → ℝ := fun x => ∫ v : V, g (x, v) ∂(stdGaussian V)
    let m : V → V := condVelMean g
    let S : V → Matrix (Fin d) (Fin d) ℝ := condVelCov g
    let G : V → Matrix (Fin d) (Fin d) ℝ := jacobianMatrix T₀
    (Integrable (fun x : V => q x * (‖m x‖ ^ 2 + (S x).trace)) μ_X ∧
      (∫ z : P, g z * ‖z.2‖ ^ 2 ∂(μ_X.prod (stdGaussian V))) =
        ∫ x : V, q x * (‖m x‖ ^ 2 + (S x).trace) ∂μ_X) ∧
    ((∫ z : P, g z * ⟪z.2, dtT z.1 + fderiv ℝ T₀ z.1 z.2⟫ ∂(μ_X.prod (stdGaussian V))) =
      ∫ x : V, q x * (⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace) ∂μ_X) := by
  intro q m S G
  let κ : Measure V := stdGaussian V
  have hg_int_ae : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g (x, v)) κ :=
    (integrable_of_integral_eq_one hg_mass).prod_right_ae
  have hfiber_v2_ae : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g (x, v) * ‖v‖ ^ 2) κ :=
    hg_v2_μ.prod_right_ae
  have hhm : Measurable (fun z : P => condVelDensity g z.1 z.2) :=
    conditional_density_measurable hg_m
  have hhm_x (x : V) : Measurable (fun v : V => condVelDensity g x v) :=
    hhm.comp measurable_prodMk_left
  have hhn : ∀ z : P, 0 ≤ condVelDensity g z.1 z.2 :=
    conditional_density_nonneg hg_nn
  have hh1 : ∀ x : V, ∫ v : V, condVelDensity g x v ∂κ = 1 :=
    integral_conditional_density
  have hη_prob (x : V) : IsProbabilityMeasure (condVelMeasure g x) :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall fun v => hhn (x, v)) (hh1 x)
  have hη_v2 : ∀ x : V, q x ≠ 0 → Integrable (fun v : V => g (x, v) * ‖v‖ ^ 2) κ →
      Integrable (fun v : V => ‖v‖ ^ 2) (condVelMeasure g x) := by
    intro x hqx hgx
    dsimp only [condVelMeasure]
    rw [integrable_withDensity_iff_integrable_smul₀' (hhm_x x).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hpt : (fun v : V => (ENNReal.ofReal (condVelDensity g x v)).toReal • ‖v‖ ^ 2) =
        fun v => (q x)⁻¹ * (g (x, v) * ‖v‖ ^ 2) := by
      funext v
      rw [ENNReal.toReal_ofReal (hhn (x, v)), smul_eq_mul]
      simp only [condVelDensity, q, hqx, ↓reduceIte]
      ring
    rw [hpt]
    exact hgx.const_mul (q x)⁻¹
  have hnorm_sq :
      Integrable (fun x : V => q x * (‖m x‖ ^ 2 + (S x).trace)) μ_X ∧
      (∫ z : P, g z * ‖z.2‖ ^ 2 ∂(μ_X.prod κ)) =
        ∫ x : V, q x * (‖m x‖ ^ 2 + (S x).trace) ∂μ_X := by
    have hint_m : Integrable (fun x : V => ∫ v : V, g (x, v) * ‖v‖ ^ 2 ∂κ) μ_X :=
      hg_v2_μ.integral_prod_left
    have hae_eq : (fun x : V => ∫ v : V, g (x, v) * ‖v‖ ^ 2 ∂κ) =ᵐ[μ_X]
        fun x => q x * (‖m x‖ ^ 2 + (S x).trace) := by
      filter_upwards [hg_int_ae, hfiber_v2_ae] with x hgx hgv2
      by_cases hqx : q x = 0
      · have hg0_ae : (fun v : V => g (x, v)) =ᵐ[κ] fun _ => 0 :=
          (integral_eq_zero_iff_of_nonneg (fun v => hg_nn (x, v)) hgx).mp hqx
        have hz_ae : (fun v : V => g (x, v) * ‖v‖ ^ 2) =ᵐ[κ] fun _ => 0 :=
          hg0_ae.mono fun v hv => by simp [hv]
        rw [integral_congr_ae hz_ae, integral_zero, hqx, zero_mul]
      · have hmom := velocity_quadratic_moment_identity (condVelMeasure g x) (hη_v2 x hqx hgv2)
          (ContinuousLinearMap.id ℝ V)
        have hη_eq : (∫ v : V, ‖v‖ ^ 2 ∂(condVelMeasure g x)) =
            (q x)⁻¹ * ∫ v : V, g (x, v) * ‖v‖ ^ 2 ∂κ := by
          dsimp only [condVelMeasure]
          rw [integral_withDensity_eq_integral_toReal_smul (hhm_x x).ennreal_ofReal
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          have hpt : (fun v : V => (ENNReal.ofReal (condVelDensity g x v)).toReal • ‖v‖ ^ 2) =
              fun v => (q x)⁻¹ * (g (x, v) * ‖v‖ ^ 2) := by
            funext v
            rw [ENNReal.toReal_ofReal (hhn (x, v)), smul_eq_mul]
            simp only [condVelDensity, q, hqx, ↓reduceIte]
            ring
          rw [hpt, integral_const_mul]
        have hmul := congrArg (fun r => q x * r) (hmom.2.2.symm.trans hη_eq)
        rw [← mul_assoc, mul_inv_cancel₀ hqx, one_mul] at hmul
        exact hmul.symm
    refine ⟨hint_m.congr hae_eq, ?_⟩
    rw [integral_prod _ hg_v2_μ]
    exact integral_congr_ae hae_eq
  have hcur_vel :
      (∫ z : P, g z * ⟪z.2, dtT z.1 + fderiv ℝ T₀ z.1 z.2⟫ ∂(μ_X.prod κ)) =
        ∫ x : V, q x * (⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace) ∂μ_X := by
    have hae_eq : (fun x : V => ∫ v : V, g (x, v) * ⟪v, dtT x + fderiv ℝ T₀ x v⟫ ∂κ) =ᵐ[μ_X]
        fun x => q x * (⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace) := by
      filter_upwards [hg_int_ae, hfiber_v2_ae, hg_gv_G.prod_right_ae] with x hgx hgv2 _
      by_cases hqx : q x = 0
      · have hg0_ae : (fun v : V => g (x, v)) =ᵐ[κ] fun _ => 0 :=
          (integral_eq_zero_iff_of_nonneg (fun v => hg_nn (x, v)) hgx).mp hqx
        have hz_ae : (fun v : V => g (x, v) * ⟪v, dtT x + fderiv ℝ T₀ x v⟫) =ᵐ[κ] fun _ => 0 :=
          hg0_ae.mono fun v hv => by simp [hv]
        rw [integral_congr_ae hz_ae, integral_zero, hqx, zero_mul]
      · have hηx2 := hη_v2 x hqx hgv2
        have hη_lin : Integrable (fun v : V => v) (condVelMeasure g x) := by
          refine ((integrable_const (1 : ℝ)).add hηx2).mono' aestronglyMeasurable_id ?_
          filter_upwards with v
          dsimp only [Pi.add_apply, id_eq]
          nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
        have h1 : Integrable (fun v : V => ⟪v, dtT x⟫) (condVelMeasure g x) :=
          hη_lin.inner_const (dtT x)
        have h1_val : (∫ v : V, ⟪v, dtT x⟫ ∂(condVelMeasure g x)) = ⟪m x, dtT x⟫ := by
          rw [integral_congr_ae (Eventually.of_forall fun v => real_inner_comm (dtT x) v),
            integral_inner hη_lin (dtT x), real_inner_comm]
          rfl
        have hmom := velocity_quadratic_moment_identity (condVelMeasure g x) hηx2 (fderiv ℝ T₀ x)
        have hsum_val : (∫ v : V, ⟪v, dtT x + fderiv ℝ T₀ x v⟫ ∂(condVelMeasure g x)) =
            ⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace := by
          have hpt : (fun v : V => ⟪v, dtT x + fderiv ℝ T₀ x v⟫) =
              fun v => ⟪v, dtT x⟫ + ⟪v, fderiv ℝ T₀ x v⟫ := by
            funext v; rw [inner_add_right]
          rw [hpt, integral_add h1 hmom.1, h1_val, hmom.2.1]
          change ⟪m x, dtT x⟫ + (⟪m x, fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace) =
            ⟪m x, dtT x + fderiv ℝ T₀ x (m x)⟫ + (S x * G x).trace
          rw [inner_add_right]
          ring
        have hη_eq : (∫ v : V, ⟪v, dtT x + fderiv ℝ T₀ x v⟫ ∂(condVelMeasure g x)) =
            (q x)⁻¹ * ∫ v : V, g (x, v) * ⟪v, dtT x + fderiv ℝ T₀ x v⟫ ∂κ := by
          dsimp only [condVelMeasure]
          rw [integral_withDensity_eq_integral_toReal_smul (hhm_x x).ennreal_ofReal
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          have hpt : (fun v : V => (ENNReal.ofReal (condVelDensity g x v)).toReal •
              ⟪v, dtT x + fderiv ℝ T₀ x v⟫) =
              fun v => (q x)⁻¹ * (g (x, v) * ⟪v, dtT x + fderiv ℝ T₀ x v⟫) := by
            funext v
            rw [ENNReal.toReal_ofReal (hhn (x, v)), smul_eq_mul]
            simp only [condVelDensity, q, hqx, ↓reduceIte]
            ring
          rw [hpt, integral_const_mul]
        have hmul := congrArg (fun r => q x * r) (hsum_val.symm.trans hη_eq)
        rw [← mul_assoc, mul_inv_cancel₀ hqx, one_mul] at hmul
        exact hmul.symm
    rw [integral_prod _ hg_gv_G]
    exact integral_congr_ae hae_eq
  exact ⟨hnorm_sq, hcur_vel⟩

private lemma conditional_kl_integrability
    (μ_X : Measure V) [IsProbabilityMeasure μ_X]
    {g : P → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hg_mass : (∫ z : P, g z ∂(μ_X.prod (stdGaussian V))) = 1)
    (hkl_g : klDiv ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g z)))
      (μ_X.prod (stdGaussian V)) ≠ ⊤) :
    let κ : Measure V := stdGaussian V
    let ν : Measure P := (μ_X.prod κ).withDensity (fun z => ENNReal.ofReal (g z))
    let q : V → ℝ := fun x => ∫ v : V, g (x, v) ∂κ
    klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) μ_X ≠ ⊤ ∧
      (klDiv ν (μ_X.prod κ)).toReal =
        (klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) μ_X).toReal +
          (klDiv ν (ν.fst.prod κ)).toReal ∧
      (∀ᵐ x ∂ν.fst, klDiv (condVelMeasure g x) κ ≠ ⊤) ∧
      (klDiv ν (ν.fst.prod κ)).toReal =
        ∫ x : V, q x * (klDiv (condVelMeasure g x) κ).toReal ∂μ_X ∧
      Integrable (fun x : V => q x * (klDiv (condVelMeasure g x) κ).toReal) μ_X := by
  intro κ ν q
  have hmarg := density_marginal_properties hg_m hg_nn hg_mass
  have hq_m : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hq_nn : ∀ x : V, 0 ≤ q x := hmarg.2.1
  have hq_mass : ∫ x : V, q x ∂μ_X = 1 := hmarg.2.2.1
  have hν_fst : ν.fst = μ_X.withDensity (fun x => ENNReal.ofReal (q x)) := hmarg.2.2.2
  have _hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hg_nn) hg_mass
  have _hνx_prob : IsProbabilityMeasure (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hq_nn) hq_mass
  have hhm : Measurable (fun z : P => condVelDensity g z.1 z.2) :=
    conditional_density_measurable hg_m
  have hhn : ∀ z : P, 0 ≤ condVelDensity g z.1 z.2 :=
    conditional_density_nonneg hg_nn
  have hh1 : ∀ x : V, ∫ v : V, condVelDensity g x v ∂(stdGaussian V) = 1 :=
    integral_conditional_density
  have hsplit_kl := klDiv_prod_ne_top_iff.mp hkl_g
  have hkl_q : klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) μ_X ≠ ⊤ := by
    rw [← hν_fst]; exact hsplit_kl.1
  have hkl_decomp : (klDiv ν (μ_X.prod κ)).toReal =
      (klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) μ_X).toReal +
        (klDiv ν (ν.fst.prod κ)).toReal := by
    rw [toReal_klDiv_prod_eq_fst_add hkl_g]
    congr 1
    rw [hν_fst]
  let klFiber : V → ℝ≥0∞ := fun x => klDiv (condVelMeasure g x) (stdGaussian V)
  have hklFiber_m : Measurable klFiber :=
    measurable_fiber_klDiv_of_normalized_density (κ := stdGaussian V)
      (f := fun z : P => condVelDensity g z.1 z.2) hhm hhn hh1
  have hkl_v_eq : klDiv ν (ν.fst.prod κ) = ∫⁻ x : V, ENNReal.ofReal (q x) * klFiber x ∂μ_X := by
    dsimp only [klFiber, condVelMeasure, condVelDensity, q, ν]
    exact klDiv_conditional_eq_lintegral_fiber (μ := μ_X) (κ := κ) hg_m hg_nn hg_mass
  have hkl_v_lt : (∫⁻ x : V, ENNReal.ofReal (q x) * klFiber x ∂μ_X) < ⊤ := by
    rw [← hkl_v_eq]; exact hsplit_kl.2.lt_top
  have hkl_fiber_ae_νx : ∀ᵐ x ∂ν.fst, klFiber x ≠ ⊤ := by
    have hlt_fst : (∫⁻ x : V, klFiber x ∂ν.fst) < ⊤ := by
      rw [hν_fst, lintegral_withDensity_eq_lintegral_mul μ_X hq_m.ennreal_ofReal hklFiber_m]
      exact hkl_v_lt
    exact (ae_lt_top hklFiber_m hlt_fst.ne).mono fun x hx => hx.ne
  have hqkl_ae : ∀ᵐ x ∂μ_X, ENNReal.ofReal (q x) * klFiber x < ⊤ :=
    ae_lt_top (hq_m.ennreal_ofReal.mul hklFiber_m) hkl_v_lt.ne
  have hqkl_ofReal : (fun x : V => ENNReal.ofReal (q x) * klFiber x) =ᵐ[μ_X]
      fun x => ENNReal.ofReal (q x * (klFiber x).toReal) := by
    filter_upwards [hqkl_ae] with x hx
    by_cases hqx : q x = 0
    · simp [hqx]
    · have hqpos : 0 < q x := lt_of_le_of_ne (hq_nn x) (Ne.symm hqx)
      have hfx : klFiber x ≠ ⊤ := by
        intro htop
        rw [htop] at hx
        have hne0 : ENNReal.ofReal (q x) ≠ 0 := (ENNReal.ofReal_pos.mpr hqpos).ne'
        rw [ENNReal.mul_top hne0] at hx
        exact (lt_irrefl ⊤) hx
      rw [ENNReal.ofReal_mul (hq_nn x), ENNReal.ofReal_toReal hfx]
  have hlint_ofReal : (∫⁻ x : V, ENNReal.ofReal (q x * (klFiber x).toReal) ∂μ_X) =
      klDiv ν (ν.fst.prod κ) := by
    rw [hkl_v_eq]
    exact (lintegral_congr_ae hqkl_ofReal).symm
  have hqkl_m : Measurable (fun x : V => q x * (klFiber x).toReal) :=
    hq_m.mul hklFiber_m.ennreal_toReal
  have hint_f : Integrable (fun x : V => q x * (klFiber x).toReal) μ_X := by
    have hlt : ∫⁻ x : V, ENNReal.ofReal (q x * (klFiber x).toReal) ∂μ_X < ⊤ := by
      rw [hlint_ofReal]; exact hsplit_kl.2.lt_top
    exact ⟨hqkl_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg)]
      exact hlt⟩
  have heq_r : (klDiv ν (ν.fst.prod κ)).toReal = ∫ x : V, q x * (klFiber x).toReal ∂μ_X := by
    rw [← hlint_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint_f
      (Eventually.of_forall fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg)]
  exact ⟨hkl_q, hkl_decomp, hkl_fiber_ae_νx, heq_r, hint_f⟩

private lemma conditional_v2_fiber_integrable
    (μ_X : Measure V) [SFinite μ_X]
    {g : P → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hg_v2 : Integrable (fun z : P => ‖z.2‖ ^ 2)
      ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g z)))) :
    let κ : Measure V := stdGaussian V
    let q : V → ℝ := fun x => ∫ v : V, g (x, v) ∂κ
    Integrable (fun z : P => g z * ‖z.2‖ ^ 2) (μ_X.prod κ) ∧
      (∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
        Integrable (fun v : V => ‖v‖ ^ 2) (condVelMeasure g x)) := by
  intro κ q
  have hq_m : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hhm : Measurable (fun z : P => condVelDensity g z.1 z.2) :=
    conditional_density_measurable hg_m
  have hhm_x (x : V) : Measurable (fun v : V => condVelDensity g x v) :=
    hhm.comp measurable_prodMk_left
  have hhn : ∀ z : P, 0 ≤ condVelDensity g z.1 z.2 :=
    conditional_density_nonneg hg_nn
  have hg_v2_μ : Integrable (fun z : P => g z * ‖z.2‖ ^ 2) (μ_X.prod κ) := by
    have h1 := hg_v2
    rw [integrable_withDensity_iff_integrable_smul₀' hg_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp [ENNReal.toReal_ofReal (hg_nn z), smul_eq_mul]
  have hfiber_v2_ae_μX : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g (x, v) * ‖v‖ ^ 2) κ :=
    hg_v2_μ.prod_right_ae
  have hq_pos_ae_νx : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))), 0 < q x := by
    let Nq : Set V := {x | q x ≤ 0}
    have hNq_meas : MeasurableSet Nq := measurableSet_le hq_m measurable_const
    have hNq_zero : (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) Nq = 0 := by
      rw [withDensity_apply _ hNq_meas]
      have hcongr : ∫⁻ x in Nq, ENNReal.ofReal (q x) ∂μ_X = ∫⁻ _ in Nq, (0 : ℝ≥0∞) ∂μ_X :=
        setLIntegral_congr_fun hNq_meas fun x hx => ENNReal.ofReal_of_nonpos hx
      rw [hcongr]
      simp
    exact (ae_iff.mpr (by simpa [Nq] using hNq_zero)).mono fun x hx => lt_of_not_ge hx
  have hνx_ac_μX : μ_X.withDensity (fun x => ENNReal.ofReal (q x)) ≪ μ_X :=
    withDensity_absolutelyContinuous _ _
  have hη_v2_ae_νx : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      Integrable (fun v : V => ‖v‖ ^ 2) (condVelMeasure g x) := by
    filter_upwards [hνx_ac_μX.ae_le hfiber_v2_ae_μX, hq_pos_ae_νx] with x hgx hqx
    dsimp only [condVelMeasure]
    rw [integrable_withDensity_iff_integrable_smul₀' (hhm_x x).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hqx' : (∫ y : V, g (x, y) ∂(stdGaussian V)) ≠ 0 := hqx.ne'
    have hpt : (fun v : V => (ENNReal.ofReal (condVelDensity g x v)).toReal • ‖v‖ ^ 2) =
        fun v => (q x)⁻¹ * (g (x, v) * ‖v‖ ^ 2) := by
      funext v
      rw [ENNReal.toReal_ofReal (hhn (x, v)), smul_eq_mul]
      dsimp only [condVelDensity, q, κ]
      rw [ite_eq_right hqx']
      ring
    rw [hpt]
    exact hgx.const_mul (q x)⁻¹
  exact ⟨hg_v2_μ, hη_v2_ae_νx⟩

private lemma vel_norm_sq_integrable_of_klDiv
    (μ_X : Measure V) [IsProbabilityMeasure μ_X]
    {g : P → ℝ} (_hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hg_mass : (∫ z : P, g z ∂(μ_X.prod (stdGaussian V))) = 1)
    (hkl_g : klDiv ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g z)))
      (μ_X.prod (stdGaussian V)) ≠ ⊤) :
    Integrable (fun z : P => ‖z.2‖ ^ 2)
      ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g z))) := by
  let κ : Measure V := stdGaussian V
  let ν : Measure P := (μ_X.prod κ).withDensity (fun z => ENNReal.ofReal (g z))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hg_nn) hg_mass
  let ν_pm : ProbabilityMeasure P := ⟨ν, hν_prob⟩
  have hkl_v_lt : klDiv (ν_pm : Measure P) (((ν_pm : Measure P).fst).prod κ) < ⊤ :=
    (klDiv_prod_ne_top_iff.mp hkl_g).2.lt_top
  exact (lintegral_vel_norm_sq_le_of_klDiv hkl_v_lt).1

private lemma measurable_det_condVelCov
    {g : P → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z) :
    Measurable (fun x : V => (condVelCov g x).det) := by
  let κ : Measure V := stdGaussian V
  have hhm : Measurable (fun z : P => condVelDensity g z.1 z.2) :=
    conditional_density_measurable hg_m
  have hhn : ∀ z : P, 0 ≤ condVelDensity g z.1 z.2 :=
    conditional_density_nonneg hg_nn
  have hm_x (x : V) : Measurable (fun v : V => ENNReal.ofReal (condVelDensity g x v)) :=
    (hhm.comp measurable_prodMk_left).ennreal_ofReal
  have hm_mean : Measurable (condVelMean g) := by
    have heq : condVelMean g = fun x : V => ∫ v : V, condVelDensity g x v • v ∂κ := by
      funext x
      dsimp only [condVelMean, condVelMeasure]
      rw [integral_withDensity_eq_integral_toReal_smul (hm_x x)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hhn (x, v))]
    rw [heq]
    have hsm : StronglyMeasurable (fun z : P => condVelDensity g z.1 z.2 • z.2) :=
      (hhm.smul measurable_snd).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hentry_m (i j : Fin d) : Measurable (fun x : V => condVelCov g x i j) := by
    have heq : (fun x : V => condVelCov g x i j) = fun x : V =>
        ∫ v : V, condVelDensity g x v * ((v i - condVelMean g x i) * (v j - condVelMean g x j)) ∂κ := by
      funext x
      dsimp only [condVelCov, condVelMeasure]
      rw [integral_withDensity_eq_integral_toReal_smul (hm_x x)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hhn (x, v)), smul_eq_mul]
    rw [heq]
    have hproj (k : Fin d) : Measurable (fun v : V => v k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).measurable
    have hm_integrand : Measurable (fun z : P =>
        condVelDensity g z.1 z.2 *
          ((z.2 i - condVelMean g z.1 i) * (z.2 j - condVelMean g z.1 j))) :=
      hhm.mul ((((hproj i).comp measurable_snd).sub ((hproj i).comp (hm_mean.comp measurable_fst))).mul
        (((hproj j).comp measurable_snd).sub ((hproj j).comp (hm_mean.comp measurable_fst))))
    exact hm_integrand.stronglyMeasurable.integral_prod_right'.measurable
  have hdet_eq : (fun x : V => (condVelCov g x).det) = fun x =>
      ∑ p : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i : Fin d, condVelCov g x (p i) i := by
    funext x; rw [Matrix.det_apply']
  rw [hdet_eq]
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => hentry_m (p i) i)

private lemma integrable_q_mul_log_det_condVelCov
    {μ_X : Measure V} {g : P → ℝ} (q : V → ℝ)
    (hg_m : Measurable g) (hg_nn : ∀ z : P, 0 ≤ g z)
    (hq_m : Measurable q) (hq_nn : ∀ x : V, 0 ≤ q x) (hq_mass : ∫ x : V, q x ∂μ_X = 1)
    (hkl_fiber_ae : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      klDiv (condVelMeasure g x) (stdGaussian V) ≠ ⊤)
    (hη_v2_ae : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      Integrable (fun v : V => ‖v‖ ^ 2) (condVelMeasure g x))
    (hη_prob : ∀ x : V, IsProbabilityMeasure (condVelMeasure g x))
    (hkl_v_int : Integrable (fun x : V =>
      q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) μ_X)
    (hnorm_sq_int : Integrable (fun x : V =>
      q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace)) μ_X) :
    Integrable (fun x : V => q x * Real.log (condVelCov g x).det) μ_X := by
  have hm_det : Measurable (fun x : V => (condVelCov g x).det) :=
    measurable_det_condVelCov hg_m hg_nn
  have hm_fun : AEStronglyMeasurable (fun x : V => q x * Real.log (condVelCov g x).det) μ_X :=
    (hq_m.mul (Real.measurable_log.comp hm_det)).aestronglyMeasurable
  have h1_posDef : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    simpa only [Matrix.diagonal_one] using
      Matrix.PosDef.diagonal (fun _ : Fin d => (zero_lt_one : (0 : ℝ) < 1))
  have hae_νx : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      (condVelCov g x).PosDef ∧
      2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal -
        2 * (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal =
        ‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace - (d : ℝ) - Real.log (condVelCov g x).det := by
    filter_upwards [hη_v2_ae, hkl_fiber_ae] with x hx2 hxkl
    have hdec := gaussian_entropy_decomposition (condVelMeasure g x) hx2 hxkl
    exact ⟨hdec.1, hdec.2.2⟩
  have hae_μX : ∀ᵐ x ∂μ_X, q x ≠ 0 →
      (condVelCov g x).PosDef ∧
      2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal -
        2 * (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal =
        ‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace - (d : ℝ) - Real.log (condVelCov g x).det := by
    have h := (ae_withDensity_iff hq_m.ennreal_ofReal).mp hae_νx
    filter_upwards [h] with x hx hqx
    exact hx (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hq_nn x) (Ne.symm hqx))).ne'
  have hdom_int : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) +
        q x * (d : ℝ) + q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace)) μ_X :=
    ((hkl_v_int.const_mul 2).add ((integrable_of_integral_eq_one hq_mass).mul_const (d : ℝ))).add
      hnorm_sq_int
  refine hdom_int.mono' hm_fun ?_
  filter_upwards [hae_μX] with x hx
  by_cases hqx : q x = 0
  · simp [hqx]
  · obtain ⟨hS_pos, hdecomp⟩ := hx hqx
    have hup_mat : (d : ℝ) + Real.log (condVelCov g x).det + Real.log (1 : Matrix (Fin d) (Fin d) ℝ).det ≤
        (condVelCov g x * 1).trace := by
      simpa only [Fintype.card_fin] using card_add_log_det_add_log_det_le_trace_mul hS_pos h1_posDef
    rw [Matrix.det_one, Real.log_one, add_zero, Matrix.mul_one] at hup_mat
    have hlog_up : Real.log (condVelCov g x).det ≤ ‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace := by
      linarith [sq_nonneg ‖condVelMean g x‖, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have htr_nn : 0 ≤ (condVelCov g x).trace := by
      dsimp only [Matrix.trace, Matrix.diag]
      exact Finset.sum_nonneg fun i _ => integral_nonneg fun v => mul_self_nonneg _
    have hkl_mv_nn : 0 ≤ (klDiv (condVelMeasure g x)
        (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal :=
      ENNReal.toReal_nonneg
    have hlog_low : -(2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal + (d : ℝ)) ≤
        Real.log (condVelCov g x).det := by
      linarith [sq_nonneg ‖condVelMean g x‖]
    have habs_log : |Real.log (condVelCov g x).det| ≤
        2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal + (d : ℝ) +
          (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h0 : 0 ≤ ‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace := by positivity
        linarith
      · have h0 : 0 ≤ 2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal + (d : ℝ) := by
          have : 0 ≤ (klDiv (condVelMeasure g x) (stdGaussian V)).toReal := ENNReal.toReal_nonneg
          positivity
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
    have hmul := mul_le_mul_of_nonneg_left habs_log (hq_nn x)
    linarith

private lemma exact_error_nonneg_and_cancellation
    {μ_X : Measure V} {g : P → ℝ} (q : V → ℝ) (G : V → Matrix (Fin d) (Fin d) ℝ)
    (dtT : V → V)
    (hq_m : Measurable q) (hq_nn : ∀ x : V, 0 ≤ q x) (hq_mass : ∫ x : V, q x ∂μ_X = 1)
    (hG_posDef : ∀ x : V, (G x).PosDef)
    (hkl_fiber_ae : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      klDiv (condVelMeasure g x) (stdGaussian V) ≠ ⊤)
    (hη_v2_ae : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      Integrable (fun v : V => ‖v‖ ^ 2) (condVelMeasure g x))
    (hη_prob : ∀ x : V, IsProbabilityMeasure (condVelMeasure g x))
    (hkl_v_int : Integrable (fun x : V =>
      q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) μ_X)
    (hnorm_sq_int : Integrable (fun x : V =>
      q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace)) μ_X)
    (hq_trSG_int : Integrable (fun x : V => q x * (condVelCov g x * G x).trace) μ_X)
    (hq_logdetG_int : Integrable (fun x : V => q x * Real.log (G x).det) μ_X)
    (hq_logdetS_int : Integrable (fun x : V => q x * Real.log (condVelCov g x).det) μ_X) :
    0 ≤ exactErrorTarget q G dtT (condVelMean g) μ_X ∧
      0 ≤ exactErrorMatrix q (condVelCov g) G μ_X ∧
      0 ≤ exactErrorGaussian q (condVelDensity g) (condVelMean g) (condVelCov g) μ_X ∧
      0 ≤ exactErrorTotal q G dtT (condVelDensity g) (condVelMean g) (condVelCov g) μ_X ∧
      (∫ x : V, q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) ∂μ_X) -
          (∫ x : V, q x * (condVelCov g x * G x).trace ∂μ_X) +
          (∫ x : V, q x * Real.log (G x).det ∂μ_X) =
        2 * (∫ x : V, q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal ∂μ_X) -
          exactErrorGaussian q (condVelDensity g) (condVelMean g) (condVelCov g) μ_X -
          exactErrorMatrix q (condVelCov g) G μ_X := by
  have hstep4_ae_νx : ∀ᵐ x ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x))),
      (condVelCov g x).PosDef ∧
        klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x)) ≠ ⊤ ∧
        0 ≤ (condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det ∧
        0 ≤ (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal ∧
        (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace - (condVelCov g x * G x).trace +
            Real.log (G x).det =
          2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal -
            2 * (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal -
            ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det)) := by
    filter_upwards [hη_v2_ae, hkl_fiber_ae] with x hx2 hxkl
    exact matrix_cancellation_and_gaussian_decomp (condVelMeasure g x) hx2 hxkl (hG_posDef x)
  have hstep4_ae_μX_core : ∀ᵐ x ∂μ_X, q x ≠ 0 →
      (condVelCov g x).PosDef ∧
        klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x)) ≠ ⊤ ∧
        0 ≤ (condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det ∧
        0 ≤ (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal ∧
        (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace - (condVelCov g x * G x).trace +
            Real.log (G x).det =
          2 * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal -
            2 * (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal -
            ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det)) := by
    have hae_μX := (ae_withDensity_iff hq_m.ennreal_ofReal).mp hstep4_ae_νx
    filter_upwards [hae_μX] with x hx hqx
    exact hx (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hq_nn x) (Ne.symm hqx))).ne'
  have hmat_ae_id : (fun x : V =>
        q x * ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det)) =ᵐ[μ_X]
      fun x => q x * (condVelCov g x * G x).trace - q x * (d : ℝ) -
        (q x * Real.log (condVelCov g x).det + q x * Real.log (G x).det) := by
    filter_upwards [hstep4_ae_μX_core] with x hx
    by_cases hqx : q x = 0
    · simp [hqx]
    · obtain ⟨hSpos, _⟩ := hx hqx
      rw [Matrix.det_mul, Real.log_mul hSpos.det_pos.ne' (hG_posDef x).det_pos.ne']
      ring
  have hq_d_int : Integrable (fun x : V => q x * (d : ℝ)) μ_X :=
    (integrable_of_integral_eq_one hq_mass).mul_const (d : ℝ)
  have hq_tr_sub_d : Integrable (fun x : V => q x * (condVelCov g x * G x).trace - q x * (d : ℝ)) μ_X :=
    hq_trSG_int.sub hq_d_int
  have hq_logs_sum : Integrable (fun x : V => q x * Real.log (condVelCov g x).det + q x * Real.log (G x).det) μ_X :=
    hq_logdetS_int.add hq_logdetG_int
  have hE_mat_int : Integrable (fun x : V =>
      q x * ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det)) μ_X :=
    (hq_tr_sub_d.sub hq_logs_sum).congr hmat_ae_id.symm
  have hE_target_nn : 0 ≤ exactErrorTarget q G dtT (condVelMean g) μ_X :=
    integral_nonneg fun x => mul_nonneg (hq_nn x) (dotProduct_inv_mulVec_nonneg_of_posDef (hG_posDef x) _)
  have hE_mat_nn : 0 ≤ exactErrorMatrix q (condVelCov g) G μ_X := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hstep4_ae_μX_core] with x hx
    by_cases hqx : q x = 0
    · simp [hqx]
    · exact mul_nonneg (hq_nn x) (hx hqx).2.2.1
  have hE_gauss_nn : 0 ≤ exactErrorGaussian q (condVelDensity g) (condVelMean g) (condVelCov g) μ_X :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg)
  have hE_total_nn : 0 ≤ exactErrorTotal q G dtT (condVelDensity g) (condVelMean g) (condVelCov g) μ_X :=
    add_nonneg (add_nonneg hE_target_nn hE_mat_nn) hE_gauss_nn
  have hgauss_ae_id : (fun x : V => 2 * (q x *
        (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal)) =ᵐ[μ_X]
      fun x => 2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) + q x * (condVelCov g x * G x).trace -
        q x * Real.log (G x).det -
        q x * ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det) := by
    filter_upwards [hstep4_ae_μX_core] with x hx
    by_cases hqx : q x = 0
    · simp [hqx]
    · have hpt := (hx hqx).2.2.2.2
      have hmul := congrArg (fun r => q x * r) hpt
      linarith
  have h2kl_int : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal)) μ_X :=
    hkl_v_int.const_mul 2
  have hg_step1 : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace)) μ_X :=
    h2kl_int.sub hnorm_sq_int
  have hg_step2 : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) + q x * (condVelCov g x * G x).trace) μ_X :=
    hg_step1.add hq_trSG_int
  have hg_step3 : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) + q x * (condVelCov g x * G x).trace -
        q x * Real.log (G x).det) μ_X :=
    hg_step2.sub hq_logdetG_int
  have hE_gauss_int' : Integrable (fun x : V => 2 * (q x *
      (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal)) μ_X :=
    (hg_step3.sub hE_mat_int).congr hgauss_ae_id.symm
  have hE_gauss_int : Integrable (fun x : V => q x *
      (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal) μ_X := by
    simpa only [inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] using hE_gauss_int'.const_mul (2⁻¹ : ℝ)
  have hpt_comb : (fun x : V =>
      q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) -
        q x * (condVelCov g x * G x).trace + q x * Real.log (G x).det) =ᵐ[μ_X]
      fun x => 2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        2 * (q x * (klDiv (condVelMeasure g x)
          (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal) -
        q x * ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det) := by
    filter_upwards [hgauss_ae_id] with x hx
    linarith
  have hsub_t : Integrable (fun x : V =>
      q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) - q x * (condVelCov g x * G x).trace) μ_X :=
    hnorm_sq_int.sub hq_trSG_int
  have hint1 : (∫ x : V, q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) ∂μ_X) -
      (∫ x : V, q x * (condVelCov g x * G x).trace ∂μ_X) +
      (∫ x : V, q x * Real.log (G x).det ∂μ_X) =
      ∫ x : V, (q x * (‖condVelMean g x‖ ^ 2 + (condVelCov g x).trace) -
        q x * (condVelCov g x * G x).trace + q x * Real.log (G x).det) ∂μ_X := by
    rw [integral_add hsub_t hq_logdetG_int, integral_sub hnorm_sq_int hq_trSG_int]
  have h2gauss_int : Integrable (fun x : V => 2 * (q x *
      (klDiv (condVelMeasure g x) (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal)) μ_X :=
    hE_gauss_int.const_mul 2
  have h2sub_int : Integrable (fun x : V =>
      2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        2 * (q x * (klDiv (condVelMeasure g x)
          (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal)) μ_X :=
    h2kl_int.sub h2gauss_int
  have hint2 : (∫ x : V, (2 * (q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal) -
        2 * (q x * (klDiv (condVelMeasure g x)
          (multivariateGaussian (condVelMean g x) (condVelCov g x))).toReal) -
        q x * ((condVelCov g x * G x).trace - (d : ℝ) - Real.log (condVelCov g x * G x).det)) ∂μ_X) =
      2 * (∫ x : V, q x * (klDiv (condVelMeasure g x) (stdGaussian V)).toReal ∂μ_X) -
        exactErrorGaussian q (condVelDensity g) (condVelMean g) (condVelCov g) μ_X -
        exactErrorMatrix q (condVelCov g) G μ_X := by
    rw [integral_sub h2sub_int hE_mat_int, integral_sub h2kl_int h2gauss_int,
      integral_const_mul, integral_const_mul]
    rfl
  refine ⟨hE_target_nn, hE_mat_nn, hE_gauss_nn, hE_total_nn, ?_⟩
  rw [hint1, integral_congr_ae hpt_comb, hint2]

/-- **Proposition 3.1** (`thm:exact`, Second-derivative identity, TeX lines 611–630):
along a smooth controlled kinetic path `g` with current `W` and diffeomorphic optimal maps
`T t` (with `T t₀ = ∇φ₀`) pushing `q_t μ_X` to `σ = s μ_X`:
1. Each of the three error integrals in `E_σ` (`exactErrorTarget`, `exactErrorMatrix`,
   `exactErrorGaussian`) and their total `exactErrorTotal` is nonnegative.
2. At `t₀`, `d/dt C_σ(g_t)|_{t₀} + Ent_μ(g_{t₀}) - Ent(σ | μ_X) + R_U(q, σ) + E_σ = 3 Ent_v(g_{t₀}) + ∫ W_{t₀} · ξ dμ`. -/
theorem second_derivative_identity
    {U : V → ℝ} (hU_meas : Measurable U)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {g : ℝ → P → ℝ} (t₀ : ℝ)
    (hkl_g : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
      (fun z => ENNReal.ofReal (g t₀ z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤)
    {s : V → ℝ} (hs_m : Measurable s) (hs_nn : ∀ y : V, 0 ≤ s y)
    (hs_mass : (∫ y : V, s y ∂(gibbsMeasure volume U hZ)) = 1)
    (hkl_s : klDiv ((gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
      (gibbsMeasure volume U hZ) ≠ ⊤)
    {φ₀ : V → ℝ} {T : ℝ → V → V}
    (hgrad₀ : ∀ x, HasGradientAt φ₀ (T t₀ x) x)
    {dtT : V → V} {T₀_inv : V → V} {φ_dt : V → ℝ}
    (hT_t : ∀ x : V, HasDerivAt (fun t => T t x) (dtT x) t₀)
    (hT₀_diff : Differentiable ℝ (T t₀))
    (hT₀_inj : Function.Injective (T t₀))
    (hInv_left : ∀ x : V, T₀_inv (T t₀ x) = x)
    (hInv_meas : Measurable T₀_inv)
    (hInv_diff : ∀ x : V, DifferentiableAt ℝ T₀_inv (T t₀ x))
    (hG_posDef : ∀ x : V, (jacobianMatrix (T t₀) x).PosDef)
    (hφ_dt : ∀ x : V, HasGradientAt φ_dt (dtT x) x)
    (hpush_nhds : ∀ᶠ t in 𝓝 t₀,
      Measurable (g t) ∧ (∀ z : P, 0 ≤ g t z) ∧
        (∫ z : P, g t z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1 ∧
        Measurable (T t) ∧
        ((gibbsMeasure volume U hZ).withDensity
          (fun x => ENNReal.ofReal (∫ v : V, g t (x, v) ∂(stdGaussian V)))).map (T t) =
          (gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
    {W : ℝ → P → V}
    (hC_evol : HasDerivAt (fun t => wassersteinCurrent U hZ (g t) (T t))
      ((∫ z : P, g t₀ z * (deriv (fun t => ⟪z.2, z.1 - T t z.1⟫) t₀ +
          ⟪z.2, gradient (fun y => ⟪z.2, y - T t₀ y⟫) z.1⟫ -
          ⟪gradient U z.1, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫)
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) +
      ∫ z : P, ⟪W t₀ z, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) t₀)
    (hSpatial_evol : ∀ f : V → ℝ, Measurable f → (∀ x : V, DifferentiableAt ℝ f (T t₀ x)) →
      Integrable f ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)) →
      Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
        (gibbsMeasure volume U hZ) →
      HasDerivAt (fun t => ∫ x : V,
        (∫ v : V, g t (x, v) ∂(stdGaussian V)) * f (T t x) ∂(gibbsMeasure volume U hZ))
        (∫ x : V, (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
          ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫
          ∂(gibbsMeasure volume U hZ)) t₀)
    (hφ_dt_int : Integrable (φ_dt ∘ T₀_inv)
      ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)))
    (hg_force : Integrable (fun z : P => g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg_gv_G : Integrable (fun z : P => g t₀ z * ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hqU_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U x)
      (gibbsMeasure volume U hZ))
    (hqUT_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U (T t₀ x))
      (gibbsMeasure volume U hZ))
    (horth_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪gradient (φ_dt ∘ T₀_inv) (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
      (gibbsMeasure volume U hZ))
    (hq_m_dtT_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
      (gibbsMeasure volume U hZ))
    (hq_trSG_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * (condVelCov (g t₀) x * jacobianMatrix (T t₀) x).trace)
      (gibbsMeasure volume U hZ)) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let κ : Measure V := stdGaussian V
    let μ : Measure P := μ_X.prod κ
    let ν : Measure P := μ.withDensity (fun z => ENNReal.ofReal (g t₀ z))
    let σ : Measure V := μ_X.withDensity (fun y => ENNReal.ofReal (s y))
    let q : V → ℝ := fun x => ∫ v : V, g t₀ (x, v) ∂κ
    let G : V → Matrix (Fin d) (Fin d) ℝ := jacobianMatrix (T t₀)
    0 ≤ exactErrorTarget q G dtT (condVelMean (g t₀)) μ_X ∧
      0 ≤ exactErrorMatrix q (condVelCov (g t₀)) G μ_X ∧
      0 ≤ exactErrorGaussian q (condVelDensity (g t₀)) (condVelMean (g t₀)) (condVelCov (g t₀)) μ_X ∧
      0 ≤ exactErrorTotal q G dtT (condVelDensity (g t₀)) (condVelMean (g t₀)) (condVelCov (g t₀)) μ_X ∧
      deriv (fun t => wassersteinCurrent U hZ (g t) (T t)) t₀ + (klDiv ν μ).toReal -
          (klDiv σ μ_X).toReal + potentialRemainder U hZ q (T t₀) +
          exactErrorTotal q G dtT (condVelDensity (g t₀)) (condVelMean (g t₀)) (condVelCov (g t₀)) μ_X =
        3 * (klDiv ν (ν.fst.prod κ)).toReal +
          ∫ z : P, ⟪W t₀ z, z.1 - T t₀ z.1⟫ ∂μ := by
  intro μ_X κ μ ν σ q G
  obtain ⟨hg_m, hg_nn, hg_mass, _, hpush⟩ := hpush_nhds.self_of_nhds
  have hmarg := density_marginal_properties hg_m hg_nn hg_mass
  have hqm : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hq_nn : ∀ x : V, 0 ≤ q x := hmarg.2.1
  have hq_mass : ∫ x : V, q x ∂μ_X = 1 := hmarg.2.2.1
  have hν_fst : ν.fst = μ_X.withDensity (fun x => ENNReal.ofReal (q x)) := hmarg.2.2.2
  have hg_v2 : Integrable (fun z : P => ‖z.2‖ ^ 2) ν :=
    vel_norm_sq_integrable_of_klDiv μ_X hg_m hg_nn hg_mass hkl_g
  have hhn : ∀ z : P, 0 ≤ condVelDensity (g t₀) z.1 z.2 :=
    conditional_density_nonneg hg_nn
  have hh1 : ∀ x : V, ∫ v : V, condVelDensity (g t₀) x v ∂κ = 1 :=
    integral_conditional_density
  have hη_prob (x : V) : IsProbabilityMeasure (condVelMeasure (g t₀) x) :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall fun v => hhn (x, v)) (hh1 x)
  obtain ⟨hkl_q, hkl_decomp, hkl_fiber_ae_νx, hkl_v_eq, hkl_v_int⟩ :=
    conditional_kl_integrability μ_X hg_m hg_nn hg_mass hkl_g
  obtain ⟨hg_v2_μ, hη_v2_ae_νx⟩ :=
    conditional_v2_fiber_integrable μ_X hg_m hg_nn hg_v2
  have horth : (∫ x : V, q x *
      ⟪gradient (φ_dt ∘ T₀_inv) (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫
      ∂μ_X) = 0 := by
    let f_dt : V → ℝ := φ_dt ∘ T₀_inv
    have hφ_dt_diff : Differentiable ℝ φ_dt := fun x => (hφ_dt x).differentiableAt
    have hf_dt_m : Measurable f_dt := hφ_dt_diff.continuous.measurable.comp hInv_meas
    have hf_dt_diff : ∀ x : V, DifferentiableAt ℝ f_dt (T t₀ x) := fun x =>
      (hφ_dt_diff (T₀_inv (T t₀ x))).comp (T t₀ x) (hInv_diff x)
    have hder := hSpatial_evol f_dt hf_dt_m hf_dt_diff hφ_dt_int horth_int
    have hconst_nhds : (fun t => ∫ x : V, (∫ v : V, g t (x, v) ∂κ) * f_dt (T t x) ∂μ_X) =ᶠ[𝓝 t₀]
        fun _ => ∫ y : V, f_dt y ∂σ := by
      filter_upwards [hpush_nhds] with t ht
      obtain ⟨hg_t_m, hg_t_nn, hg_t_mass, hT_t_m, hpush_t⟩ := ht
      let q_t : V → ℝ := fun x => ∫ v : V, g t (x, v) ∂κ
      have hmarg_t := density_marginal_properties hg_t_m hg_t_nn hg_t_mass
      have hq_t_m : Measurable q_t := hg_t_m.stronglyMeasurable.integral_prod_right'.measurable
      have hq_t_nn : ∀ x : V, 0 ≤ q_t x := hmarg_t.2.1
      have h1 : (∫ x : V, q_t x * f_dt (T t x) ∂μ_X) =
          ∫ x : V, f_dt (T t x) ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q_t x))) := by
        rw [integral_withDensity_eq_integral_toReal_smul hq_t_m.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hq_t_nn x), smul_eq_mul]
      have h2 : (∫ x : V, f_dt (T t x) ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q_t x)))) =
          ∫ y : V, f_dt y ∂((μ_X.withDensity (fun x => ENNReal.ofReal (q_t x))).map (T t)) :=
        (integral_map hT_t_m.aemeasurable hf_dt_m.aestronglyMeasurable).symm
      rw [h1, h2, hpush_t]
    have hder0 : HasDerivAt (fun t => ∫ x : V, (∫ v : V, g t (x, v) ∂κ) * f_dt (T t x) ∂μ_X) 0 t₀ :=
      (hasDerivAt_const t₀ (∫ y : V, f_dt y ∂σ)).congr_of_eventuallyEq hconst_nhds
    exact hder.unique hder0
  have hweak_ctrl : deriv (fun t => wassersteinCurrent U hZ (g t) (T t)) t₀ =
      (∫ z : P, g t₀ z * (deriv (fun t => ⟪z.2, z.1 - T t z.1⟫) t₀ +
          ⟪z.2, gradient (fun y => ⟪z.2, y - T t₀ y⟫) z.1⟫ -
          ⟪gradient U z.1, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫) ∂μ) +
        ∫ z : P, ⟪W t₀ z, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫ ∂μ :=
    hC_evol.deriv
  have hstep1a : deriv (fun t => wassersteinCurrent U hZ (g t) (T t)) t₀ =
      (∫ z : P, g t₀ z * (-⟪gradient U z.1, z.1 - T t₀ z.1⟫ + ‖z.2‖ ^ 2 -
          ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫) ∂μ) +
        ∫ z : P, ⟪W t₀ z, z.1 - T t₀ z.1⟫ ∂μ := by
    rw [hweak_ctrl]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hψ := psi_derivatives φ₀ T t₀ hgrad₀ dtT hT_t hT₀_diff U z.1 z.2
      rw [hψ.2.2.2]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hψ := psi_derivatives φ₀ T t₀ hgrad₀ dtT hT_t hT₀_diff U z.1 z.2
      rw [hψ.2.2.1.gradient]
  have h12_int : Integrable (fun z : P =>
      -(g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫) + g t₀ z * ‖z.2‖ ^ 2) μ :=
    hg_force.neg.add hg_v2_μ
  have hforce_neg_int : Integrable (fun z : P => -(g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫)) μ :=
    hg_force.neg
  have hstep1a_split : deriv (fun t => wassersteinCurrent U hZ (g t) (T t)) t₀ =
      -(∫ z : P, g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫ ∂μ) +
        (∫ z : P, g t₀ z * ‖z.2‖ ^ 2 ∂μ) -
        (∫ z : P, g t₀ z * ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫ ∂μ) +
        ∫ z : P, ⟪W t₀ z, z.1 - T t₀ z.1⟫ ∂μ := by
    rw [hstep1a]
    have hpt : (fun z : P => g t₀ z * (-⟪gradient U z.1, z.1 - T t₀ z.1⟫ + ‖z.2‖ ^ 2 -
        ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫)) =
        fun z => (-(g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫) + g t₀ z * ‖z.2‖ ^ 2) -
          g t₀ z * ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫ := by
      funext z; ring
    rw [hpt, integral_sub h12_int hg_gv_G, integral_add hforce_neg_int hg_v2_μ, integral_neg]
  have hg_int_ae_μX : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g t₀ (x, v)) κ :=
    (integrable_of_integral_eq_one hg_mass).prod_right_ae
  have hforce_fiber :
      Integrable (fun x : V => q x * ⟪gradient U x, x - T t₀ x⟫) μ_X ∧
      (∫ z : P, g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫ ∂μ) =
        ∫ x : V, q x * ⟪gradient U x, x - T t₀ x⟫ ∂μ_X := by
    have hf_int := hg_force.integral_prod_left
    have hae : (fun x : V => ∫ v : V, g t₀ (x, v) * ⟪gradient U x, x - T t₀ x⟫ ∂κ) =ᵐ[μ_X]
        fun x => q x * ⟪gradient U x, x - T t₀ x⟫ := by
      filter_upwards [hg_int_ae_μX] with x _
      rw [integral_mul_const]
    refine ⟨hf_int.congr hae, ?_⟩
    rw [integral_prod _ hg_force]
    exact integral_congr_ae hae
  obtain ⟨hnorm_sq_fiber, hcur_vel_fiber⟩ :=
    fiber_second_moment_identities μ_X hg_m hg_nn hg_mass hg_v2_μ (T t₀) dtT hg_gv_G
  have hstep2 : (∫ x : V, q x * ⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫ ∂μ_X) =
      exactErrorTarget q G dtT (condVelMean (g t₀)) μ_X :=
    map_orthogonality_identity hgrad₀ hT₀_diff hInv_left hInv_diff hG_posDef hφ_dt
      (condVelMean (g t₀)) horth_int horth hq_m_dtT_int
  have hstep3 := smooth_transport_entropy_identity hU_meas hZ hqm hq_nn hq_mass
    hs_m hs_nn hs_mass hT₀_diff hT₀_inj (fun x => (hG_posDef x).det_pos)
    (by simpa [q, κ, μ_X] using hpush) hkl_q hkl_s hqU_int hqUT_int hforce_fiber.1
  rw [hν_fst] at hkl_fiber_ae_νx
  have hq_logdetS_int : Integrable (fun x : V => q x * Real.log (condVelCov (g t₀) x).det) μ_X :=
    integrable_q_mul_log_det_condVelCov q hg_m hg_nn hqm hq_nn hq_mass
      hkl_fiber_ae_νx hη_v2_ae_νx hη_prob hkl_v_int hnorm_sq_fiber.1
  obtain ⟨hE_target_nn, hE_mat_nn, hE_gauss_nn, hE_total_nn, hcancel_int⟩ :=
    exact_error_nonneg_and_cancellation q G dtT hqm hq_nn hq_mass hG_posDef
      hkl_fiber_ae_νx hη_v2_ae_νx hη_prob hkl_v_int hnorm_sq_fiber.1 hq_trSG_int
      hstep3.1 hq_logdetS_int
  have hcur_split : (∫ x : V, q x * (⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫ +
        (condVelCov (g t₀) x * G x).trace) ∂μ_X) =
      exactErrorTarget q G dtT (condVelMean (g t₀)) μ_X + ∫ x : V, q x * (condVelCov (g t₀) x * G x).trace ∂μ_X := by
    have hpt : (fun x : V => q x * (⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫ +
          (condVelCov (g t₀) x * G x).trace)) =
        fun x => q x * ⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫ +
          q x * (condVelCov (g t₀) x * G x).trace := by
      funext x; ring
    rw [hpt, integral_add hq_m_dtT_int hq_trSG_int, hstep2]
  have hstep3_eq : (∫ x : V, q x * ⟪gradient U x, x - T t₀ x⟫ ∂μ_X) =
      (klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q x))) μ_X).toReal -
        (klDiv σ μ_X).toReal + potentialRemainder U hZ q (T t₀) -
        ∫ x : V, q x * Real.log (G x).det ∂μ_X := by
    have hadd := integral_add hstep3.1 hforce_fiber.1
    simp_rw [← mul_add] at hadd
    dsimp only [G]
    linarith [hstep3.2, hadd]
  refine ⟨hE_target_nn, hE_mat_nn, hE_gauss_nn, hE_total_nn, ?_⟩
  dsimp only [exactErrorTotal]
  rw [hkl_decomp, hstep1a_split, hforce_fiber.2, hnorm_sq_fiber.2, hcur_vel_fiber,
    hcur_split, hstep3_eq]
  linarith [hcancel_int, hkl_v_eq]

/-- **Smooth comparison inequality** (`eq:smooth-comparison`, TeX lines 751–758):
assuming additionally `∇²U ⪰ K I` and Brenier optimality of `T t₀` from `(q_{t₀} μ_X)` to `σ`,
we have `R_U(q, σ) ≥ K D_σ(g)`, and dropping `E_σ ≥ 0` from Proposition 3.1 gives
`d/dt C_σ(g) + Ent_μ(g) - Ent(σ | μ_X) + K D_σ(g) ≤ 3 Ent_v(g) + ∫ W · ξ dμ`. -/
theorem smooth_comparison_of_second_derivative_identity
    {U : V → ℝ} (hU_cd2 : ContDiff ℝ 2 U)
    (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
    {K : ℝ} (hHess : ∀ x v : V, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    {g : ℝ → P → ℝ} (t₀ : ℝ)
    (hkl_g : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
      (fun z => ENNReal.ofReal (g t₀ z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤)
    {s : V → ℝ} (hs_m : Measurable s) (hs_nn : ∀ y : V, 0 ≤ s y)
    (hs_mass : (∫ y : V, s y ∂(gibbsMeasure volume U hZ)) = 1)
    (hkl_s : klDiv ((gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
      (gibbsMeasure volume U hZ) ≠ ⊤)
    {φ₀ : V → ℝ} {T : ℝ → V → V}
    (hgrad₀ : ∀ x, HasGradientAt φ₀ (T t₀ x) x)
    {dtT : V → V} {T₀_inv : V → V} {φ_dt : V → ℝ}
    (hT_t : ∀ x : V, HasDerivAt (fun t => T t x) (dtT x) t₀)
    (hT₀_diff : Differentiable ℝ (T t₀))
    (hT₀_inj : Function.Injective (T t₀))
    (hInv_left : ∀ x : V, T₀_inv (T t₀ x) = x)
    (hInv_meas : Measurable T₀_inv)
    (hInv_diff : ∀ x : V, DifferentiableAt ℝ T₀_inv (T t₀ x))
    (hG_posDef : ∀ x : V, (jacobianMatrix (T t₀) x).PosDef)
    (hφ_dt : ∀ x : V, HasGradientAt φ_dt (dtT x) x)
    (hpush_nhds : ∀ᶠ t in 𝓝 t₀,
      Measurable (g t) ∧ (∀ z : P, 0 ≤ g t z) ∧
        (∫ z : P, g t z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1 ∧
        Measurable (T t) ∧
        ((gibbsMeasure volume U hZ).withDensity
          (fun x => ENNReal.ofReal (∫ v : V, g t (x, v) ∂(stdGaussian V)))).map (T t) =
          (gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
    (hT_opt : (∫⁻ x : V, edist x (T t₀ x) ^ (2 : ℝ)
        ∂((gibbsMeasure volume U hZ).withDensity
          (fun x => ENNReal.ofReal (∫ v : V, g t₀ (x, v) ∂(stdGaussian V))))) =
      transportCost 2
        ⟨(gibbsMeasure volume U hZ).withDensity
          (fun x => ENNReal.ofReal (∫ v : V, g t₀ (x, v) ∂(stdGaussian V))),
          isProbabilityMeasure_gibbs_spatial_marginal hZ hpush_nhds.self_of_nhds.1
            hpush_nhds.self_of_nhds.2.1 hpush_nhds.self_of_nhds.2.2.1⟩
        ⟨(gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)),
          isProbabilityMeasure_gibbs_density hZ hs_nn hs_mass⟩)
    {W : ℝ → P → V}
    (hC_evol : HasDerivAt (fun t => wassersteinCurrent U hZ (g t) (T t))
      ((∫ z : P, g t₀ z * (deriv (fun t => ⟪z.2, z.1 - T t z.1⟫) t₀ +
          ⟪z.2, gradient (fun y => ⟪z.2, y - T t₀ y⟫) z.1⟫ -
          ⟪gradient U z.1, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫)
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) +
      ∫ z : P, ⟪W t₀ z, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) t₀)
    (hSpatial_evol : ∀ f : V → ℝ, Measurable f → (∀ x : V, DifferentiableAt ℝ f (T t₀ x)) →
      Integrable f ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)) →
      Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
        (gibbsMeasure volume U hZ) →
      HasDerivAt (fun t => ∫ x : V,
        (∫ v : V, g t (x, v) ∂(stdGaussian V)) * f (T t x) ∂(gibbsMeasure volume U hZ))
        (∫ x : V, (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
          ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫
          ∂(gibbsMeasure volume U hZ)) t₀)
    (hφ_dt_int : Integrable (φ_dt ∘ T₀_inv)
      ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)))
    (hg_force : Integrable (fun z : P => g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hg_gv_G : Integrable (fun z : P => g t₀ z * ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hqU_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U x)
      (gibbsMeasure volume U hZ))
    (hqUT_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U (T t₀ x))
      (gibbsMeasure volume U hZ))
    (hq_disp_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * ‖x - T t₀ x‖ ^ 2) (gibbsMeasure volume U hZ))
    (horth_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪gradient (φ_dt ∘ T₀_inv) (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
      (gibbsMeasure volume U hZ))
    (hq_m_dtT_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
        ⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
      (gibbsMeasure volume U hZ))
    (hq_trSG_int : Integrable (fun x : V =>
      (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * (condVelCov (g t₀) x * jacobianMatrix (T t₀) x).trace)
      (gibbsMeasure volume U hZ)) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let κ : Measure V := stdGaussian V
    let μ : Measure P := μ_X.prod κ
    let ν : Measure P := μ.withDensity (fun z => ENNReal.ofReal (g t₀ z))
    let σ : Measure V := μ_X.withDensity (fun y => ENNReal.ofReal (s y))
    let q : V → ℝ := fun x => ∫ v : V, g t₀ (x, v) ∂κ
    let ν_x_pm : ProbabilityMeasure V :=
      ⟨μ_X.withDensity (fun x => ENNReal.ofReal (q x)),
        isProbabilityMeasure_gibbs_spatial_marginal hZ hpush_nhds.self_of_nhds.1
          hpush_nhds.self_of_nhds.2.1 hpush_nhds.self_of_nhds.2.2.1⟩
    let σ_pm : ProbabilityMeasure V :=
      ⟨σ, isProbabilityMeasure_gibbs_density hZ hs_nn hs_mass⟩
    let D_σ : ℝ := (1 / 2 : ℝ) * (transportCost 2 ν_x_pm σ_pm).toReal
    K * D_σ ≤ potentialRemainder U hZ q (T t₀) ∧
      deriv (fun t => wassersteinCurrent U hZ (g t) (T t)) t₀ + (klDiv ν μ).toReal -
          (klDiv σ μ_X).toReal + K * D_σ ≤
        3 * (klDiv ν (ν.fst.prod κ)).toReal +
          ∫ z : P, ⟪W t₀ z, z.1 - T t₀ z.1⟫ ∂μ := by
  intro μ_X κ μ ν σ q ν_x_pm σ_pm D_σ
  obtain ⟨hg_m, hg_nn, hg_mass, _, _⟩ := hpush_nhds.self_of_nhds
  have hmarg := density_marginal_properties hg_m hg_nn hg_mass
  have hq_m : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hq_nn : ∀ x : V, 0 ≤ q x := hmarg.2.1
  have hD_eq : D_σ = (1 / 2 : ℝ) * ∫ x : V, q x * ‖x - T t₀ x‖ ^ 2 ∂μ_X := by
    have hcost_eq : transportCost 2 ν_x_pm σ_pm =
        ENNReal.ofReal (∫ x : V, q x * ‖x - T t₀ x‖ ^ 2 ∂μ_X) := by
      rw [← hT_opt]
      change (∫⁻ x : V, edist x (T t₀ x) ^ (2 : ℝ)
          ∂(μ_X.withDensity (fun x => ENNReal.ofReal (q x)))) =
        ENNReal.ofReal (∫ x : V, q x * ‖x - T t₀ x‖ ^ 2 ∂μ_X)
      have hm_disp : Measurable (fun x : V => ENNReal.ofReal (‖x - T t₀ x‖ ^ 2)) :=
        ((measurable_id.sub hT₀_diff.continuous.measurable).norm.pow_const 2).ennreal_ofReal
      have h_ed_fun : (fun x : V => edist x (T t₀ x) ^ (2 : ℝ)) =
          fun x => ENNReal.ofReal (‖x - T t₀ x‖ ^ 2) := by
        funext x; rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [h_ed_fun, lintegral_withDensity_eq_lintegral_mul μ_X hq_m.ennreal_ofReal hm_disp]
      have h_ed : (∫⁻ x : V, (ENNReal.ofReal (q x) * ENNReal.ofReal (‖x - T t₀ x‖ ^ 2)) ∂μ_X) =
          ∫⁻ x : V, ENNReal.ofReal (q x * ‖x - T t₀ x‖ ^ 2) ∂μ_X := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (hq_nn x)]
      change (∫⁻ x : V, ENNReal.ofReal (q x) * ENNReal.ofReal (‖x - T t₀ x‖ ^ 2) ∂μ_X) = _
      rw [h_ed, ← ofReal_integral_eq_lintegral_ofReal hq_disp_int
        (Eventually.of_forall fun x => mul_nonneg (hq_nn x) (sq_nonneg _))]
    dsimp only [D_σ]
    rw [hcost_eq, ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hq_nn x) (sq_nonneg _))]
  have hq_force_int : Integrable (fun x : V => q x * ⟪gradient U x, x - T t₀ x⟫) μ_X := by
    have hf_int := hg_force.integral_prod_left
    have hg_int_ae : ∀ᵐ x ∂μ_X, Integrable (fun v : V => g t₀ (x, v)) κ :=
      (integrable_of_integral_eq_one hg_mass).prod_right_ae
    refine hf_int.congr ?_
    filter_upwards [hg_int_ae] with x _
    rw [integral_mul_const]
  have hR_int : Integrable (fun x : V => q x * (U (T t₀ x) - U x + ⟪gradient U x, x - T t₀ x⟫)) μ_X := by
    have hpt : (fun x : V => q x * (U (T t₀ x) - U x + ⟪gradient U x, x - T t₀ x⟫)) =
        fun x => (q x * U (T t₀ x) - q x * U x) + q x * ⟪gradient U x, x - T t₀ x⟫ := by
      funext x; ring
    rw [hpt]
    exact (hqUT_int.sub hqU_int).add hq_force_int
  have hR_ge : K * D_σ ≤ potentialRemainder U hZ q (T t₀) := by
    rw [hD_eq, show K * ((1 / 2 : ℝ) * ∫ x : V, q x * ‖x - T t₀ x‖ ^ 2 ∂μ_X) =
        ∫ x : V, (K / 2) * (q x * ‖x - T t₀ x‖ ^ 2) ∂μ_X by rw [integral_const_mul]; ring]
    refine integral_mono (hq_disp_int.const_mul (K / 2)) hR_int fun x => ?_
    have hTaylor := quadratic_lower_bound_of_hessian_lower_bound hU_cd2 hHess x (T t₀ x)
    have hdiff : fderiv ℝ U x (T t₀ x - x) = -⟪gradient U x, x - T t₀ x⟫ := by
      have hUg := (hU_cd2.differentiable (by decide) x).hasGradientAt
      have h1 : fderiv ℝ U x (T t₀ x - x) = ⟪gradient U x, T t₀ x - x⟫ := by
        have hlin := congrArg (fun L : V →L[ℝ] ℝ => L (T t₀ x - x)) hUg.hasFDerivAt.fderiv
        simpa only [InnerProductSpace.toDual_apply_apply] using hlin
      rw [h1, show T t₀ x - x = -(x - T t₀ x) by abel, inner_neg_right]
    have hnorm_sym : ‖T t₀ x - x‖ ^ 2 = ‖x - T t₀ x‖ ^ 2 := by rw [norm_sub_rev]
    rw [hdiff, hnorm_sym] at hTaylor
    have hpt_le : (K / 2) * ‖x - T t₀ x‖ ^ 2 ≤ U (T t₀ x) - U x + ⟪gradient U x, x - T t₀ x⟫ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt_le (hq_nn x)
    linarith
  have hid := second_derivative_identity hU_cd2.continuous.measurable hZ t₀
    hkl_g hs_m hs_nn hs_mass hkl_s hgrad₀ hT_t hT₀_diff hT₀_inj hInv_left hInv_meas hInv_diff
    hG_posDef hφ_dt hpush_nhds hC_evol hSpatial_evol hφ_dt_int hg_force hg_gv_G hqU_int hqUT_int
    horth_int hq_m_dtT_int hq_trSG_int
  refine ⟨hR_ge, ?_⟩
  linarith [hR_ge, hid.2.2.2.1, hid.2.2.2.2]

end Proposition31

end SpaceTimeHWI.Kinetic

end
