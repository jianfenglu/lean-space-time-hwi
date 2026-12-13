/-
Li--Lu, arXiv:2611.04831v2, Proposition 3.1 (`thm:exact`), smooth second-derivative identity.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.ExactIdentity

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **Proposition 3.1** (`thm:exact`, Second-derivative identity, TeX lines 611–630):
along a smooth controlled kinetic path `g` with current `W` and diffeomorphic optimal maps
`T t` (with `T t₀ = ∇φ₀`) pushing `q_t μ_X` to `σ = s μ_X`:
1. Each of the three error integrals in `E_σ` (`exactErrorTarget`, `exactErrorMatrix`,
   `exactErrorGaussian`) and their total `exactErrorTotal` is nonnegative.
2. At `t₀`, `d/dt C_σ(g_t)|_{t₀} + Ent_μ(g_{t₀}) - Ent(σ | μ_X) + R_U(q, σ) + E_σ = 3 Ent_v(g_{t₀}) + ∫ W_{t₀} · ξ dμ`. -/
theorem second_derivative_identity :
    ∀ {U : V → ℝ} (_hU_meas : Measurable U)
      (hZ : Integrable (fun x : V => Real.exp (-U x)) volume)
      {g : ℝ → P → ℝ} (t₀ : ℝ)
      (_hkl_g : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g t₀ z)))
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤)
      {s : V → ℝ} (_hs_m : Measurable s) (_hs_nn : ∀ y : V, 0 ≤ s y)
      (_hs_mass : (∫ y : V, s y ∂(gibbsMeasure volume U hZ)) = 1)
      (_hkl_s : klDiv ((gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
        (gibbsMeasure volume U hZ) ≠ ⊤)
      {φ₀ : V → ℝ} {T : ℝ → V → V}
      (_hgrad₀ : ∀ x, HasGradientAt φ₀ (T t₀ x) x)
      {dtT : V → V} {T₀_inv : V → V} {φ_dt : V → ℝ}
      (_hT_t : ∀ x : V, HasDerivAt (fun t => T t x) (dtT x) t₀)
      (_hT₀_diff : Differentiable ℝ (T t₀))
      (_hT₀_inj : Function.Injective (T t₀))
      (_hInv_left : ∀ x : V, T₀_inv (T t₀ x) = x)
      (_hInv_meas : Measurable T₀_inv)
      (_hInv_diff : ∀ x : V, DifferentiableAt ℝ T₀_inv (T t₀ x))
      (_hG_posDef : ∀ x : V, (jacobianMatrix (T t₀) x).PosDef)
      (_hφ_dt : ∀ x : V, HasGradientAt φ_dt (dtT x) x)
      (_hpush_nhds : ∀ᶠ t in 𝓝 t₀,
        Measurable (g t) ∧ (∀ z : P, 0 ≤ g t z) ∧
          (∫ z : P, g t z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1 ∧
          Measurable (T t) ∧
          ((gibbsMeasure volume U hZ).withDensity
            (fun x => ENNReal.ofReal (∫ v : V, g t (x, v) ∂(stdGaussian V)))).map (T t) =
            (gibbsMeasure volume U hZ).withDensity (fun y => ENNReal.ofReal (s y)))
      {W : ℝ → P → V}
      (_hC_evol : HasDerivAt (fun t => wassersteinCurrent U hZ (g t) (T t))
        ((∫ z : P, g t₀ z * (deriv (fun t => ⟪z.2, z.1 - T t z.1⟫) t₀ +
            ⟪z.2, gradient (fun y => ⟪z.2, y - T t₀ y⟫) z.1⟫ -
            ⟪gradient U z.1, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) +
        ∫ z : P, ⟪W t₀ z, gradient (fun w => ⟪w, z.1 - T t₀ z.1⟫) z.2⟫
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) t₀)
      (_hSpatial_evol : ∀ f : V → ℝ, Measurable f → (∀ x : V, DifferentiableAt ℝ f (T t₀ x)) →
        Integrable f ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)) →
        Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
          ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
          (gibbsMeasure volume U hZ) →
        HasDerivAt (fun t => ∫ x : V,
          (∫ v : V, g t (x, v) ∂(stdGaussian V)) * f (T t x) ∂(gibbsMeasure volume U hZ))
          (∫ x : V, (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
            ⟪gradient f (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫
            ∂(gibbsMeasure volume U hZ)) t₀)
      (_hφ_dt_int : Integrable (φ_dt ∘ T₀_inv)
        ((gibbsMeasure volume U hZ).withDensity fun y => ENNReal.ofReal (s y)))
      (_hg_force : Integrable (fun z : P => g t₀ z * ⟪gradient U z.1, z.1 - T t₀ z.1⟫)
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
      (_hg_gv_G : Integrable (fun z : P => g t₀ z * ⟪z.2, dtT z.1 + fderiv ℝ (T t₀) z.1 z.2⟫)
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
      (_hqU_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U x)
        (gibbsMeasure volume U hZ))
      (_hqUT_int : Integrable (fun x : V => (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * U (T t₀ x))
        (gibbsMeasure volume U hZ))
      (_horth_int : Integrable (fun x : V =>
        (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
          ⟪gradient (φ_dt ∘ T₀_inv) (T t₀ x), dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
        (gibbsMeasure volume U hZ))
      (_hq_m_dtT_int : Integrable (fun x : V =>
        (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) *
          ⟪condVelMean (g t₀) x, dtT x + fderiv ℝ (T t₀) x (condVelMean (g t₀) x)⟫)
        (gibbsMeasure volume U hZ))
      (_hq_trSG_int : Integrable (fun x : V =>
        (∫ v : V, g t₀ (x, v) ∂(stdGaussian V)) * (condVelCov (g t₀) x * jacobianMatrix (T t₀) x).trace)
        (gibbsMeasure volume U hZ)),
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
            ∫ z : P, ⟪W t₀ z, z.1 - T t₀ z.1⟫ ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.second_derivative_identity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
