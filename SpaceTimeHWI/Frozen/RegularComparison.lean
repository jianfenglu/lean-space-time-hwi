/-
Li--Lu, arXiv:2611.04831v2, Lemma 4.2 (`lem:regular-comparison`), comparison for smooth compact perturbations.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.RegularComparison

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Matrix Interval

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Lemma 4.2** (`lem:regular-comparison`, `arXiv:2611.04831v2` lines 858–916):
second-order and first-order distributional comparison inequalities for a smooth compact
perturbation `g = δ + f` (`δ > 0`, `f ≥ 0`) with bounded-Hessian and semiconvex potential `U`,
constructing the spatial marginal curve `μ_spatial` and optimal transport map family `T_opt`. -/
theorem regular_comparison :
    ∀ {T : ℝ} (hT : 0 < T) {U : V → ℝ}
      (_hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (_hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
      {M_U K : ℝ} (_hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U)
      (_hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
      {δ : ℝ} (_hδ : 0 < δ) {f : Z → ℝ} (_hf : ContDiff ℝ ∞ f) (_hf0 : ∀ p, 0 ≤ f p)
      {W : Z → V} (_hW : ContDiff ℝ ∞ W) {R : ℝ}
      (_hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
      (_hmass : ∀ t ∈ Icc 0 T,
        (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
      (_hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
        (fun p : Z =>
          let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
          let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
          let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
          (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F))))
      {σ : ProbabilityMeasure V}
      (_hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
      (_hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤),
      ∃ (μ_spatial : C(Icc 0 T, ProbabilityMeasure V)) (T_opt : Icc 0 T → V → V),
        (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
          (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) ∧
        (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
          volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x)))) ∧
        (∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤) ∧
        (∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V)) ∧
        (∀ t : Icc 0 T, Measurable (T_opt t) ∧
          (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V) ∧
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
            transportCost 2 (μ_spatial t) σ) ∧
        (let μX : Measure V := gibbsMeasure volume U hZ
        let μ : Measure P := μX.prod (stdGaussian V)
        let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
        let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
        let m : ℝ × V → V := smoothPerturbVel δ f
        let C : Icc 0 T → ℝ := fun t => ∫ x : V, ⟪m (t.1, x), x - T_opt t x⟫ ∂(μ_spatial t : Measure V)
        let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
        let H_tot : Icc 0 T → ℝ := fun t =>
          (klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ).toReal
        let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
        let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
        let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
        let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪W (t.1, z), z.1 - T_opt t z.1⟫ ∂μ
        let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
        let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
        let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
        Continuous D ∧
        Continuous C ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
        (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
        (∀ t : Icc 0 T, klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ ≠ ⊤ ∧
          klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
        Continuous H_tot ∧
        Continuous H_x ∧
        Continuous H_v ∧
        Continuous Ctrl ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
          (∀ t, 0 ≤ η t) →
          (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
          -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.exists_optimal_map_regular_comparison
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
