/-
Li--Lu, arXiv:2611.04831v2, Theorem 1.2 (`thm:kinetic-evi`): kinetic evolution variational inequality.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.KineticEVI

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- **Theorem 1.2 (`thm:kinetic-evi`) of Li--Lu (`arXiv:2611.04831v2`)**:
for any initial probability density `f` of finite second moment and finite entropy,
`g_t = P_t^* f`, and any spatial comparator `σ ∈ P₂(ℝᵈ)` with `Ent(σ | μ_X) < ∞`:
1. `D_σ(g_t) = (1/2) W₂²(q_t μ_X, σ)` is `C¹` on `[0, ∞)` with derivative `C_σ(g_t)`,
2. `C_σ(g_t)` is continuous on `[0, ∞)` and locally of bounded variation,
3. in `𝒟'(0, ∞)`, `d²/dt² D_σ(g_t) + γ d/dt D_σ(g_t) + Ent_μ(g_t) - Ent(σ | μ_X) + K D_σ(g_t) ≤ 3 Ent_v(g_t) ≤ (3/2) I_v(g_t)`. -/
theorem kinetic_evi :
    ∀ (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
      (_hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
      {γ : ℝ} (hγ : 0 < γ)
      (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
      (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
      (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
      (_hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
          (fun z => ENNReal.ofReal ((f : P → ℝ) z)))) < ⊤)
      (_hinitialEntropy : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
          (fun z => ENNReal.ofReal ((f : P → ℝ) z)))
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
      (σ : ProbabilityMeasure V)
      (_hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
      (_hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤),
      let μ_X : Measure V := gibbsMeasure volume U hZ
      let μ : Measure P := μ_X.prod (stdGaussian V)
      let ν_t : ℝ → ProbabilityMeasure P := fun t =>
        ⟨μ.withDensity (fun z => ENNReal.ofReal
            ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)),
          isProbabilityMeasure_langevin_slice U hU hZ hK γ hγ.le t f hf0 hf1⟩
      let μ_x : ℝ → ProbabilityMeasure V := fun t => (ν_t t).map Prod.fst
      let D_σ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_x t) σ).toReal
      let H_tot : ℝ → ℝ := fun t => (klDiv (ν_t t : Measure P) μ).toReal
      let H_x : ℝ → ℝ := fun t => (klDiv (μ_x t : Measure V) μ_X).toReal
      let H_v : ℝ → ℝ := fun t => H_tot t - H_x t
      let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
      let I_v : ℝ → ℝ := fun t =>
        (velocityFisherInformation U hZ (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)).toReal
      (∃ T_opt : ℝ → V → V,
        ∀ t ∈ Ici (0 : ℝ), Measurable (T_opt t) ∧
          (μ_x t : Measure V).map (T_opt t) = (σ : Measure V) ∧
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_x t : Measure V)) =
            transportCost 2 (μ_x t) σ) ∧
      ∀ (T_opt : ℝ → V → V)
        (_hT_meas : ∀ t ∈ Ici (0 : ℝ), Measurable (T_opt t))
        (_hT_push : ∀ t ∈ Ici (0 : ℝ), (μ_x t : Measure V).map (T_opt t) = (σ : Measure V))
        (_hT_opt : ∀ t ∈ Ici (0 : ℝ),
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_x t : Measure V)) =
            transportCost 2 (μ_x t) σ),
        let C_σ : ℝ → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν_t t : Measure P)
        ContinuousOn D_σ (Ici 0) ∧
        ContinuousOn C_σ (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt D_σ (C_σ t) (Ici 0) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt D_σ (C_σ t) t) ∧
        (∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), D_σ t - D_σ s = ∫ r in s..t, C_σ r) ∧
        (∀ T : ℝ, 0 ≤ T → BoundedVariationOn C_σ (Icc 0 T)) ∧
        (∀ t ∈ Ici (0 : ℝ), klDiv (ν_t t : Measure P) μ < ⊤ ∧ klDiv (μ_x t : Measure V) μ_X < ⊤) ∧
        (∀ T : ℝ, 0 ≤ T → IntegrableOn H_tot (Ioo 0 T) volume ∧
          IntegrableOn H_x (Ioo 0 T) volume ∧ IntegrableOn H_v (Ioo 0 T) volume ∧
          IntegrableOn I_v (Ioo 0 T) volume) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
          (∀ t, 0 ≤ η t) →
          ((∫ t in Ioi 0, D_σ t * deriv (deriv η) t) -
              γ * (∫ t in Ioi 0, D_σ t * deriv η t) +
              (∫ t in Ioi 0, (H_tot t - H_σ + K * D_σ t) * η t) ≤
            ∫ t in Ioi 0, (3 * H_v t) * η t) ∧
          (-(∫ t in Ioi 0, C_σ t * deriv η t) +
              γ * (∫ t in Ioi 0, C_σ t * η t) +
              (∫ t in Ioi 0, (H_tot t - H_σ + K * D_σ t) * η t) ≤
            ∫ t in Ioi 0, (3 * H_v t) * η t) ∧
          (∫ t in Ioi 0, (3 * H_v t) * η t) ≤
            ∫ t in Ioi 0, ((3 / 2 : ℝ) * I_v t) * η t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.kinetic_evi
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
