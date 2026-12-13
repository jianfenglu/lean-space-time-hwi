/-
Li--Lu, arXiv:2611.04831v2, Proposition 4.8 (`prop:semigroup-paths`), Langevin paths and entropy balance.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.LangevinEntropyBalance

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)

/-- **Proposition 4.8 (`prop:semigroup-paths`) of Li--Lu (`arXiv:2611.04831v2`)**:
global Langevin semigroup property, positivity and mass conservation (nonexplosion), invariance of
`μ`, closed-time `W₂`-continuity and finite second moments on `[0, T]` for every finite-moment
finite-entropy initial density, and exact real and extended-nonnegative entropy balance along the
evolution. -/
theorem langevin_semigroup_paths_and_entropy_balance :
    ∀ (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
      (_hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
      {γ : ℝ} (hγ : 0 < γ),
      let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
      langevinDensitySemigroupL1 U hU hZ hK γ hγ.le 0 = 1 ∧
      (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
        langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (s + t) =
          (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s).comp
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t)) ∧
      (∀ t : ℝ, langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t
          ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
          (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) ∧
      (∀ (t : ℝ) (f : Lp ℝ 1 μ),
        (0 ≤ᵐ[μ] (f : P → ℝ) →
          0 ≤ᵐ[μ] (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)) ∧
        (∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z ∂μ) =
          ∫ z, (f : P → ℝ) z ∂μ) ∧
      (∀ (f : Lp ℝ 1 μ) (hf0 : 0 ≤ᵐ[μ] (f : P → ℝ)) (hf1 : (∫ z, (f : P → ℝ) z ∂μ) = 1),
        (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂(μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z))) < ⊤ →
        klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ < ⊤ →
        (∀ (T : ℝ) (hT : 0 ≤ T),
          let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hT f hf0 hf1
          let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun s => (ν s).map (WithLp.toLp 2)
          (∀ s : Icc 0 T, (ν s : Measure P) = μ.withDensity (fun z =>
            ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z))) ∧
          (∀ s : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp s : Measure Phase)) < ⊤) ∧
          (∀ s : Icc 0 T, Tendsto (fun r => wasserstein 2 (ν_lp r) (ν_lp s)) (𝓝 s) (𝓝 0))) ∧
        (∀ (t : ℝ) (_ht : 0 ≤ t),
          klDiv (μ.withDensity fun z =>
              ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ < ⊤ ∧
          IntervalIntegrable (fun r => (velocityFisherInformation U hZ
              (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
              (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
              ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal)
            volume 0 t ∧
          klDiv (μ.withDensity fun z =>
              ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ +
            ENNReal.ofReal γ * ∫⁻ r, velocityFisherInformation U hZ
              (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
              (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
              ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)
              ∂volume.restrict (Ioo 0 t) =
            klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ ∧
          (klDiv (μ.withDensity fun z =>
              ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ).toReal +
            γ * ∫ r in (0 : ℝ)..t, (velocityFisherInformation U hZ
              (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
              (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
              ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal =
            (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ).toReal)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.langevin_semigroup_paths_and_entropy_balance
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
