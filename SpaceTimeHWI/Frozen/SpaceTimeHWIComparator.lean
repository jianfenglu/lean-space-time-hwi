/-
Li--Lu, arXiv:2611.04831v2, Theorem 4.5 (`thm:comparator-hwi`): space-time HWI inequality with a spatial comparison measure.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.SpaceTimeHWI
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import SpaceTimeHWI.Probability.ConditionalEntropy
public import SpaceTimeHWI.Probability.Entropy
public import SpaceTimeHWI.Probability.Gibbs
public import SpaceTimeHWI.Probability.VelocityFisher

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Theorem 4.5** (`thm:comparator-hwi`): Space-time HWI inequality with a general
spatial comparison measure `σ ∈ P₂(ℝᵈ)` of finite entropy relative to `μ_X`. -/
theorem space_time_hwi_comparator :
    ∀ (T : ℝ) (hT : 0 < T)
      (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v),
      let μ_X : Measure V := gibbsMeasure volume U hZ
      let μ : Measure P := μ_X.prod (stdGaussian V)
      let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
      ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
        (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
        (hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
        (hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
        (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
        (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
        (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P) μ < ⊤)
        (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
          ∂volume.restrict (Ioo 0 T)) < ⊤),
      let κ : Kernel ℝ P := probabilityCurveKernel hT.le ν
      let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
      let w : P → ℝ := fun z =>
        (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
      let ρ : Z → ℝ := fun p => w p.2 * f p
      let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      let J_curr : (Z → V) → Z → Z := fun W p =>
        (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
      let Admissible : (Z → V) → Prop := fun W =>
        Measurable W ∧ LocallyIntegrableOn (J_curr W) Ω volume ∧
          ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0
      let Action : (Z → V) → ℝ≥0∞ := fun W =>
        (ENNReal.ofReal T)⁻¹ * ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
          ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
      let A_T : ℝ≥0∞ := ⨅ (W : Z → V) (_ : Admissible W), Action W
      let I_v_T : ℝ := ((∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
        ∂volume.restrict (Ioo 0 T)).toReal) / T
      let q_f : ℝ → V → ℝ := fun t x => ∫ v, f (t, (x, v)) ∂stdGaussian V
      let h_f : ℝ → P → ℝ := fun t p => if q_f t p.1 = 0 then 1 else f (t, p) / q_f t p.1
      let η_tx : ℝ → V → ProbabilityMeasure V := fun t x =>
        ⟨(stdGaussian V).withDensity (fun v => ENNReal.ofReal (h_f t (x, v))),
          isProbabilityMeasure_withDensity_ofReal
            (Eventually.of_forall fun v =>
              conditional_density_nonneg (g := fun q : V × V => f (t, q))
                (fun _ => ENNReal.toReal_nonneg) (x, v))
            (integral_conditional_density (g := fun q : V × V => f (t, q)) x)⟩
      let Wv_sq_at : ℝ → ℝ := fun t =>
        ∫ x : V, q_f t x * (wasserstein 2 (η_tx t x) ⟨stdGaussian V, inferInstance⟩).toReal ^ 2 ∂μ_X
      let W_v_T_sq : ℝ := (∫ t in Ioo 0 T, Wv_sq_at t) / T
      (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
      ∀ (σ : ProbabilityMeasure V)
        (_hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
        (_hσ_ent : klDiv (σ : Measure V) μ_X ≠ ⊤),
        (∃ T_opt : Icc 0 T → V → V,
          ∀ t : Icc 0 T, Measurable (T_opt t) ∧
            ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
            (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
              transportCost 2 ((ν t).map Prod.fst) σ) ∧
        ∀ (T_opt : Icc 0 T → V → V)
          (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
          (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V))
          (_hT_opt : ∀ t : Icc 0 T,
            (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
              transportCost 2 ((ν t).map Prod.fst) σ),
          let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
          let W_x_σ_T_sq : ℝ :=
            (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal) / T
          Continuous C ∧
          klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
          (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal =
            (∫ t in (0 : ℝ)..T, (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal) / T ∧
          A_T < ⊤ ∧
          IntegrableOn Wv_sq_at (Ioo 0 T) volume ∧
          IntegrableOn (fun t => (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal)
            (Ioo 0 T) volume ∧
          (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal - (klDiv (σ : Measure V) μ_X).toReal ≤
            (C ⟨0, ⟨le_rfl, hT.le⟩⟩ - C ⟨T, ⟨hT.le, le_rfl⟩⟩) / T +
              Real.sqrt W_x_σ_T_sq * Real.sqrt A_T.toReal +
              3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
              (K / 2 : ℝ) * W_x_σ_T_sq - (3 / 2 : ℝ) * W_v_T_sq :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.space_time_hwi_comparator
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
