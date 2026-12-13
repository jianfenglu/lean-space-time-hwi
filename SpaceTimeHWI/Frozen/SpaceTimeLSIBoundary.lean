/-
Li--Lu, arXiv:2611.04831v2, Corollary 5.1 (`cor:boundary-lsi`): space-time LSI with a nonpositive boundary term.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.SpaceTimeLSI

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Corollary 5.1** (`cor:boundary-lsi`): Space-time LSI with a nonpositive
boundary term `C_{μ_X}(g_0) ≤ C_{μ_X}(g_T)`, covering both `K > 0`
(`\eqref{eq:positive-lsi}`) and `K ≤ 0` under Talagrand `T_2(ρ)`
(`\eqref{eq:negative-lsi}`). -/
theorem space_time_lsi_nonpositive_boundary :
    ∀ (T : ℝ) (hT : 0 < T)
      (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
      (_hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)), 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
      (_hν : ∀ s, (ν s : Measure P) =
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
      let μ_X : Measure V := gibbsMeasure volume U hZ
      let μ : Measure P := μ_X.prod (stdGaussian V)
      let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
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
      let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
      (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
      ∀ (T_opt : Icc 0 T → V → V)
        (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
        (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
        (_hT_opt : ∀ t : Icc 0 T,
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
            transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
        (∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫ ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) ≤
          (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫ ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P)) →
        klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
        A_T < ⊤ ∧
        (0 < K → (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤ (1 / (2 * K)) * A_T.toReal + (3 / 2 : ℝ) * I_v_T) ∧
        (K ≤ 0 → ∀ (ρ_T2 : ℝ) (_hρ_T2 : 0 < ρ_T2)
          (_hT2 : ∀ σ : ProbabilityMeasure V,
            transportCost 2 σ μ_X_pm ≤ ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure V) μ_X)
          (_hα : 0 < 1 + K / ρ_T2),
          (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
            (1 / 2 : ℝ) * I_v_T +
              (Real.sqrt A_T.toReal + Real.sqrt (A_T.toReal + 2 * (1 + K / ρ_T2) * ρ_T2 * I_v_T)) ^ 2 /
                (2 * (1 + K / ρ_T2) ^ 2 * ρ_T2) ∧
          (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
            (2 / ((1 + K / ρ_T2) ^ 2 * ρ_T2)) * A_T.toReal + (1 / 2 + 2 / (1 + K / ρ_T2)) * I_v_T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.space_time_lsi_nonpositive_boundary
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
