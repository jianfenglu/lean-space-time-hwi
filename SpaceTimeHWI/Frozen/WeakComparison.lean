/-
Li--Lu, arXiv:2611.04831v2, Theorem 4.1 (`thm:weak`): finite-action comparison inequality.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.WeakComparison

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 P

/-- **Theorem 4.1** (`thm:weak`): finite-action comparison inequality,
closed-time `W₂` continuity, entropy finiteness and chain rule, `C¹`
regularity of `D_σ`, `BV` regularity of `C_σ`, and the distributional
comparison inequality against every spatial comparator `σ ∈ P₂(ℝᵈ)` of
finite entropy relative to `μ_X`. -/
theorem finite_action_comparison :
    ∀ (T : ℝ) (hT : 0 ≤ T)
      (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
      (_hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v),
      let μ_X : Measure V := volume.withDensity (fun x : V => ENNReal.ofReal
        (Real.exp (-U x) / (∫ y, Real.exp (-U y))))
      let μ : Measure P := μ_X.prod (stdGaussian V)
      let I : (P → ℝ) → ℝ≥0∞ := fun q =>
        4 * ⨅ (G : P → V)
          (_ : LocallyIntegrableOn (fun z => Real.sqrt (q z)) (⊤ : Opens P) volume ∧
            LocallyIntegrableOn G (⊤ : Opens P) volume ∧
            ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
              (∫ z in (⊤ : Opens P), Real.sqrt (q z) * fderiv ℝ φ z (0, v)) =
                -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G z) v)),
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2) ∂μ
      ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
        (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
        (_hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
        (_hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
        (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
        (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤)
        (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤)
        (W : Z → V) (_hW : Measurable W)
        (_hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
          ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
          ∂volume.restrict (Ioo 0 T)) < ⊤)
        (_hFisher : (∫⁻ t, I (g (projIcc 0 T hT t))
          ∂volume.restrict (Ioo 0 T)) < ⊤),
      let κ : Kernel ℝ P := probabilityCurveKernel hT ν
      let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
      let w : P → ℝ := fun z =>
        (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
          (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
            Real.exp (-(‖z.2‖ ^ 2) / 2))
      let ρ : Z → ℝ := fun p => w p.2 * f p
      let F : Z → V := fun p => w p.2 • W p
      let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      let J : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
      (LocallyIntegrableOn J Ω volume ∧ ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
      (let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2);
        (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
        (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0))) ∧
      (∃ G : Z → V, StronglyMeasurable G ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          LocallyIntegrableOn (g (projIcc 0 T hT t)) (⊤ : Opens P) volume ∧
          LocallyIntegrableOn (fun z => G (t, z)) (⊤ : Opens P) volume ∧
          ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
            (∫ z in (⊤ : Opens P), g (projIcc 0 T hT t) z * fderiv ℝ φ z (0, v)) =
              -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G (t, z)) v)) ∧
        let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal;
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable
          (fun z => inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z) μ) ∧
          Integrable (fun t => ∫ z,
            ‖inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z‖ ∂μ)
            (volume.restrict (Ioo 0 T)) ∧
          IntervalIntegrable (fun t => ∫ z,
            inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z ∂μ) volume 0 T ∧
          (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT t) : Measure P) μ < ⊤) ∧
          AbsolutelyContinuousOnInterval H 0 T ∧
          ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
            H t - H s = ∫ u in s..t, ∫ z,
              inner ℝ (W (u, z)) (G (u, z)) / g (projIcc 0 T hT u) z ∂μ) ∧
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
          let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
            ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
          let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
          let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT t)
          let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
          let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT t)
          let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
          let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
          let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
          let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
          let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT t)
          let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 T hT t)
          let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT t)
          let Ctrl_ext : ℝ → ℝ := fun t => ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫ ∂μ
          Continuous D ∧
          Continuous C ∧
          (∀ t ∈ Icc 0 T, HasDerivWithinAt D_ext (C_ext t) (Icc 0 T) t) ∧
          (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
          (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
          BoundedVariationOn C_ext (Icc 0 T) ∧
          (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_X ≠ ⊤) ∧
          (IntegrableOn H_tot_ext (Ioo 0 T) volume ∧ IntegrableOn H_x_ext (Ioo 0 T) volume ∧
            IntegrableOn H_v_ext (Ioo 0 T) volume ∧ IntegrableOn Ctrl_ext (Ioo 0 T) volume) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫) μ) ∧
          (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
            (∀ t, 0 ≤ η t) →
            (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
                (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
              ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
            -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
                (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
              ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.finite_action_comparison
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
