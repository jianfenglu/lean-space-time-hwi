/-
Li--Lu, arXiv:2611.04831v2, Lemma 4.3 (`lem:compact-comparison`), comparison for compactly supported paths.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.CompactComparison

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Interval BoundedContinuousFunction

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Lemma 4.3** (`lem:compact-comparison`, `arXiv:2611.04831v2` lines 918–970):
under semiconvexity `∇²U ⪰ K Id` (no upper Hessian bound assumed), any smooth compactly
supported normalized solution `(ρ, F)` of finite quadratic action solving the controlled
continuity equation satisfies the second-order and first-order distributional comparison
inequalities for every `σ ∈ P₂(V)` with finite entropy relative to `μ_X`. -/
theorem compact_comparison :
    ∀ {T : ℝ} (hT : 0 < T) {U : V → ℝ}
      (_hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (_hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
      {K : ℝ} (_hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
      {ρ : Z → ℝ} (_hρ_cd : ContDiff ℝ ∞ ρ) (_hρ_nn : ∀ p : Z, 0 ≤ ρ p)
      {F : Z → V} (_hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
      (_hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
      (_hmass : ∀ t ∈ Icc 0 T, (∫ z : P, ρ (t, z)) = 1)
      (_hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
        (fun p : Z => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))))
      (_haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
      {σ : ProbabilityMeasure V}
      (_hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
      (_hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P))
      (_hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z)))),
      ∃ T_opt : Icc 0 T → V → V,
        (∀ t : Icc 0 T, Measurable (T_opt t) ∧
          ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
            transportCost 2 ((ν t).map Prod.fst) σ) ∧
        (let μX : Measure V := gibbsMeasure volume U hZ
        let μ : Measure P := μX.prod (stdGaussian V)
        let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
          ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
        let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
        let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
        let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
        let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
        let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
        let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
        let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
        let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
        let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F (t.1, z), z.1 - T_opt t z.1⟫
        let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
        let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
        let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
        Continuous D ∧
        Continuous C ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
        (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
        (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
        Continuous H_tot ∧
        Continuous H_x ∧
        Continuous H_v ∧
        IntegrableOn Ctrl_ext (Ioo 0 T) volume ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
          (∀ t, 0 ≤ η t) →
          (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
          -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.exists_optimal_map_compact_comparison
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
