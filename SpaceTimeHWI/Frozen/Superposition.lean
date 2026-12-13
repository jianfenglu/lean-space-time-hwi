/-
Li--Lu, arXiv:2611.04831v2, Lemma A.5, superposition and closed-time W2 continuity.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.SuperpositionAssembly

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)

/-- Lemma A.5 with every source standing assumption, trajectory superposition,
pathwise supremum second-moment bound, and closed-time `W₂` continuity. -/
theorem superposition_controlled_paths
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (c C₀ : ℝ) (hc : 0 ≤ c)
    (hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :
    let μ : Measure P :=
      (volume.withDensity (fun x : V => ENNReal.ofReal
        (Real.exp (-U x) / (∫ y, Real.exp (-U y))))).prod (stdGaussian V)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (_hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (_hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤)
      (W : ℝ × P → V) (_hW : Measurable W)
      (_hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := {
      toFun := fun t => (ν (projIcc 0 T hT t) : Measure P)
      measurable' := measurable_toMeasure_of_continuous
        (ν.continuous.comp continuous_projIcc) }
    let f : ℝ × P → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
        (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
          Real.exp (-(‖z.2‖ ^ 2) / 2))
    let ρ : ℝ × P → ℝ := fun p => w p.2 * f p
    let F : ℝ × P → V := fun p => w p.2 • W p
    let Ω : Opens (ℝ × P) := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J : ℝ × P → ℝ × P := fun p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
    (LocallyIntegrableOn J Ω volume ∧
      ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2)
    (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0)) ∧
      ∃ A : ℝ × P → V, Measurable A ∧
        (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod volume, ρ p • A p = F p) ∧
        (∫⁻ t, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
          ∂(ν (projIcc 0 T hT t) : Measure P) ∂volume.restrict (Ioo 0 T)) =
          (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
            ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂volume.restrict (Ioo 0 T)) ∧
        ∃ Q : ProbabilityMeasure C(Icc 0 T, P),
          (∀ t : Icc 0 T, Q.map (fun Z : C(Icc 0 T, P) => Z t) = ν t) ∧
          (∀ᵐ Z : C(Icc 0 T, P) ∂(Q : Measure C(Icc 0 T, P)),
            AbsolutelyContinuousOnInterval (fun t => Z (projIcc 0 T hT t)) 0 T ∧
            ∀ᵐ t ∂volume.restrict (Icc 0 T),
              HasDerivAt (fun s => Z (projIcc 0 T hT s))
                ((Z (projIcc 0 T hT t)).2,
                  -gradient U (Z (projIcc 0 T hT t)).1 + A (t, Z (projIcc 0 T hT t))) t) ∧
          (∫⁻ Z : C(Icc 0 T, P),
            (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
              ∂(Q : Measure C(Icc 0 T, P))) ≤
            ENNReal.ofReal (2 * Real.exp ((2 * c + 1) * T)) *
              ((∫⁻ z : P, ENNReal.ofReal
                (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
                ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) +
              ENNReal.ofReal (1 / 2 : ℝ) *
                ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
                  ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
                  ∂volume.restrict (Ioo 0 T)) ∧
          (∫⁻ Z : C(Icc 0 T, P),
            (⨆ t : Icc 0 T, ENNReal.ofReal (‖(Z t).1‖ ^ 2 + ‖(Z t).2‖ ^ 2))
              ∂(Q : Measure C(Icc 0 T, P))) < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.superposition_from_original_gibbs_curve T hT U hU hZ K hHessian c C₀ hc hE
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
