/-
Li--Lu, arXiv:2611.04831v2, Lemma A.4, including all endpoint traces.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.LocalChainLiteral

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal ContDiff RealInnerProductSpace Convolution Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Source A.4 with the standing potential, reference second moment, initial
second moment and entropy, literal current action and genuine weak equation.
One original weak velocity gradient precedes every index, characterized
smooth truncation, compact test and pair of ordered closed endpoints. -/
theorem local_renormalization
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (_K : ℝ)
    (_hHessian : ∀ x v, _K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ : Measure P :=
      (volume.withDensity (fun x : V => ENNReal.ofReal
        (Real.exp (-U x) / (∫ y, Real.exp (-U y))))).prod (stdGaussian V)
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
    let κ : Kernel ℝ P := {
      toFun := fun t => (ν (projIcc 0 T hT t) : Measure P)
      measurable' := measurable_toMeasure_of_continuous
        (ν.continuous.comp continuous_projIcc) }
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
        Real.exp (-(‖z.2‖ ^ 2) / 2))
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let F : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J : Z → Z := fun p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
    (LocallyIntegrableOn J Ω volume ∧
      ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    ∃ G : Z → V, StronglyMeasurable G ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        LocallyIntegrableOn (g (projIcc 0 T hT t)) (⊤ : Opens P) volume ∧
        LocallyIntegrableOn (fun z => G (t, z)) (⊤ : Opens P) volume ∧
        ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
          (∫ z in (⊤ : Opens P), g (projIcc 0 T hT t) z * fderiv ℝ φ z (0, v)) =
            -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G (t, z)) v)) ∧
      ∀ (n : ℕ) (β : ℝ → ℝ), ContDiff ℝ ∞ β →
        (∀ r : ℝ, 0 < r → deriv (deriv β) r =
          (Real.smoothTransition (((n : ℝ) + 2) * r - 1) *
            Real.smoothTransition ((n : ℝ) + 2 - r)) / r) →
        β 1 = 0 → deriv β 1 = 0 →
      ∀ ψ : 𝓓((⊤ : Opens P), ℝ),
      let Q : Z → ℝ := fun p =>
        β (g (projIcc 0 T hT p.1) p.2) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
          deriv β (g (projIcc 0 T hT p.1) p.2) * fderiv ℝ ψ p.2 (0, W p) +
          ψ p.2 * (deriv (deriv β) (g (projIcc 0 T hT p.1) p.2) * inner ℝ (W p) (G p))
      let H : ℝ → ℝ := fun t => ∫ z, ψ z * β (g (projIcc 0 T hT t) z) ∂μ
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun z => Q (t, z)) μ) ∧
        Integrable (fun t => ∫ z, ‖Q (t, z)‖ ∂μ) (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun z => ψ z * β (g (projIcc 0 T hT t) z)) μ) ∧
        IntervalIntegrable (fun t => ∫ z, Q (t, z) ∂μ) volume 0 T ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
          H t - H s = ∫ u in s..t, ∫ z, Q (u, z) ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.local_chain_from_original_gibbs_curve T hT U hU hZ _K _hHessian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
