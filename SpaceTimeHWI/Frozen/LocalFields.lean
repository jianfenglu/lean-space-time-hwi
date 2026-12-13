/-
Li--Lu, arXiv:2611.04831v2, Lemma A.3, including endpoint density limits.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.LocalFieldsAssembly

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal ContDiff RealInnerProductSpace Convolution Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Source A.3 with its standing potential, initial-data, current and genuine
weak-equation assumptions retained. The single score is constructed before
the compact set is chosen. Density representatives recover every original
time slice, and the velocity derivative in the score is the literal weak
derivative. Both normalized limits are genuine L2 limits; the density limits
are genuine local L1 limits, including both endpoint slices. -/
theorem local_fields_convergence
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
        ∂volume.restrict (Ioo 0 T)) < ⊤)
      (θ : P → ℝ) (_hθ : ContDiff ℝ ∞ θ) (_hcθ : HasCompactSupport θ)
      (_hθ0 : ∀ y, 0 ≤ θ y) (_hθmass : ∫ y, θ y = 1)
      (_hθcenter : (∫ y, θ y • y) = (0 : P)),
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
    let k : ℝ → ℝ → P → ℝ := fun ε t y =>
      (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2))
    let R : ℝ → Z → ℝ := fun ε p =>
      (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => ρ (p.1, z))) p.2
    let Fε : ℝ → Z → V := fun ε p =>
      (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => F (p.1, z))) p.2 +
        R ε p • gradient U p.2.1 -
        (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun z => ρ (p.1, z) • gradient U z.1)) p.2
    let Sε : ℝ → Z → V := fun ε p =>
      gradient (fun v => R ε (p.1, (p.2.1, v))) p.2.2 + R ε p • p.2.2
    (LocallyIntegrableOn J Ω volume ∧
      ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    Measurable ρ ∧ (∀ p, 0 ≤ ρ p) ∧
      (∀ s : Icc 0 T, (fun z => ρ (s.1, z)) =ᵐ[volume] fun z => w z * g s z) ∧
      ∃ S : Z → V, StronglyMeasurable S ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          LocallyIntegrableOn (fun z => ρ (t, z)) (⊤ : Opens P) volume ∧
          LocallyIntegrableOn (fun z => S (t, z) - ρ (t, z) • z.2)
            (⊤ : Opens P) volume ∧
          ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
            (∫ z in (⊤ : Opens P), ρ (t, z) * fderiv ℝ φ z (0, v)) =
              -(∫ z in (⊤ : Opens P),
                φ z * inner ℝ (S (t, z) - ρ (t, z) • z.2) v)) ∧
        (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod volume,
          ρ p = 0 → S p = 0 ∧ F p = 0) ∧
        ∀ (Q : Set P), IsCompact Q →
          let μQ := (volume.restrict (Ioo 0 T)).prod (volume.restrict Q)
          MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • F p) 2 μQ ∧
          MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • S p) 2 μQ ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            MemLp (fun p => (Real.sqrt (R ε p))⁻¹ • Fε ε p) 2 μQ ∧
            MemLp (fun p => (Real.sqrt (R ε p))⁻¹ • Sε ε p) 2 μQ) ∧
          Tendsto (fun ε : ℝ => eLpNorm
            (fun p => (Real.sqrt (R ε p))⁻¹ • Fε ε p - (Real.sqrt (ρ p))⁻¹ • F p)
            2 μQ) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε : ℝ => eLpNorm
            (fun p => (Real.sqrt (R ε p))⁻¹ • Sε ε p - (Real.sqrt (ρ p))⁻¹ • S p)
            2 μQ) (𝓝[>] 0) (𝓝 0) ∧
          Integrable ρ μQ ∧ (∀ ε : ℝ, 0 < ε → Integrable (R ε) μQ) ∧
          Tendsto (fun ε : ℝ => ∫ p, ‖R ε p - ρ p‖ ∂μQ) (𝓝[>] 0) (𝓝 0) ∧
          ∀ s : Icc 0 T,
            Integrable (fun z => ρ (s.1, z)) (volume.restrict Q) ∧
            (∀ ε : ℝ, 0 < ε → Integrable (fun z => R ε (s.1, z)) (volume.restrict Q)) ∧
            Tendsto (fun ε : ℝ => ∫ z, ‖R ε (s.1, z) - ρ (s.1, z)‖ ∂volume.restrict Q)
              (𝓝[>] 0) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.local_fields_from_original_gibbs_curve T hT U hU hZ _K _hHessian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
