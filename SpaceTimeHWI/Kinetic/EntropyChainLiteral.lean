module

public import SpaceTimeHWI.Kinetic.GibbsEntropyChain

/-!
# Literal source surface for the entropy chain

All standing potential, reference-moment and initial-data assumptions from
Theorem 4.1 are retained. The reference measure, weak Fisher functional,
canonical joint density, original current and weak PDE are literal in the
type. One genuine weak velocity gradient is constructed. The literal rate has
integrable spatial fibers almost everywhere, an integrable absolute spatial
integral in time, and an interval-integrable signed rate. Finite entropy,
absolute continuity and every ordered closed-endpoint identity follow from
the original data. This provider is below any eventual frozen source export.
-/

public section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal ContDiff RealInnerProductSpace Convolution Topology Distributions

namespace SpaceTimeHWI.Kinetic
set_option autoImplicit false
attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Proposition A.1 with every source standing assumption and the literal
current/weak-gradient entropy pairing, including both closed endpoints. -/
theorem entropy_chain_from_original_gibbs_curve
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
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
      let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal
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
            inner ℝ (W (u, z)) (G (u, z)) / g (projIcc 0 T hT u) z ∂μ := by
  intro μ I _hμ2 ν g hg0 hmass hν _hinitial2 hinitialEntropy W hW hcontrol hFisher
    κ f w ρ F Ω J hweak
  have hFisher' : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤ := hFisher
  have hweak' : HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))) := by
    simpa only [HasWeakDivergenceZero, J, neg_smul] using hweak
  obtain ⟨G, hG, hweakG, hfiber, habsolute, hrate, hfinite, hAC, hchain⟩ :=
    gibbs_source_entropy_chain hT U hU hZ hHessian ν g hg0 hmass hν
      hinitialEntropy W hW hcontrol hFisher' hweak'
  refine ⟨G, hG, hweakG, ?_⟩
  intro H
  refine ⟨hfiber, habsolute, hrate, fun t ht => (hfinite t ht).1, hAC, ?_⟩
  intro s hs t ht _hst
  exact hchain s hs t ht

end SpaceTimeHWI.Kinetic

end
