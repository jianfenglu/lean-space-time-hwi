/-
Li--Lu, arXiv:2611.04831v2, Theorem 5.2 (`thm:long-lsi`): boundary-free space-time LSI.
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

/-- **Theorem 5.2** (`thm:long-lsi`): Boundary-free space-time LSI on arbitrary
positive time intervals `(0, T)` with a universal constant `C > 0` (independent
of `d`, `T`, `U`, `K`, `ρ_T2`, and the path) and optimal `T⁻²` short-time scaling. -/
theorem space_time_lsi_boundary_free :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d : ℕ} (T : ℝ) (_hT : 0 < T)
      (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ) (_hK : K ≤ 0)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
      (ρ_T2 : ℝ) (_hρ_T2 : 0 < ρ_T2)
      (_hα : 0 < 1 + K / ρ_T2),
    let μ_X : Measure (EuclideanSpace ℝ (Fin d)) := gibbsMeasure volume U hZ
    let κ_v : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := μ_X.prod κ_v
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    let μ_X_pm : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      transportCost 2 σ μ_X_pm ≤
        ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d))) μ_X) →
    ∀ (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, _hT.le⟩⟩ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) < ⊤)
      (_hinitialEntropy : klDiv
        (ν ⟨0, ⟨le_rfl, _hT.le⟩⟩ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μ < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT.le t))
        (hg0 (projIcc 0 T _hT.le t)) (hmass (projIcc 0 T _hT.le t))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ := probabilityCurveKernel _hT.le ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun p => w p.2 * f p
    let Ω : Opens (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      ⟨Ioo 0 T ×ˢ (univ : Set _), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) →
        ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      fun W p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    let Admissible : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) → Prop :=
      fun W => Measurable W ∧ LocallyIntegrableOn (J_curr W) Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0
    let Action : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun W =>
      (ENNReal.ofReal T)⁻¹ * ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T _hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
    let A_T : ℝ≥0∞ := ⨅ (W : _) (_ : Admissible W), Action W
    let I_v_T : ℝ := ((∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT.le t))
      (hg0 (projIcc 0 T _hT.le t)) (hmass (projIcc 0 T _hT.le t))
      ∂volume.restrict (Ioo 0 T)).toReal) / T
    let α := 1 + K / ρ_T2
    (∃ W₀, Admissible W₀ ∧ Action W₀ < ⊤) →
    klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
    A_T < ⊤ ∧
    (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
      (C / α ^ 2) * (max 1 (1 / (ρ_T2 * T ^ 2)) * I_v_T + ρ_T2⁻¹ * A_T.toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.space_time_lsi_boundary_free
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
