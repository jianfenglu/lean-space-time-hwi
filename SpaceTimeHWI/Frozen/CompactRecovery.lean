/-
Li--Lu, arXiv:2611.04831v2, Theorem A.7 (`thm:recovery`), diagonal compact smooth recovery.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.CompactRecoveryAssembly

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Kinetic
open scoped ENNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Theorem A.7 (`thm:recovery`): under the exact literal assumptions of Theorem 4.1
(`thm:weak`), there exist globally smooth, uniformly compactly supported (in phase space)
density-current approximations solving the weak continuity equation and converging in uniform
`W₂`, weighted `L¹`, current `L¹`, action, strong `L²` normalized currents, and both pointwise
and `L¹(0, T)` total and spatial-marginal entropies. -/
theorem compact_recovery
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ_X : Measure V := volume.withDensity (fun x : V => ENNReal.ofReal
      (Real.exp (-U x) / (∫ y, Real.exp (-U y))))
    let μ : Measure P := μ_X.prod (stdGaussian V)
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
      (_hFisher : (∫⁻ t,
        4 * ⨅ (G : P → V)
          (_ : LocallyIntegrableOn (fun z => Real.sqrt (g (projIcc 0 T hT t) z)) (⊤ : Opens P) volume ∧
            LocallyIntegrableOn G (⊤ : Opens P) volume ∧
            ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
              (∫ z in (⊤ : Opens P), Real.sqrt (g (projIcc 0 T hT t) z) * fderiv ℝ φ z (0, v)) =
                -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G z) v)),
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2) ∂μ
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
    ∃ (R_bnd : ℕ → ℝ) (ν_k : ℕ → C(Icc 0 T, ProbabilityMeasure P))
      (ρ_k : ℕ → Z → ℝ) (F_k : ℕ → Z → V),
      (∀ k : ℕ,
        0 ≤ R_bnd k ∧
        ContDiff ℝ ∞ (ρ_k k) ∧
        ContDiff ℝ ∞ (F_k k) ∧
        (∀ p : Z, 0 ≤ ρ_k k p) ∧
        (∀ p : Z, ρ_k k p = 0 → F_k k p = 0) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R_bnd k) → ρ_k k p = 0 ∧ F_k k p = 0) ∧
        (∀ t ∈ Icc 0 T, (∫ z : P, ρ_k k (t, z)) = 1) ∧
        (∀ t : Icc 0 T, (ν_k k t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_k k (t.1, z)))) ∧
        (∀ t : Icc 0 T, (ν_k k t : Measure P) (Metric.closedBall (0 : P) (R_bnd k))ᶜ = 0) ∧
        HasWeakDivergenceZero Ω volume
          (fun p => (ρ_k k p, (ρ_k k p • p.2.2, -(ρ_k k p • gradient U p.2.1) + F_k k p))) ∧
        Integrable (F_k k) ((volume.restrict (Ioo 0 T)).prod volume) ∧
        ((∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) < ⊤) ∧
        (∀ t : Icc 0 T, klDiv (ν_k k t : Measure P) μ ≠ ⊤ ∧
          klDiv ((ν_k k t : Measure P).fst) μ_X ≠ ⊤)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t : Icc 0 T,
        wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
          ENNReal.ofReal ε) ∧
      Tendsto (fun k => ⨆ t : Icc 0 T,
        wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)))
        atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k k p - F p‖) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) atTop
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p))) ∧
      Tendsto (fun k => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)).toReal) atTop
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal) ∧
      Tendsto (fun k => eLpNorm
        (fun p => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p)
        2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        ‖(Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) atTop (𝓝 0) ∧
      (∀ t : Icc 0 T, Tendsto (fun k => (klDiv (ν_k k t : Measure P) μ).toReal)
        atTop (𝓝 (klDiv (ν t : Measure P) μ).toReal)) ∧
      (∀ t : Icc 0 T, Tendsto (fun k => (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal)
        atTop (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal)) ∧
      Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv (ν_k k (projIcc 0 T hT t) : Measure P) μ).toReal -
          (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal|) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv ((ν_k k (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal -
          (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal|) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.compact_recovery_of_original_gibbs_curve T hT U hU hZ K hHessian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
