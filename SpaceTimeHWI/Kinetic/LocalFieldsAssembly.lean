/-
Local Galilean field convergence from the complete original Gibbs source inputs.
-/
module

public import SpaceTimeHWI.Kinetic.GibbsSourceCurrent
public import SpaceTimeHWI.Analysis.GalileanFieldMembership
public import SpaceTimeHWI.Probability.Entropy

/-!
# Local fields from the original narrow Gibbs curve

This assembly keeps the original source assumptions, including the potential,
initial moments and entropy, literal current action, genuine weak kinetic
current equation, and centered compact smoothing kernel. The full extended
square-root Fisher expression, Gibbs law, clamped kernel, and weak velocity
score are displayed literally in the type.

The actual jointly measurable density recovers every prescribed original
slice. One ordinary score is constructed before the compact set is chosen.
The normalized fields and their small-scale approximants belong to L2, their
actual local L2 differences tend to zero, and the smoothed density converges
in genuine local joint and fixed-time L1, including both endpoint slices.

The proof assembles the reviewed original-density/current/Fisher bridges and
Galilean convergence providers. An exact numbered source anchor is handled
separately from this ordinary provider.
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

/-- Source A.3 with its standing potential, initial-data, current and genuine
weak-equation assumptions retained. The single score is constructed before
the compact set is chosen. Density representatives recover every original
time slice, and the velocity derivative in the score is the literal weak
derivative. Both normalized limits are genuine L2 limits; the density limits
are genuine local L1 limits, including both endpoint slices. -/
theorem local_fields_from_original_gibbs_curve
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
              (𝓝[>] 0) (𝓝 0) := by
  intro μ I _hμ2 ν g hg0 hmass hν _hinitial2 _hinitialEntropy W hW hcontrol hFisher
    θ hθ hcθ hθ0 hθmass _hθcenter κ f w ρ F Ω J k R Fε Sε _hweak
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hFisher' : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂τ) < ⊤ := hFisher
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hρint : Integrable ρ (τ.prod volume) := hdensity.2.2.2.2.1
  have hρ0 : ∀ᵐ p ∂τ.prod volume, 0 ≤ ρ p := Eventually.of_forall hdensity.2.1
  have hcurrent := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g
    hg0 hmass hν W hW hcontrol
  have hF : Measurable F := hcurrent.1
  have hFfinite : (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)
      ∂τ.prod volume) ≠ ⊤ := by
    exact (hcurrent.2.2.2.2.trans_lt hcontrol).ne
  obtain ⟨S, hS, _, hSnorm, hSzero, hweak, hSaction⟩ :=
    narrow_gibbs_curve_joint_score hT τ U hU hZ ν g hg0 hmass hν hFisher'
  have hSfinite : (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)
      ∂τ.prod volume) ≠ ⊤ := by
    exact (hSaction.trans_lt hFisher').ne
  have hRi (ε : ℝ) (hε : 0 < ε) : Integrable (R ε) (τ.prod volume) :=
    integrable_galilean_convolution
      (integrable_scaledPhaseKernel (hθ.continuous.integrable_of_hasCompactSupport hcθ) hε)
      hρint
  have hRsi (s : Icc 0 T) (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun z => R ε (s.1, z)) volume :=
    integrable_galilean_phase_convolution s.1
      (integrable_scaledPhaseKernel (hθ.continuous.integrable_of_hasCompactSupport hcθ) hε)
      (hdensity.2.2.1 s.1).1
  refine ⟨hdensity.1, hdensity.2.1, hdensity.2.2.2.1, S, hS, hweak, ?_, ?_⟩
  · filter_upwards [hcurrent.2.2.2.1] with p hp
    intro hz
    exact ⟨hSzero p hz, hp hz⟩
  · intro Q hQ μQ
    have hμQ : μQ ≤ τ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
    refine ⟨hcurrent.2.2.1.mono_measure hμQ, hSnorm.mono_measure hμQ,
      ?_, ?_, ?_, hρint.mono_measure hμQ, ?_, ?_, ?_⟩
    · intro ε hε hεone
      refine ⟨memLp_normalized_galilean_corrected_current hU hθ.continuous hcθ hθ0 hθmass
        hQ hT hρint hρ0 hF.aestronglyMeasurable hFfinite hε hεone, ?_⟩
      exact (memLp_normalized_galilean_score hθ hcθ hθ0 hθmass hρint hρ0
        hS.aestronglyMeasurable hSfinite hweak hε).mono_measure hμQ
    · exact tendsto_normalized_galilean_corrected_current_zero_right hU hθ.continuous hcθ
        hθ0 hθmass hQ hT hρint hρ0 hF.aestronglyMeasurable hFfinite
    · have hglobal : Tendsto (fun ε : ℝ => eLpNorm
          (fun p => (Real.sqrt (R ε p))⁻¹ • Sε ε p - (Real.sqrt (ρ p))⁻¹ • S p)
          2 (τ.prod volume)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_normalized_galilean_score_zero_right hθ hcθ hθ0 hθmass hρint hρ0
          hS.aestronglyMeasurable hSfinite hweak
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
        (fun _ => bot_le) (fun ε => eLpNorm_mono_measure _ hμQ)
    · intro ε hε
      exact (hRi ε hε).mono_measure hμQ
    · have hglobal := tendsto_integral_norm_scaled_galilean_convolution hθ.continuous
        hcθ hθ0 hθmass hρint
      refine squeeze_zero' (Eventually.of_forall fun _ =>
        integral_nonneg fun _ => norm_nonneg _) ?_ hglobal
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact integral_mono_measure hμQ (Eventually.of_forall fun _ => norm_nonneg _)
        ((hRi ε hε).sub hρint).norm
    · intro s
      refine ⟨(hdensity.2.2.1 s.1).1.integrableOn, ?_, ?_⟩
      · intro ε hε
        exact (hRsi s ε hε).integrableOn
      · have hglobal := tendsto_integral_norm_scaled_galilean_phase_convolution s.1
          hθ.continuous hcθ hθ0 hθmass (hdensity.2.2.1 s.1).1
        refine squeeze_zero' (Eventually.of_forall fun _ =>
          integral_nonneg fun _ => norm_nonneg _) ?_ hglobal
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => norm_nonneg _)
          ((hRsi s ε hε).sub (hdensity.2.2.1 s.1).1).norm

end SpaceTimeHWI.Kinetic

end
