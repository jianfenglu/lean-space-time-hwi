/-
Actual local L1 convergence of the renormalized Galilean mixed term.
-/
module

public import SpaceTimeHWI.Probability.GalileanGibbsRatioLimit
public import SpaceTimeHWI.Analysis.GalileanFields
public import SpaceTimeHWI.Analysis.GalileanScore
public import SpaceTimeHWI.Analysis.L2ProductConvergence
public import SpaceTimeHWI.Analysis.EntropyTruncationCoefficient

/-!
# The actual mixed-field limit

The literal Galilean corrected current and classical ordinary score have
the proved strong normalized L2 limits. Their product converges in local
L1. The actual Gibbs density ratios converge in measure, so the constructed
bounded entropy cutoff may vary with the scale. A compact-region test
multiplier preserves the genuine L1 limit.

All smoothing and coefficient limits are derived. The assumptions are the
original joint density, finite current and score actions, and actual weak
velocity derivative. Obtaining those joint objects from a narrowly
continuous Gibbs source curve is a separate source bridge.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Convolution ENNReal NNReal Topology RealInnerProductSpace

namespace SpaceTimeHWI.Probability

private theorem tested_l1_limit
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    {p : ι → X → ℝ} {p₀ ψ : X → ℝ}
    (hp : ∀ᶠ i in l, Integrable (p i) μ) (hp₀ : Integrable p₀ μ)
    (hlim : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0))
    (hψ : AEStronglyMeasurable ψ μ) {C : ℝ≥0} (hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) :
    Integrable (fun x => ψ x * p₀ x) μ ∧
    (∀ᶠ i in l, Integrable (fun x => ψ x * p i x) μ) ∧
    Tendsto (fun i => ∫ x, ‖ψ x * p i x - ψ x * p₀ x‖ ∂μ) l (𝓝 0) := by
  have hi₀ := hp₀.bdd_mul hψ hC
  refine ⟨hi₀, hp.mono (fun _ hi => hi.bdd_mul hψ hC), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (a := (0 : ℝ)) tendsto_const_nhds
    (by simpa only [mul_zero] using hlim.const_mul (C : ℝ))
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [hp] with i hi
  calc
    _ ≤ ∫ x, (C : ℝ) * ‖p i x - p₀ x‖ ∂μ := by
      apply integral_mono_ae ((hi.bdd_mul hψ hC).sub hi₀).norm
        ((hi.sub hp₀).norm.const_mul (C : ℝ))
      filter_upwards [hC] with x hx
      change ‖ψ x * p i x - ψ x * p₀ x‖ ≤ (C : ℝ) * ‖p i x - p₀ x‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = _ := integral_const_mul _ _

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal entropy-truncated normalized current/score term converges
in local L1 for the actual Galilean convolution and corrections. No field,
ratio, or product convergence is assumed. -/
theorem tendsto_gibbs_galilean_mixed_local
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hr0 : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B S : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hS : AEStronglyMeasurable S (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hBfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    (hSfinite : (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    (hweak : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo 0 T),
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => r (t, z)) (fun z => S (t, z) - r (t, z) • z.2))
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : Continuous ψ)
    (n : ℕ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l (𝓝 0)) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let k : ι → ℝ → P → ℝ := fun i t y =>
      (ε i ^ (2 * d))⁻¹ * θ ((ε i)⁻¹ • (y.1 - t • y.2, y.2))
    let R : ι → Z → ℝ := fun i z =>
      (k i z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let F : ι → Z → V := fun i z =>
      (k i z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => B (z.1, y))) z.2 +
        R i z • gradient U z.2.1 -
        (k i z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun y => r (z.1, y) • gradient U y.1)) z.2
    let G : ι → Z → V := fun i z =>
      gradient (fun v : V => R i (z.1, (z.2.1, v))) z.2.2 + R i z • z.2.2
    let p : ι → Z → ℝ := fun i z =>
      ψ z.2 * (entropyCutoff n (R i z / w z.2) *
        ⟪(Real.sqrt (R i z))⁻¹ • F i z, (Real.sqrt (R i z))⁻¹ • G i z⟫)
    let p₀ : Z → ℝ := fun z =>
      ψ z.2 * (entropyCutoff n (r z / w z.2) *
        ⟪(Real.sqrt (r z))⁻¹ • B z, (Real.sqrt (r z))⁻¹ • S z⟫)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    Integrable p₀ μQ ∧ (∀ᶠ i in l, Integrable (p i) μQ) ∧
    Tendsto (fun i => ∫ z, ‖p i z - p₀ z‖ ∂μQ) l (𝓝 0) := by
  intro w k R F G p p₀ μQ
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let μ := ν.prod (volume : Measure P)
  have hμ : μQ ≤ μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hεwithin : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  have hratio := tendsto_gibbs_galilean_ratio_local U hU hZ hr
    hθ.continuous hcθ hθ0 hmass hQ hε hεlim
  have hFnorm : Tendsto (fun i => eLpNorm (fun z : Z =>
      (Real.sqrt (R i z))⁻¹ • F i z - (Real.sqrt (r z))⁻¹ • B z) 2 μQ) l (𝓝 0) :=
    (tendsto_normalized_galilean_corrected_current_zero_right
      hU hθ.continuous hcθ hθ0 hmass hQ hT hr hr0 hB hBfinite).comp hεwithin
  have hGglobal : Tendsto (fun i => eLpNorm (fun z : Z =>
      (Real.sqrt (R i z))⁻¹ • G i z - (Real.sqrt (r z))⁻¹ • S z) 2 μ) l (𝓝 0) :=
    (tendsto_normalized_galilean_score_zero_right hθ hcθ hθ0 hmass hr hr0 hS hSfinite hweak).comp
      hεwithin
  have hGnorm : Tendsto (fun i => eLpNorm (fun z : Z =>
      (Real.sqrt (R i z))⁻¹ • G i z - (Real.sqrt (r z))⁻¹ • S z) 2 μQ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGglobal
      (fun _ => bot_le) (fun i => eLpNorm_mono_measure _ hμ)
  have hB0 : MemLp (fun z => (Real.sqrt (r z))⁻¹ • B z) 2 μQ :=
    MemLp.mono_measure hμ (memLp_inv_sqrt_smul_of_real_action hr.aemeasurable hr0 hB hBfinite)
  have hS0 : MemLp (fun z => (Real.sqrt (r z))⁻¹ • S z) 2 μQ :=
    MemLp.mono_measure hμ (memLp_inv_sqrt_smul_of_real_action hr.aemeasurable hr0 hS hSfinite)
  have hcut (a : ℝ) : ‖entropyCutoff n a‖ ≤ (1 : ℝ≥0) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyCutoff_nonneg n a)]
    exact entropyCutoff_le_one n a
  have hproduct := integral_norm_bounded_comp_bilin_sub_tendsto (innerSL ℝ)
    (fun i => (hratio.1 i).aestronglyMeasurable) hratio.2.1.aestronglyMeasurable hratio.2.2.2
    (entropyCutoff_contDiff n).continuous hcut hB0 hS0 hFnorm hGnorm
  have hproduct0 : Integrable (fun z => entropyCutoff n (r z / w z.2) *
      ⟪(Real.sqrt (r z))⁻¹ • B z, (Real.sqrt (r z))⁻¹ • S z⟫) μQ :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hB0 hS0)).bdd_mul
      ((entropyCutoff_contDiff n).continuous.comp_aestronglyMeasurable
        hratio.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun z => hcut (r z / w z.2))
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hψ.continuousOn
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hC' : ∀ᵐ z : Z ∂μQ, ‖ψ z.2‖ ≤ C' := by
    have hmem : ∀ᵐ z : Z ∂μQ, z.2 ∈ Q :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)
    filter_upwards [hmem] with z hz
    exact (hC z.2 hz).trans (le_max_left _ _)
  exact tested_l1_limit hproduct.1 hproduct0 hproduct.2
    (hψ.comp continuous_snd).aestronglyMeasurable hC'

/-- The actual mixed-term limit on the full literal parameter `epsilon ↓ 0`,
with eventual integrability proved and no subsequence chosen. -/
theorem tendsto_gibbs_galilean_mixed_local_zero_right
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hr0 : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B S : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hS : AEStronglyMeasurable S (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hBfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    (hSfinite : (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    (hweak : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo 0 T),
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => r (t, z)) (fun z => S (t, z) - r (t, z) • z.2))
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let k : ℝ → ℝ → P → ℝ := fun ε t y =>
      (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2))
    let R : ℝ → Z → ℝ := fun ε z =>
      (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let F : ℝ → Z → V := fun ε z =>
      (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => B (z.1, y))) z.2 +
        R ε z • gradient U z.2.1 -
        (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun y => r (z.1, y) • gradient U y.1)) z.2
    let G : ℝ → Z → V := fun ε z =>
      gradient (fun v : V => R ε (z.1, (z.2.1, v))) z.2.2 + R ε z • z.2.2
    let p : ℝ → Z → ℝ := fun ε z =>
      ψ z.2 * (entropyCutoff n (R ε z / w z.2) *
        ⟪(Real.sqrt (R ε z))⁻¹ • F ε z, (Real.sqrt (R ε z))⁻¹ • G ε z⟫)
    let p₀ : Z → ℝ := fun z =>
      ψ z.2 * (entropyCutoff n (r z / w z.2) *
        ⟪(Real.sqrt (r z))⁻¹ • B z, (Real.sqrt (r z))⁻¹ • S z⟫)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    Integrable p₀ μQ ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (p ε) μQ) ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖p ε z - p₀ z‖ ∂μQ) (𝓝[>] 0) (𝓝 0) := by
  intro w k R F G p p₀ μQ
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_gibbs_galilean_mixed_local U hU hZ hT hr hr0 hB hS hBfinite hSfinite hweak
    hθ hcθ hθ0 hmass hQ hψ n (fun a : {a : ℝ // 0 < a} => a.property) hconv
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  refine ⟨h.1, ?_, ?_⟩
  · rw [← hmap]
    exact h.2.1
  · rw [← hmap]
    exact tendsto_map'_iff.mpr h.2.2

end SpaceTimeHWI.Probability

end
