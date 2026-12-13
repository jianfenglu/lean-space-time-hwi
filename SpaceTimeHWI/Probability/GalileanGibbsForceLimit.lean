/-
Actual local L1 convergence of the entropy-truncated Galilean force term.
-/
module

public import SpaceTimeHWI.Probability.GalileanGibbsRatioLimit
public import SpaceTimeHWI.Analysis.GalileanCurrentL1
public import SpaceTimeHWI.Analysis.EntropyTruncation

/-!
# The actual entropy-derivative force limit

The constructed entropy truncation has a bounded continuous first derivative.
The actual Gibbs ratios converge in measure, and the actual corrected current
converges in local L1. Their product therefore converges in genuine local L1.
The test's velocity derivative is a continuous linear-map field, bounded on
the given compact phase region, so it preserves this actual rate limit.

The density, ratio, and current limits are derived from the Galilean
construction. No limit, vacuum identity, or global force moment is a premise.
This ordinary provider does not assert the local endpoint chain rule.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace SpaceTimeHWI.Probability

private theorem clm_l1_limit
    {X E F ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {l : Filter ι}
    {p : ι → X → E} {p₀ : X → E}
    (hp : ∀ᶠ i in l, Integrable (p i) μ) (hp₀ : Integrable p₀ μ)
    (hlim : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0))
    {L : X → E →L[ℝ] F} (hL : AEStronglyMeasurable L μ)
    {C : ℝ≥0} (hC : ∀ᵐ x ∂μ, ‖L x‖ ≤ C) :
    Integrable (fun x => L x (p₀ x)) μ ∧
    (∀ᶠ i in l, Integrable (fun x => L x (p i x)) μ) ∧
    Tendsto (fun i => ∫ x, ‖L x (p i x) - L x (p₀ x)‖ ∂μ) l (𝓝 0) := by
  have hi {q : X → E} (hq : Integrable q μ) : Integrable (fun x => L x (q x)) μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).integrable_of_bilin_of_bdd_left
      (C : ℝ) hL hC hq
  refine ⟨hi hp₀, hp.mono (fun _ h => hi h), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (a := (0 : ℝ)) tendsto_const_nhds
    (by simpa only [mul_zero] using hlim.const_mul (C : ℝ))
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [hp] with i hpi
  calc
    _ ≤ ∫ x, (C : ℝ) * ‖p i x - p₀ x‖ ∂μ := by
      apply integral_mono_ae ((hi hpi).sub (hi hp₀)).norm
        ((hpi.sub hp₀).norm.const_mul (C : ℝ))
      filter_upwards [hC] with x hx
      change ‖L x (p i x) - L x (p₀ x)‖ ≤ (C : ℝ) * ‖p i x - p₀ x‖
      rw [← map_sub]
      exact ((L x).le_opNorm (p i x - p₀ x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    _ = _ := integral_const_mul _ _

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual first-derivative entropy force term has a genuine local L1
limit for every positive scale family tending to zero. Both coefficient
convergence and current convergence are derived from the construction. -/
theorem tendsto_gibbs_galilean_force_local
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hr0 : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hBfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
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
    let p : ι → Z → ℝ := fun i z =>
      deriv (entropyTruncation n) (R i z / w z.2) * fderiv ℝ ψ z.2 (0, F i z)
    let p₀ : Z → ℝ := fun z =>
      deriv (entropyTruncation n) (r z / w z.2) * fderiv ℝ ψ z.2 (0, B z)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    Integrable p₀ μQ ∧ (∀ᶠ i in l, Integrable (p i) μQ) ∧
    Tendsto (fun i => ∫ z, ‖p i z - p₀ z‖ ∂μQ) l (𝓝 0) := by
  intro w k R F p p₀ μQ
  have hεwithin : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  have hratio := tendsto_gibbs_galilean_ratio_local U hU hZ hr
    hθ hcθ hθ0 hmass hQ hε hεlim
  have hcurrent := eventually_integrable_and_tendsto_galilean_current_local_zero_right
    hU hθ hcθ hθ0 hmass hQ hT hr hr0 hB hBfinite
  have hFi : ∀ᶠ i in l, Integrable (F i) μQ := hεwithin.eventually hcurrent.2.1
  have hFlim : Tendsto (fun i => ∫ z, ‖F i z - B z‖ ∂μQ) l (𝓝 0) :=
    hcurrent.2.2.comp hεwithin
  obtain ⟨C, hC, hderiv, _hsecond, _hgrowth⟩ :=
    entropyTruncation_bounded_derivatives_and_growth n
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hbound (a : ℝ) : ‖deriv (entropyTruncation n) a‖ ≤ C' := by
    rw [Real.norm_eq_abs]
    exact hderiv a
  have hβ : Continuous (deriv (entropyTruncation n)) :=
    (entropyTruncation_contDiff n).continuous_deriv (by simp)
  have hcoeff := integral_norm_bounded_comp_smul_sub_tendsto_of_eventually_integrable
    (fun i => (hratio.1 i).aestronglyMeasurable) hratio.2.1.aestronglyMeasurable
    hratio.2.2.2 hβ hbound hFi hcurrent.1 hFlim
  have hcoeff0 : Integrable (fun z => deriv (entropyTruncation n) (r z / w z.2) • B z) μQ :=
    hcurrent.1.bdd_smul (C' : ℝ)
      (hβ.comp_aestronglyMeasurable hratio.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun z => hbound (r z / w z.2))
  let L : P → V →L[ℝ] ℝ := fun z => (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ V V)
  have hL : Continuous L := (hψ.continuous_fderiv one_ne_zero).clm_comp_const _
  obtain ⟨D, hD⟩ := hQ.exists_bound_of_continuousOn hL.continuousOn
  let D' : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hD' : ∀ᵐ z : Z ∂μQ, ‖L z.2‖ ≤ D' := by
    have hmem : ∀ᵐ z : Z ∂μQ, z.2 ∈ Q :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)
    filter_upwards [hmem] with z hz
    exact (hD z.2 hz).trans (le_max_left _ _)
  have hout := clm_l1_limit hcoeff.1 hcoeff0 hcoeff.2
    (hL.comp continuous_snd).aestronglyMeasurable hD'
  have hLapply (z : P) (a : ℝ) (v : V) :
      L z (a • v) = a * fderiv ℝ ψ z (0, v) := by
    rw [map_smul]
    rfl
  simpa only [Function.comp_def, hLapply] using hout

/-- The literal entropy-truncated force term converges along the full
positive epsilon limit, with genuine integrability on its tail. -/
theorem tendsto_gibbs_galilean_force_local_zero_right
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hr0 : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hBfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤)
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (n : ℕ) :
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
    let p : ℝ → Z → ℝ := fun ε z =>
      deriv (entropyTruncation n) (R ε z / w z.2) * fderiv ℝ ψ z.2 (0, F ε z)
    let p₀ : Z → ℝ := fun z =>
      deriv (entropyTruncation n) (r z / w z.2) * fderiv ℝ ψ z.2 (0, B z)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    Integrable p₀ μQ ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (p ε) μQ) ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖p ε z - p₀ z‖ ∂μQ) (𝓝[>] 0) (𝓝 0) := by
  intro w k R F p p₀ μQ
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_gibbs_galilean_force_local U hU hZ hT hr hr0 hB hBfinite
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
