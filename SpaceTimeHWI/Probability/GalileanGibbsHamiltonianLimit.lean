/-
Actual local L1 convergence of the entropy-truncated Hamiltonian term.
-/
module

public import SpaceTimeHWI.Probability.GalileanGibbsRatioLimit
public import SpaceTimeHWI.Analysis.EntropyTruncation
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The actual Hamiltonian entropy limit

The actual local Gibbs density ratios converge in L1. The constructed entropy
truncation is globally Lipschitz, including at zero density. Multiplication by
the continuous Gibbs weight times the test's Hamiltonian derivative preserves
the limit on every compact phase region. Finite local spacetime measure
handles the truncation's nonzero value at vacuum and gives genuine L1
membership for the target and every positive-scale approximation.

No entropy finiteness, global force moment, or assumed smoothing limit enters
this ordinary provider. The time-chain and endpoint passage remain separate.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace SpaceTimeHWI.Probability

private theorem lipschitz_tested_l1_limit
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {l : Filter ι} {q : ι → X → ℝ} {q₀ : X → ℝ}
    (hq : ∀ i, Integrable (q i) μ) (hq₀ : Integrable q₀ μ)
    (hlim : Tendsto (fun i => ∫ x, ‖q i x - q₀ x‖ ∂μ) l (𝓝 0))
    {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β)
    {m : X → ℝ} (hm : AEStronglyMeasurable m μ)
    {C : ℝ≥0} (hC : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    (∀ i, Integrable (fun x => m x * β (q i x)) μ) ∧
    Integrable (fun x => m x * β (q₀ x)) μ ∧
    Tendsto (fun i => ∫ x, ‖m x * β (q i x) - m x * β (q₀ x)‖ ∂μ)
      l (𝓝 0) := by
  have hi {r : X → ℝ} (hr : Integrable r μ) : Integrable (fun x => β (r x)) μ := by
    apply ((hr.norm.const_mul (K : ℝ)).add (integrable_const ‖β 0‖)).mono'
      (hβ.continuous.comp_aestronglyMeasurable hr.aestronglyMeasurable)
    filter_upwards with x
    calc
      ‖β (r x)‖ ≤ ‖β (r x) - β 0‖ + ‖β 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖r x‖ + ‖β 0‖ := by
        exact add_le_add (by simpa only [sub_zero] using hβ.norm_sub_le (r x) 0) le_rfl
  have hmi (i : ι) := (hi (hq i)).bdd_mul hm hC
  have hmi₀ := (hi hq₀).bdd_mul hm hC
  refine ⟨hmi, hmi₀, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i => ?_) (by simpa only [mul_zero] using hlim.const_mul ((C : ℝ) * K))
  calc
    _ ≤ ∫ x, ((C : ℝ) * K) * ‖q i x - q₀ x‖ ∂μ := by
      apply integral_mono_ae ((hmi i).sub hmi₀).norm
        ((hq i).sub hq₀ |>.norm.const_mul ((C : ℝ) * K))
      filter_upwards [hC] with x hx
      change ‖m x * β (q i x) - m x * β (q₀ x)‖ ≤
        ((C : ℝ) * K) * ‖q i x - q₀ x‖
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul hx (hβ.norm_sub_le _ _) (norm_nonneg _) C.coe_nonneg).trans_eq
        (mul_assoc _ _ _).symm
    _ = _ := integral_const_mul _ _

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual Hamiltonian entropy term converges in local L1. Its
integrability includes the nonzero value of the truncation at vacuum.
Neither entropy finiteness nor a global force moment is required. -/
theorem tendsto_gibbs_galilean_hamiltonian_local
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (n : ℕ) {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l (𝓝 0)) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : ι → Z → ℝ := fun i z =>
      ((fun y : P => (ε i ^ (2 * d))⁻¹ *
        θ ((ε i)⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let p : ι → Z → ℝ := fun i z =>
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
        entropyTruncation n (R i z / w z.2)
    let p₀ : Z → ℝ := fun z =>
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
        entropyTruncation n (r z / w z.2)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    (∀ i, Integrable (p i) μQ) ∧ Integrable p₀ μQ ∧
    Tendsto (fun i => ∫ z, ‖p i z - p₀ z‖ ∂μQ) l (𝓝 0) := by
  intro w R p p₀ μQ
  let : IsFiniteMeasure ((volume : Measure P).restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQ.measure_lt_top (μ := (volume : Measure P))⟩
  have hratio := tendsto_gibbs_galilean_ratio_local U hU hZ hr
    hθ hcθ hθ0 hmass hQ hε hεlim
  obtain ⟨K, hK⟩ := entropyTruncation_exists_lipschitzWith n
  let m : P → ℝ := fun z => w z * fderiv ℝ ψ z (z.2, -gradient U z.1)
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
  have hm : Continuous m := (contDiff_gibbs_phase_density U hU).continuous.mul
    ((hψ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.prodMk (hgrad.comp continuous_fst).neg))
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hm.continuousOn
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hC' : ∀ᵐ z : Z ∂μQ, ‖m z.2‖ ≤ C' := by
    have hmem : ∀ᵐ z : Z ∂μQ, z.2 ∈ Q :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)
    filter_upwards [hmem] with z hz
    exact (hC z.2 hz).trans (le_max_left _ _)
  exact lipschitz_tested_l1_limit hratio.1 hratio.2.1 hratio.2.2.1 hK
    (hm.comp continuous_snd).aestronglyMeasurable hC'

/-- Full epsilon-down-to-zero local L1 convergence of the actual
Hamiltonian entropy term, with genuine integrability for every positive scale. -/
theorem tendsto_gibbs_galilean_hamiltonian_local_zero_right
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {T : ℝ} {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (n : ℕ) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : ℝ → Z → ℝ := fun ε z =>
      ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let p : ℝ → Z → ℝ := fun ε z =>
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
        entropyTruncation n (R ε z / w z.2)
    let p₀ : Z → ℝ := fun z =>
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
        entropyTruncation n (r z / w z.2)
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    (∀ ε : ℝ, 0 < ε → Integrable (p ε) μQ) ∧ Integrable p₀ μQ ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖p ε z - p₀ z‖ ∂μQ) (𝓝[>] 0) (𝓝 0) := by
  intro w R p p₀ μQ
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_gibbs_galilean_hamiltonian_local U hU hZ hr
    hθ hcθ hθ0 hmass hQ hψ n (fun a : {a : ℝ // 0 < a} => a.property) hconv
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  refine ⟨fun a ha => h.1 ⟨a, ha⟩, h.2.1, ?_⟩
  rw [← hmap]
  exact tendsto_map'_iff.mpr h.2.2


end SpaceTimeHWI.Probability

end
