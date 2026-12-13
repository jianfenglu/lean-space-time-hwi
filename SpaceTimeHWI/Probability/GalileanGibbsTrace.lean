/-
Actual Galilean approximation of Gibbs-renormalized endpoint traces.
-/
module

public import SpaceTimeHWI.Analysis.DensityRatioConvergence
public import SpaceTimeHWI.Analysis.GalileanDensityCurrent
public import SpaceTimeHWI.Analysis.GalileanApproximation
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Renormalized Galilean traces at every fixed time

The literal moving-kernel integral against the original probability law is
identified with the actual convolution of its Lebesgue density. The proved
approximate-identity limit and exact reference-weight cancellation then give
L1 convergence of every compactly tested Lipschitz renormalization.

The time parameter is arbitrary and fixed, so the result includes prescribed
endpoint laws without a time almost-everywhere qualification. Neither
original density smoothness nor finite entropy is assumed. The full positive
scale limit is retained, and genuine integrability of the traces is proved.
These ordinary providers establish the trace-limit step of local
renormalization, not the remaining spacetime rate or entropy limits.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Convolution NNReal Topology

namespace SpaceTimeHWI.Probability

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- At any fixed source time, the actual smoothed probability law gives
genuinely integrable Gibbs traces and their full L1 renormalized-test limit.
No finite entropy or original density regularity is needed. -/
theorem tendsto_gibbs_galilean_trace
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : ProbabilityMeasure P) {r : P → ℝ} (hr : Integrable r volume)
    (hr0 : ∀ᵐ z ∂volume, 0 ≤ r z)
    (hν : (ν : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r z)))
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l (𝓝 0)) (t : ℝ)
    {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β)
    {ψ : P → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : ι → P → ℝ := fun i z => ∫ y, (ε i ^ (2 * d))⁻¹ *
      θ ((ε i)⁻¹ • (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) ∂(ν : Measure P)
    (∀ i, Integrable (fun z => ψ z * β (R i z / w z)) μ) ∧
    Integrable (fun z => ψ z * β (r z / w z)) μ ∧
    Tendsto (fun i => ∫ z, ‖ψ z * β (R i z / w z) - ψ z * β (r z / w z)‖ ∂μ)
      l (𝓝 0) := by
  intro μ w R
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  let : IsFiniteMeasure (volume.withDensity (fun z => ENNReal.ofReal (w z))) := by
    rw [← hμ]
    infer_instance
  let C : ι → P → ℝ := fun i =>
    ((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - t • y.2, y.2))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r)
  have hC (i : ι) : Integrable (C i) volume :=
    integrable_galilean_phase_convolution t
      (integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hcθ) (hε i)) hr
  have hRC (i : ι) : R i = C i := by
    funext z
    have hk : Continuous (scaledPhaseKernel θ (ε i)) :=
      continuous_const.mul (hθ.comp (continuous_id.const_smul (ε i)⁻¹))
    have hck : HasCompactSupport (scaledPhaseKernel θ (ε i)) :=
      (hcθ.comp_smul (inv_ne_zero (hε i).ne')).mul_left
    exact (integrable_galilean_kernel_eq_density_convolution
      hr.aemeasurable hr0 hν hk hck t z).2.2
  have hR (i : ι) : Integrable (R i) volume := by rw [hRC i]; exact hC i
  have hεwithin : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  have hClim : Tendsto (fun i => ∫ z, ‖C i z - r z‖) l (𝓝 0) :=
    (tendsto_integral_norm_scaled_galilean_phase_convolution t hθ hcθ hθ0 hmass hr).comp hεwithin
  have hRlim : Tendsto (fun i => ∫ z, ‖R i z - r z‖) l (𝓝 0) := by
    simpa only [hRC] using hClim
  obtain ⟨M, hM⟩ := hcψ.exists_bound_of_continuous hψ
  let M' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hM' : ∀ᵐ z ∂volume.withDensity (fun z => ENNReal.ofReal (w z)), ‖ψ z‖ ≤ M' :=
    Eventually.of_forall fun z => (hM z).trans (le_max_left _ _)
  have hout := tendsto_integral_norm_lipschitz_density_ratio_test hw.measurable.aemeasurable
    (Eventually.of_forall hw0) hR hr hRlim hβ hψ.aestronglyMeasurable hM'
  simpa only [← hμ] using hout

/-- The same endpoint-trace convergence in the literal full parameter
`epsilon ↓ 0`. Every positive-scale and original trace is integrable. -/
theorem tendsto_gibbs_galilean_trace_zero_right
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : ProbabilityMeasure P) {r : P → ℝ} (hr : Integrable r volume)
    (hr0 : ∀ᵐ z ∂volume, 0 ≤ r z)
    (hν : (ν : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r z)))
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1) (t : ℝ)
    {β : ℝ → ℝ} {K : ℝ≥0} (hβ : LipschitzWith K β)
    {ψ : P → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : ℝ → P → ℝ := fun ε z => ∫ y, (ε ^ (2 * d))⁻¹ *
      θ (ε⁻¹ • (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) ∂(ν : Measure P)
    (∀ ε > 0, Integrable (fun z => ψ z * β (R ε z / w z)) μ) ∧
    Integrable (fun z => ψ z * β (r z / w z)) μ ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖ψ z * β (R ε z / w z) - ψ z * β (r z / w z)‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  intro μ w R
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_gibbs_galilean_trace U hU hZ ν hr hr0 hν hθ hcθ hθ0 hmass
    (fun a : {a : ℝ // 0 < a} => a.property) hconv t hβ hψ hcψ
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
