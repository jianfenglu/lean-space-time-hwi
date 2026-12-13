module

public import SpaceTimeHWI.Probability.GalileanGibbsMixedLimit
public import SpaceTimeHWI.Probability.GalileanGibbsForceLimit
public import SpaceTimeHWI.Probability.GalileanGibbsHamiltonianLimit
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel

/-!
# The complete compact-test Galilean rate limit

The actual Hamiltonian, current and mixed score limits combine in L1.
Every summand vanishes outside the compact support of the smooth spatial
test, including its derivatives, so the complete rate converges on the full
spacetime strip. Target and positive-scale-tail integrability are proved.
The score and actual density/current are ordinary construction inputs; a
source-level consumer supplies them from the original curve and finite
current/Fisher action. No endpoint chain identity is asserted by this
analytic provider.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Convolution ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace SpaceTimeHWI.Probability

private theorem l1_limit_add
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    {p q : ι → X → ℝ} {p₀ q₀ : X → ℝ}
    (hp₀ : Integrable p₀ μ) (hq₀ : Integrable q₀ μ)
    (hp : ∀ᶠ i in l, Integrable (p i) μ) (hq : ∀ᶠ i in l, Integrable (q i) μ)
    (hplim : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0))
    (hqlim : Tendsto (fun i => ∫ x, ‖q i x - q₀ x‖ ∂μ) l (𝓝 0)) :
    Integrable (fun x => p₀ x + q₀ x) μ ∧
      (∀ᶠ i in l, Integrable (fun x => p i x + q i x) μ) ∧
      Tendsto (fun i => ∫ x, ‖(p i x + q i x) - (p₀ x + q₀ x)‖ ∂μ) l (𝓝 0) := by
  refine ⟨hp₀.add hq₀, ?_, ?_⟩
  · filter_upwards [hp, hq] with i hpi hqi using hpi.add hqi
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (a := (0 : ℝ)) tendsto_const_nhds (by simpa only [add_zero] using hplim.add hqlim)
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    filter_upwards [hp, hq] with i hpi hqi
    calc
      _ ≤ ∫ x, ‖p i x - p₀ x‖ + ‖q i x - q₀ x‖ ∂μ := by
        apply integral_mono ((hpi.add hqi).sub (hp₀.add hq₀)).norm
          ((hpi.sub hp₀).norm.add (hqi.sub hq₀).norm)
        intro x
        change ‖(p i x + q i x) - (p₀ x + q₀ x)‖ ≤
          ‖p i x - p₀ x‖ + ‖q i x - q₀ x‖
        rw [show (p i x + q i x) - (p₀ x + q₀ x) =
          (p i x - p₀ x) + (q i x - q₀ x) by abel]
        exact norm_add_le _ _
      _ = _ := integral_add (hpi.sub hp₀).norm (hqi.sub hq₀).norm

private theorem supported_l1_limit
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    {s : Set X} {p : ι → X → ℝ} {p₀ : X → ℝ}
    (h₀ : Integrable p₀ (μ.restrict s))
    (hi : ∀ᶠ i in l, Integrable (p i) (μ.restrict s))
    (hlim : Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ.restrict s) l (𝓝 0))
    (hz₀ : ∀ x, x ∉ s → p₀ x = 0) (hzi : ∀ i x, x ∉ s → p i x = 0) :
    Integrable p₀ μ ∧ (∀ᶠ i in l, Integrable (p i) μ) ∧
      Tendsto (fun i => ∫ x, ‖p i x - p₀ x‖ ∂μ) l (𝓝 0) := by
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero h₀ hz₀,
    hi.mono (fun i h => IntegrableOn.integrable_of_forall_notMem_eq_zero h (hzi i)), ?_⟩
  have heq (i : ι) : (∫ x, ‖p i x - p₀ x‖ ∂μ.restrict s) =
      ∫ x, ‖p i x - p₀ x‖ ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzi i x hx, hz₀ x hx, sub_self, norm_zero]
  simpa only [heq] using hlim

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The complete actual entropy-truncated rate converges in global
spacetime L1 for every compact smooth test. All three local limits are
derived from the original fields, and compact support removes the spatial
restriction. Target and eventual approximation integrability are conclusions. -/
theorem tendsto_gibbs_galilean_rate_zero_right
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
    (ψ : 𝓓((⊤ : Opens P), ℝ)) (n : ℕ) :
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
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
          entropyTruncation n (R ε z / w z.2) +
        deriv (entropyTruncation n) (R ε z / w z.2) * fderiv ℝ ψ z.2 (0, F ε z) +
        ψ z.2 * (entropyCutoff n (R ε z / w z.2) *
          ⟪(Real.sqrt (R ε z))⁻¹ • F ε z, (Real.sqrt (R ε z))⁻¹ • G ε z⟫)
    let p₀ : Z → ℝ := fun z =>
      (w z.2 * fderiv ℝ ψ z.2 (z.2.2, -gradient U z.2.1)) *
          entropyTruncation n (r z / w z.2) +
        deriv (entropyTruncation n) (r z / w z.2) * fderiv ℝ ψ z.2 (0, B z) +
        ψ z.2 * (entropyCutoff n (r z / w z.2) *
          ⟪(Real.sqrt (r z))⁻¹ • B z, (Real.sqrt (r z))⁻¹ • S z⟫)
    let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure P)
    Integrable p₀ μ ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (p ε) μ) ∧
      Tendsto (fun ε : ℝ => ∫ z, ‖p ε z - p₀ z‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro w k R F G p p₀ μ
  let Q : Set P := tsupport ψ
  let μQ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume.restrict Q)
  have hQ : IsCompact Q := ψ.hasCompactSupport
  have hm := tendsto_gibbs_galilean_mixed_local_zero_right U hU hZ hT hr hr0 hB hS
    hBfinite hSfinite hweak hθ hcθ hθ0 hmass hQ ψ.continuous n
  have hf := tendsto_gibbs_galilean_force_local_zero_right U hU hZ hT hr hr0 hB hBfinite
    hθ.continuous hcθ hθ0 hmass hQ (ψ.contDiff.of_le (by simp)) n
  have hh := tendsto_gibbs_galilean_hamiltonian_local_zero_right U hU hZ hr
    hθ.continuous hcθ hθ0 hmass hQ (ψ.contDiff.of_le (by simp)) n
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hh_tail := hpos.mono (fun ε hε => hh.1 ε hε)
  have hsum₁ := l1_limit_add hh.2.1 hf.1 hh_tail hf.2.1 hh.2.2 hf.2.2
  have hsum := l1_limit_add hsum₁.1 hm.1 hsum₁.2.1 hm.2.1 hsum₁.2.2 hm.2.2
  have hμQ : μQ = μ.restrict ((univ : Set ℝ) ×ˢ Q) := by
    simpa only [μQ, μ, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ).restrict (Ioo 0 T))
        (ν := (volume : Measure P)) univ Q)
  change Integrable p₀ μQ ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (p ε) μQ) ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖p ε z - p₀ z‖ ∂μQ) (𝓝[>] 0) (𝓝 0) at hsum
  rw [hμQ] at hsum
  apply supported_l1_limit hsum.1 hsum.2.1 hsum.2.2
  · intro z hz
    have hzQ : z.2 ∉ tsupport ψ := fun hzQ => hz ⟨mem_univ _, hzQ⟩
    have hψz : ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport hzQ
    have hD : fderiv ℝ ψ z.2 = 0 := fderiv_of_notMem_tsupport ℝ hzQ
    simp only [p₀, hD, zero_apply, hψz, mul_zero, zero_mul, add_zero]
  · intro ε z hz
    have hzQ : z.2 ∉ tsupport ψ := fun hzQ => hz ⟨mem_univ _, hzQ⟩
    have hψz : ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport hzQ
    have hD : fderiv ℝ ψ z.2 = 0 := fderiv_of_notMem_tsupport ℝ hzQ
    simp only [p, hD, zero_apply, hψz, mul_zero, zero_mul, add_zero]


end SpaceTimeHWI.Probability

end
