/-
Actual local density-ratio convergence for Galilean Gibbs smoothing.
-/
module

public import SpaceTimeHWI.Analysis.DensityRatioConvergence
public import SpaceTimeHWI.Analysis.GalileanApproximation
public import SpaceTimeHWI.Probability.WeakGibbsScore

/-!
# The actual local ratio limit

The genuine Galilean convolution converges in L1 on the full time-phase
measure. Restricting to a compact phase region and using the proved positive
Gibbs density gives a bounded reciprocal weight there. Consequently the
literal ratios converge in local L1 and in measure. Neither convergence nor
a lower bound on the Gibbs density is assumed.

This ordinary provider supplies the scalar coefficient limit for local
renormalization. It imposes no entropy or differentiability requirement on
the original density.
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
local notation "Z" => ℝ × P

/-- The original joint L1 density gives the actual local Gibbs ratio limit
for every positive scale family tending to zero. Local integrability of all
ratios is a conclusion. -/
theorem tendsto_gibbs_galilean_ratio_local
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ν : Measure ℝ} [SFinite ν] [IsLocallyFiniteMeasure ν]
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεlim : Tendsto ε l (𝓝 0)) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : ι → Z → ℝ := fun i z =>
      ((fun y : P => (ε i ^ (2 * d))⁻¹ *
        θ ((ε i)⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let μQ := ν.prod (volume.restrict Q)
    (∀ i, Integrable (fun z => R i z / w z.2) μQ) ∧
    Integrable (fun z => r z / w z.2) μQ ∧
    Tendsto (fun i => ∫ z, ‖R i z / w z.2 - r z / w z.2‖ ∂μQ) l (𝓝 0) ∧
    TendstoInMeasure μQ (fun i z => R i z / w z.2) l (fun z => r z / w z.2) := by
  intro w R μQ
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μQ ≤ ν.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hRi (i : ι) : Integrable (R i) (ν.prod volume) :=
    integrable_galilean_convolution
      (integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hcθ) (hε i)) hr
  have hεwithin : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  have hglobal : Tendsto (fun i => ∫ z, ‖R i z - r z‖ ∂ν.prod volume) l (𝓝 0) :=
    (tendsto_integral_norm_scaled_galilean_convolution hθ hcθ hθ0 hmass hr).comp hεwithin
  have hlocal : Tendsto (fun i => ∫ z, ‖R i z - r z‖ ∂μQ) l (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hglobal
    intro i
    exact integral_mono_measure hμ (Eventually.of_forall fun _ => norm_nonneg _)
      ((hRi i).sub hr).norm
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
    (hw.inv₀ (fun z => (hw0 z).ne')).continuousOn
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hC' : ∀ᵐ z : Z ∂μQ, ‖(w z.2)⁻¹‖ ≤ C' := by
    have hmem : ∀ᵐ z : Z ∂μQ, z.2 ∈ Q :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)
    filter_upwards [hmem] with z hz
    exact (hC z.2 hz).trans (le_max_left _ _)
  exact integrable_div_and_tendstoInMeasure_of_l1
    (hw.comp continuous_snd).measurable.aemeasurable hC'
    (fun i => (hRi i).mono_measure hμ) (hr.mono_measure hμ) hlocal

end SpaceTimeHWI.Probability

end
