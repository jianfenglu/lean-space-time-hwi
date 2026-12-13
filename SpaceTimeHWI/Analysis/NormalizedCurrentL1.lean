/-
Actual L1 currents recovered from converging normalized L2 fields.
-/
module

public import SpaceTimeHWI.Analysis.L2ProductConvergence
public import SpaceTimeHWI.Analysis.SquareRoot
public import SpaceTimeHWI.Analysis.WeightedAction

/-!
# Recovering L1 currents from normalized fields

The genuine L1 density limit gives a strong L2 square-root limit. Its
bilinear product with the strongly convergent normalized current therefore
converges in L1. The original current is recovered using the actual vacuum
condition, including at zero density.

Only eventual vacuum compatibility is required for the approximating
family. Its eventual integrability is proved from the extended L2 limit;
finite action of every initial approximant is not imposed. These ordinary
providers supply the current-factorization step of local renormalization.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}

/-- The raw L1 density limit yields the actual extended L2 square-root
limit on the same measure, without a finite-measure assumption. -/
theorem tendsto_eLpNorm_sqrt_sub_of_l1
    {r : ι → X → ℝ} {s : X → ℝ}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hr0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ r i x) (hs0 : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hlim : Tendsto (fun i => ∫ x, ‖r i x - s x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => Real.sqrt (r i x) - Real.sqrt (s x)) 2 μ)
      l (𝓝 0) := by
  have hL1 : Tendsto (fun i => (hr i).toL1 (r i)) l (𝓝 (hs.toL1 s)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have heq (i : ι) : ‖(hr i).toL1 (r i) - hs.toL1 s‖ =
        ∫ x, ‖r i x - s x‖ ∂μ := by
      rw [← Integrable.toL1_sub (r i) s (hr i) hs, L1.norm_of_fun_eq_integral_norm]
      rfl
    simpa only [heq] using hlim
  have hroot := tendsto_sqrt_toLp_of_tendsto_toL1 hr hs hr0 hs0 hL1
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun i x => Real.sqrt (r i x))
    (fun i => memLp_sqrt_of_integrable (hr i) (hr0 i))
    (fun x => Real.sqrt (s x)) (memLp_sqrt_of_integrable hs hs0)).mp hroot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong convergence of the literal inverse-square-root normalized
fields and the L1 densities gives the actual L1 current limit. The original
vacuum identities are used explicitly, rather than canceled across zero. -/
theorem eventually_integrable_and_tendsto_l1_of_normalized_fields
    {r : ι → X → ℝ} {s : X → ℝ}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hr0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ r i x) (hs0 : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hrlim : Tendsto (fun i => ∫ x, ‖r i x - s x‖ ∂μ) l (𝓝 0))
    {B : ι → X → E} {B₀ : X → E}
    (hzero : ∀ᶠ i in l, ∀ᵐ x ∂μ, r i x = 0 → B i x = 0)
    (hzero₀ : ∀ᵐ x ∂μ, s x = 0 → B₀ x = 0)
    (hq₀ : MemLp (fun x => (Real.sqrt (s x))⁻¹ • B₀ x) 2 μ)
    (hq : Tendsto (fun i => eLpNorm (fun x =>
      (Real.sqrt (r i x))⁻¹ • B i x - (Real.sqrt (s x))⁻¹ • B₀ x) 2 μ) l (𝓝 0)) :
    Integrable B₀ μ ∧ (∀ᶠ i in l, Integrable (B i) μ) ∧
    Tendsto (fun i => ∫ x, ‖B i x - B₀ x‖ ∂μ) l (𝓝 0) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hroot := tendsto_eLpNorm_sqrt_sub_of_l1 hr hs hr0 hs0 hrlim
  have hprod := eventually_integrable_and_integral_norm_bilin_sub_tendsto L
    (memLp_sqrt_of_integrable hs hs0) hq₀ hroot hq
  have heq₀ := ae_sqrt_smul_inv_sqrt_smul_of_zero hs0 hzero₀
  have hi₀ : Integrable B₀ μ :=
    (memLp_one_iff_integrable.mp
      (L.memLp_of_bilin 1 (memLp_sqrt_of_integrable hs hs0) hq₀)).congr heq₀
  refine ⟨hi₀, ?_, ?_⟩
  · filter_upwards [hprod.1, hzero] with i hi hz
    exact hi.2.2.congr (ae_sqrt_smul_inv_sqrt_smul_of_zero (hr0 i) hz)
  · apply hprod.2.congr'
    filter_upwards [hzero] with i hz
    apply integral_congr_ae
    filter_upwards [heq₀, ae_sqrt_smul_inv_sqrt_smul_of_zero (hr0 i) hz] with x hx₀ hx
    change ‖Real.sqrt (r i x) • ((Real.sqrt (r i x))⁻¹ • B i x) -
      Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B₀ x)‖ = ‖B i x - B₀ x‖
    rw [hx, hx₀]

end SpaceTimeHWI.Analysis

end
