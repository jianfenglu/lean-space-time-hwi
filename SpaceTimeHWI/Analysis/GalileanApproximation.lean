/-
The actual normalized epsilon-scaled Galilean kernels of Appendix A.
-/
module

public import SpaceTimeHWI.Analysis.GalileanConvolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The source's scaled Galilean approximate identity

The base kernel is literally `epsilon^(-2d) * theta(epsilon⁻¹ • z)`.
Its integrability, nonnegativity, total mass, and shrinking support are proved
from the original compact kernel. Consequently the Galilean L1 theorems do
not need those approximation properties as unproved premises when used with
the source's kernels. All convolution takes place only in phase space.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution Pointwise

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private instance phaseVolume_isAddHaarMeasure : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The literal normalized dilation of the source's phase kernel. -/
@[expose] noncomputable def scaledPhaseKernel (θ : P → ℝ) (ε : ℝ) (z : P) : ℝ :=
  (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • z)

/-- Every positive-scale kernel is genuinely integrable. -/
theorem integrable_scaledPhaseKernel {θ : P → ℝ} (hθ : Integrable θ volume)
    {ε : ℝ} (hε : 0 < ε) : Integrable (scaledPhaseKernel θ ε) volume :=
  (hθ.comp_smul (inv_ne_zero hε.ne')).const_mul _

/-- Nonnegative base kernels remain nonnegative after the literal dilation. -/
theorem scaledPhaseKernel_nonneg {θ : P → ℝ} (hθ : ∀ z, 0 ≤ θ z)
    {ε : ℝ} (hε : 0 < ε) (z : P) : 0 ≤ scaledPhaseKernel θ ε z :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (hθ _)

/-- The exponent is the actual dimension `2d`, so the dilation preserves
the source kernel's mass exactly. -/
theorem integral_scaledPhaseKernel {θ : P → ℝ} (hmass : ∫ z, θ z = 1)
    {ε : ℝ} (hε : 0 < ε) : ∫ z, scaledPhaseKernel θ ε z = 1 := by
  have hdim : Module.finrank ℝ P = 2 * d := by simp [two_mul]
  simp only [scaledPhaseKernel, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume θ hε.le, hdim,
    smul_eq_mul, hmass, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]

/-- Every support point of the scaled kernel is the scale times a support
point of the original kernel. -/
theorem support_scaledPhaseKernel_subset {θ : P → ℝ} {ε : ℝ} (hε : ε ≠ 0) :
    Function.support (scaledPhaseKernel θ ε) ⊆ ε • Function.support θ := by
  intro z hz
  have hθ : θ (ε⁻¹ • z) ≠ 0 := by
    intro h
    exact hz (by simp [scaledPhaseKernel, h])
  exact ⟨ε⁻¹ • z, hθ, smul_inv_smul₀ hε z⟩

/-- Compact support gives the required support convergence for every
positive scale family tending to zero. -/
theorem tendsto_support_scaledPhaseKernel {θ : P → ℝ} (hc : HasCompactSupport θ)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεconv : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => Function.support (scaledPhaseKernel θ (ε i)))
      l (𝓝 (0 : P)).smallSets := by
  have hb : Bornology.IsVonNBounded ℝ (Function.support θ) :=
    (hc.isVonNBounded ℝ).subset (subset_tsupport θ)
  exact (hb.tendsto_smallSets_nhds.comp hεconv).smallSets_mono
    (Eventually.of_forall fun i => support_scaledPhaseKernel_subset (hε i).ne')

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- At every fixed time, the literal epsilon-scaled Galilean convolution
converges strongly in L1 for actual integrable phase data. -/
theorem tendsto_toL1_scaled_galilean_phase_convolution (t : ℝ)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεconv : Tendsto ε l (𝓝 0))
    {f : P → F} (hf : Integrable f volume) :
    Tendsto (fun i => (integrable_galilean_phase_convolution t
      (integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) (hε i)) hf).toL1
      ((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - t • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) l (𝓝 (hf.toL1 f)) :=
  tendsto_toL1_galilean_phase_convolution t
    (fun i => integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) (hε i)) hf
    (fun i => scaledPhaseKernel_nonneg hθn (hε i))
    (fun i => integral_scaledPhaseKernel hmass (hε i))
    (tendsto_support_scaledPhaseKernel hc hε hεconv)

/-- On a locally finite time measure, in particular Lebesgue measure
restricted to `(0,T)`, the source's literal epsilon-scaled Galilean
convolution converges strongly in joint L1 while leaving time unchanged. -/
theorem tendsto_toL1_scaled_galilean_convolution {ν : Measure ℝ}
    [SFinite ν] [IsLocallyFiniteMeasure ν]
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεconv : Tendsto ε l (𝓝 0))
    {f : Z → F} (hf : Integrable f (ν.prod volume)) :
    Tendsto (fun i => (integrable_galilean_convolution
      (integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) (hε i)) hf).toL1
      (fun z : Z =>
        ((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - z.1 • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => f (z.1, w))) z.2))
      l (𝓝 (hf.toL1 f)) :=
  tendsto_toL1_galilean_convolution
    (fun i => integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) (hε i)) hf
    (fun i => scaledPhaseKernel_nonneg hθn (hε i))
    (fun i => integral_scaledPhaseKernel hmass (hε i))
    (tendsto_support_scaledPhaseKernel hc hε hεconv)

/-- The fixed-time convergence in the paper's literal `epsilon ↓ 0`
parameter and raw L1 norm, with the full scaled kernel displayed. -/
theorem tendsto_integral_norm_scaled_galilean_phase_convolution (t : ℝ)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {f : P → F} (hf : Integrable f volume) :
    Tendsto (fun ε : ℝ => ∫ z,
      ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) z - f z‖) (𝓝[>] 0) (𝓝 0) := by
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_toL1_scaled_galilean_phase_convolution t hθ hc hθn hmass
    (fun a : {a : ℝ // 0 < a} => a.property) hconv hf
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  rw [← hmap]
  apply tendsto_map'_iff.mpr
  simpa only [Function.comp_def, ε, ← Integrable.toL1_sub _ _ _ hf,
    L1.norm_of_fun_eq_integral_norm, Pi.sub_apply, scaledPhaseKernel] using hn

/-- The joint L1 approximate-identity property of the paper's literal
Galilean smoothing as `epsilon ↓ 0`. The time variable is never averaged. -/
theorem tendsto_integral_norm_scaled_galilean_convolution {ν : Measure ℝ}
    [SFinite ν] [IsLocallyFiniteMeasure ν]
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {f : Z → F} (hf : Integrable f (ν.prod volume)) :
    Tendsto (fun ε : ℝ => ∫ z,
      ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => f (z.1, w))) z.2 - f z‖
      ∂(ν.prod volume)) (𝓝[>] 0) (𝓝 0) := by
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_toL1_scaled_galilean_convolution hθ hc hθn hmass
    (fun a : {a : ℝ // 0 < a} => a.property) hconv hf
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  rw [← hmap]
  apply tendsto_map'_iff.mpr
  simpa only [Function.comp_def, ε, ← Integrable.toL1_sub _ _ _ hf,
    L1.norm_of_fun_eq_integral_norm, Pi.sub_apply, scaledPhaseKernel] using hn

end SpaceTimeHWI.Analysis

end
