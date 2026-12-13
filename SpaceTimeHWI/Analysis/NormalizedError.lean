/-
Actual L2 control of a density-weighted error.
-/
module

public import SpaceTimeHWI.Analysis.SquareRoot
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring

/-!
# Normalized error bounds

A pointwise error bounded by a constant times an integrable density gives
a genuine square-integrable normalized field, with norm bounded by that
constant times the square root of the total mass. The quotient is the
literal inverse-square-root multiple, including the zero-density case.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Dividing an error bound by the literal square root is valid also at
zero density; no strictly positive density premise is used. -/
theorem norm_inv_sqrt_smul_le_of_norm_le_mul {r C : ℝ} {B : F}
    (h : ‖B‖ ≤ C * r) :
    ‖(Real.sqrt r)⁻¹ • B‖ ≤ C * Real.sqrt r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r))]
  calc
    (Real.sqrt r)⁻¹ * ‖B‖ ≤ (Real.sqrt r)⁻¹ * (C * r) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg r))
    _ = C * (r / Real.sqrt r) := by ring
    _ = C * Real.sqrt r := by rw [Real.div_sqrt]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The genuine extended L2 norm of the square root is the square root of
the actual finite mass. -/
theorem eLpNorm_sqrt_eq_of_integrable {r : α → ℝ} (hr : Integrable r μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ r x) :
    eLpNorm (fun x => Real.sqrt (r x)) 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, r x ∂μ)) := by
  let hs := memLp_sqrt_of_integrable hr hn
  have hnorm : ‖hs.toLp (fun x => Real.sqrt (r x))‖ = Real.sqrt (∫ x, r x ∂μ) := by
    calc
      _ = Real.sqrt (‖hs.toLp (fun x => Real.sqrt (r x))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (∫ x, (Real.sqrt (r x)) ^ 2 ∂μ) := by
        rw [norm_toLp_sq_eq_integral_sq]
      _ = Real.sqrt (∫ x, r x ∂μ) := by
        congr 1
        exact integral_congr_ae (hn.mono fun x hx => Real.sq_sqrt hx)
  rw [← Lp.eNorm_toLp hs, ← ofReal_norm, hnorm]

/-- A measurable error dominated by an integrable density has the stated
actual normalized L2 bound. -/
theorem eLpNorm_inv_sqrt_smul_le_of_norm_le_mul {r : α → ℝ} {B : α → F} {C : ℝ}
    (hr : Integrable r μ) (hn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : AEStronglyMeasurable B μ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ C * r x) :
    eLpNorm (fun x => (Real.sqrt (r x))⁻¹ • B x) 2 μ ≤
      ENNReal.ofReal (C * Real.sqrt (∫ x, r x ∂μ)) := by
  have hq : AEStronglyMeasurable (fun x => (Real.sqrt (r x))⁻¹ • B x) μ := by
    simpa only [Pi.smul_def', Pi.inv_apply] using
      hr.aestronglyMeasurable.aemeasurable.sqrt.inv.aestronglyMeasurable.smul hB
  calc
    _ ≤ eLpNorm (C • fun x => Real.sqrt (r x)) 2 μ :=
      eLpNorm_mono_ae_real hq (hbound.mono fun x hx => norm_inv_sqrt_smul_le_of_norm_le_mul hx)
    _ = ‖C‖ₑ * eLpNorm (fun x => Real.sqrt (r x)) 2 μ := eLpNorm_const_smul C _ 2 μ
    _ = ENNReal.ofReal (C * Real.sqrt (∫ x, r x ∂μ)) := by
      rw [Real.eNorm_eq_ofReal hC, eLpNorm_sqrt_eq_of_integrable hr hn,
        ENNReal.ofReal_mul hC]

/-- The normalized error really belongs to Mathlib's L2 space; finiteness
is a consequence of the quantitative estimate, not an extra premise. -/
theorem memLp_inv_sqrt_smul_of_norm_le_mul {r : α → ℝ} {B : α → F} {C : ℝ}
    (hr : Integrable r μ) (hn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hB : AEStronglyMeasurable B μ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ C * r x) :
    MemLp (fun x => (Real.sqrt (r x))⁻¹ • B x) 2 μ :=
  (eLpNorm_inv_sqrt_smul_le_of_norm_le_mul hr hn hB hC hbound).trans_lt ENNReal.ofReal_lt_top

end SpaceTimeHWI.Analysis

end
