module

public import SpaceTimeHWI.Analysis.WeightedAction
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Oscillation bounds for genuine integral chains

These ordinary analytic providers bound the full L1 norm of a mixed L2
field and every subinterval primitive. A pairwise bound then controls the
deviation of a continuous trace from its actual time average.
-/

public section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

/-- Cauchy--Schwarz for the actual absolute mixed-field integral. Both
integrability and the real square-integral bound follow from L2 membership. -/
theorem integrable_inner_and_integral_norm_le_sqrt
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      (∫ x, ‖inner ℝ (f x) (g x)‖ ∂μ) ≤
        Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun x => inner ℝ (f x) (g x)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)
  have hm : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
    memLp_one_iff_integrable.mp (hf.norm.mul hg.norm)
  let u : Lp ℝ 2 μ := hf.norm.toLp (fun x => ‖f x‖)
  let v : Lp ℝ 2 μ := hg.norm.toLp (fun x => ‖g x‖)
  have huv : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = inner ℝ u v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    change ‖f x‖ * ‖g x‖ = inner ℝ
      (hf.norm.toLp (fun y => ‖f y‖) x) (hg.norm.toLp (fun y => ‖g y‖) x)
    rw [hx, hy]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hu : ‖u‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    have hs := norm_toLp_sq_eq_integral_norm_sq hf.norm
    simpa only [u, Real.norm_eq_abs, abs_norm, Real.sqrt_sq_eq_abs, abs_norm] using
      congrArg Real.sqrt hs
  have hv : ‖v‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hs := norm_toLp_sq_eq_integral_norm_sq hg.norm
    simpa only [v, Real.norm_eq_abs, abs_norm, Real.sqrt_sq_eq_abs, abs_norm] using
      congrArg Real.sqrt hs
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
      integral_mono hi.norm hm (fun x => by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))
    _ = inner ℝ u v := huv
    _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ = _ := by rw [hu, hv]

/-- Every closed-endpoint time primitive of a genuine spacetime L1 field
is bounded by its full absolute spacetime integral. Endpoints may occur in
either order. -/
theorem abs_intervalIntegral_fiber_le_integral_norm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ} {F : ℝ × X → ℝ}
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod μ))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |∫ u in s..t, ∫ x, F (u, x) ∂μ| ≤
      ∫ p, ‖F p‖ ∂(volume.restrict (Ioo 0 T)).prod μ := by
  have hR := hF.integral_prod_left
  have hN := hF.norm.integral_prod_left
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u in uIoc s t, ‖∫ x, F (u, x) ∂μ‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ u in Ioo (min s t) (max s t), ‖∫ x, F (u, x) ∂μ‖ := by
      rw [uIoc, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ u in Ioo 0 T, ‖∫ x, F (u, x) ∂μ‖ :=
      integral_mono_measure
        (Measure.restrict_mono_set volume
          (Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2)))
        (Eventually.of_forall fun _ => norm_nonneg _) hR.norm
    _ ≤ ∫ u in Ioo 0 T, ∫ x, ‖F (u, x)‖ ∂μ :=
      integral_mono hR.norm hN (fun u => norm_integral_le_integral_norm _)
    _ = _ := (integral_prod _ hF.norm).symm

/-- A genuine continuous trace with one pairwise oscillation bound deviates
from its normalized Lebesgue time average by the same bound. -/
theorem abs_sub_time_average_le_of_pairwise_bound
    {T C : ℝ} (hT : 0 < T) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 T))
    (hbound : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |H t - H s| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |H t - (∫ u in 0..T, H u) / T| ≤ C := by
  have hi : IntervalIntegrable H volume 0 T :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT.le] using hH)
  have heq : H t - (∫ u in 0..T, H u) / T =
      (∫ u in 0..T, H t - H u) / T := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := T) (f := fun u => H t - H u) (C := C) (fun u hu => by
      rw [Real.norm_eq_abs]
      exact hbound u (by simpa only [uIcc_of_le hT.le] using uIoc_subset_uIcc hu) t ht)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using hb

end SpaceTimeHWI.Analysis
