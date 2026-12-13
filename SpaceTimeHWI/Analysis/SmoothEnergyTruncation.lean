/-
Smooth scalar energy truncations for genuine compact phase tests.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Smooth caps for nonnegative energies

This ordinary scalar provider constructs the cap by integrating a smooth
decreasing cutoff. It supplies compact phase tests after composition with
a proper smooth energy; it does not assert any source PDE theorem.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

/-- An actual smooth cap of the identity, with the derivative inequality
needed to truncate a nonnegative Lyapunov energy. -/
theorem exists_smooth_energy_truncation {R : ℝ} (hR : 0 < R) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) ∧
      (∀ s, 0 ≤ s → 0 ≤ Φ s ∧ Φ s ≤ s ∧ s * deriv Φ s ≤ Φ s) ∧
      (∀ s, s ≤ R → Φ s = s) ∧
      (∀ s, 2 * R ≤ s → Φ s = Φ (2 * R)) := by
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - R) / R)
  let Φ : ℝ → ℝ := fun s => ∫ r in 0..s, χ r
  have hχsmooth : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const R))
  have hχcont := hχsmooth.continuous
  have hd (s : ℝ) : HasDerivAt Φ (χ s) s :=
    (hχcont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hderiv : deriv Φ = χ := funext fun s => (hd s).deriv
  have hΦsmooth : ContDiff ℝ ∞ Φ := by
    apply contDiff_infty_iff_deriv.2
    refine ⟨fun s => (hd s).differentiableAt, ?_⟩
    simpa only [hderiv] using hχsmooth
  have hχrange (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 := by
    dsimp [χ]
    constructor <;> linarith [Real.smoothTransition.nonneg ((s - R) / R),
      Real.smoothTransition.le_one ((s - R) / R)]
  have hχone (s : ℝ) (hs : s ≤ R) : χ s = 1 := by
    have harg : (s - R) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hR.le
    simp only [χ, Real.smoothTransition.zero_of_nonpos harg, sub_zero]
  have hχzero (s : ℝ) (hs : 2 * R ≤ s) : χ s = 0 := by
    have harg : 1 ≤ (s - R) / R := (le_div_iff₀ hR).2 (by linarith)
    simp only [χ, Real.smoothTransition.one_of_one_le harg, sub_self]
  have hχanti : Antitone χ := by
    intro s t hst
    exact sub_le_sub_left (Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hR).2 (sub_le_sub_right hst R))) 1
  refine ⟨Φ, hΦsmooth, ?_, ?_, ?_, ?_⟩
  · intro s
    simpa only [hderiv] using hχrange s
  · intro s hs
    refine ⟨intervalIntegral.integral_nonneg_of_forall hs (fun r => (hχrange r).1), ?_, ?_⟩
    · have hle : (∫ r in 0..s, χ r) ≤ ∫ r in 0..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs
        (hχcont.intervalIntegrable 0 s) (intervalIntegrable_const (c := (1 : ℝ)))
        (fun r _ => (hχrange r).2)
      simpa only [Φ, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hle
    · have hle : (∫ r in 0..s, χ s) ≤ ∫ r in 0..s, χ r :=
        intervalIntegral.integral_mono_on hs
        (intervalIntegrable_const (c := χ s)) (hχcont.intervalIntegrable 0 s)
        (fun r hr => hχanti hr.2)
      simpa only [Φ, hderiv, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
  · intro s hs
    change (∫ r in 0..s, χ r) = s
    calc
      (∫ r in 0..s, χ r) = ∫ r in 0..s, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        exact hχone r (hr.2.trans (max_le hR.le hs))
      _ = s := by simp
  · intro s hs
    have hzero : (∫ r in (2 * R)..s, χ r) = 0 := by
      calc
        (∫ r in (2 * R)..s, χ r) = ∫ r in (2 * R)..s, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le hs] at hr
          exact hχzero r hr.1
        _ = 0 := by simp
    change (∫ r in 0..s, χ r) = ∫ r in 0..(2 * R), χ r
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hχcont.intervalIntegrable 0 (2 * R)) (hχcont.intervalIntegrable (2 * R) s), hzero, add_zero]

end SpaceTimeHWI.Analysis

end
