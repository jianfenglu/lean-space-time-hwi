/-
Zero-set locality for a genuine weak directional gradient.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradientChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak gradients vanish on the zero set

Bounded smooth scalar contractions tend to zero while their derivatives
converge to the indicator of the scalar zero set. Their genuine weak chain
identities pass to the limit against actual compact tests. Uniqueness of
the weak gradient then proves zero-set locality for the original gradient.

Only the local integrability in the weak relation is assumed. The argument
does not assume a globally integrable gradient, square integrability,
nonnegativity, classical differentiability, or the desired zero-set result.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

private theorem deriv_scaled_arctan {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (fun s => ε * Real.arctan (s / ε)) r = ε ^ 2 / (ε ^ 2 + r ^ 2) := by
  have hd := ((Real.hasDerivAt_arctan (r / ε)).comp r
    ((hasDerivAt_id r).div_const ε)).const_mul ε
  change HasDerivAt (fun s => ε * Real.arctan (s / ε))
    (ε * (1 / (1 + (r / ε) ^ 2) * (1 / ε))) r at hd
  rw [hd.deriv]
  have hden : 0 < ε ^ 2 + r ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg r)
  have hden' : 0 < 1 + (r / ε) ^ 2 := by positivity
  field_simp [hε.ne', hden.ne', hden'.ne']

private theorem norm_scaled_arctan_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖ε * Real.arctan (r / ε)‖ ≤ ε * (Real.pi / 2) := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hε, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩) hε.le

private theorem norm_deriv_scaled_arctan_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖deriv (fun s => ε * Real.arctan (s / ε)) r‖ ≤ 1 := by
  rw [deriv_scaled_arctan hε, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg r))

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The genuine weak directional gradient vanishes almost everywhere on the
zero set of its original locally integrable scalar representative. -/
theorem HasWeakGradientAlong.ae_eq_zero_on_zero
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G) :
    ∀ᵐ x ∂volume, u x = 0 → G x = 0 := by
  classical
  have huloc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp h.1
  have hGloc : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp h.2.1
  have hum : AEStronglyMeasurable u volume := huloc.aestronglyMeasurable
  have hGm : AEStronglyMeasurable G volume := hGloc.aestronglyMeasurable
  let H : X → V := fun x => if u x = 0 then G x else 0
  have hHm : AEStronglyMeasurable H volume := by
    change AEStronglyMeasurable ({x | u x = 0}.indicator G) volume
    exact hGm.indicator₀ (hum.nullMeasurableSet_eq_fun aestronglyMeasurable_const)
  have hHloc : LocallyIntegrable H volume := hGloc.mono hHm
    (Eventually.of_forall fun x => by dsimp only [H]; split <;> simp)
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hεpos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    simpa only [ε, one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1 : ℝ) ≤ (n : ℝ) + 1))
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let β (n : ℕ) (r : ℝ) : ℝ := ε n * Real.arctan (r / ε n)
  have hβ (n : ℕ) : ContDiff ℝ 1 (β n) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))
  have hB (n : ℕ) (r : ℝ) : ‖β n r‖ ≤ Real.pi / 2 := by
    exact (norm_scaled_arctan_le (hεpos n) r).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hεle n) (by positivity : 0 ≤ Real.pi / 2))
  have hC (n : ℕ) (r : ℝ) : ‖deriv (β n) r‖ ≤ 1 :=
    norm_deriv_scaled_arctan_le (hεpos n) r
  have hβlim (r : ℝ) : Tendsto (fun n => β n r) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => norm_scaled_arctan_le (hεpos n) r)
    simpa only [zero_mul] using hεlim.mul_const (Real.pi / 2)
  have hd (n : ℕ) (r : ℝ) : deriv (β n) r = ε n ^ 2 / (ε n ^ 2 + r ^ 2) :=
    deriv_scaled_arctan (hεpos n) r
  have hdlim (r : ℝ) : Tendsto (fun n => deriv (β n) r) atTop
      (𝓝 (if r = 0 then (1 : ℝ) else 0)) := by
    simp_rw [hd]
    by_cases hr : r = 0
    · simp [hr, pow_ne_zero 2 (hεpos _).ne']
    · have ht := (hεlim.pow 2).div ((hεlim.pow 2).add_const (r ^ 2))
        (by simpa using pow_ne_zero 2 hr)
      change Tendsto (fun n => ε n ^ 2 / (ε n ^ 2 + r ^ 2)) atTop
        (𝓝 ((0 : ℝ) ^ 2 / (0 ^ 2 + r ^ 2))) at ht
      simpa [hr] using ht
  have hchain (n : ℕ) := h.comp_bounded (hβ n) (hB n) (hC n)
  have hzero : HasWeakGradientAlong (⊤ : Opens X) L (fun _ => (0 : ℝ)) H := by
    refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn _,
      hHloc.locallyIntegrableOn _, ?_⟩
    intro φ v
    simp only [Opens.coe_top, Measure.restrict_univ]
    let ψ : 𝓓((⊤ : Opens X), ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
    have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
      rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ (by simp)]
    have hDi : Integrable (fun x => fderiv ℝ φ x (L v)) volume :=
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).congr
        (Eventually.of_forall hψ)
    have hDc : Continuous (fun x => fderiv ℝ φ x (L v)) := ψ.continuous.congr hψ
    have hleft : Tendsto (fun n => ∫ x, β n (u x) * fderiv ℝ φ x (L v)) atTop
        (𝓝 (0 : ℝ)) := by
      have ht : Tendsto (fun n => ∫ x, β n (u x) * fderiv ℝ φ x (L v)) atTop
          (𝓝 (∫ _ : X, (0 : ℝ))) := by
        apply tendsto_integral_of_dominated_convergence
          (fun x => (Real.pi / 2) * ‖fderiv ℝ φ x (L v)‖)
          (fun n => ((hβ n).continuous.comp_aestronglyMeasurable hum).mul
            hDc.aestronglyMeasurable)
          (hDi.norm.const_mul _)
        · intro n
          exact Eventually.of_forall fun x => by
            change ‖β n (u x) * fderiv ℝ φ x (L v)‖ ≤
              (Real.pi / 2) * ‖fderiv ℝ φ x (L v)‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hB n (u x)) (norm_nonneg _)
        · exact Eventually.of_forall fun x => by
            change Tendsto (fun n => β n (u x) * fderiv ℝ φ x (L v)) atTop (𝓝 0)
            simpa only [zero_mul] using (hβlim (u x)).mul_const (fderiv ℝ φ x (L v))
      simpa only [integral_zero] using ht
    have hri (n : ℕ) : Integrable
        (fun x => φ x * ⟪deriv (β n) (u x) • G x, v⟫) volume := by
      refine ((φ.integrable_smul (hchain n).2.1).inner_const v).congr
        (Eventually.of_forall fun x => ?_)
      simp only [inner_smul_left, conj_trivial]
    have hdom : Integrable (fun x => ‖φ x • G x‖ * ‖v‖) volume :=
      (φ.integrable_smul h.2.1).norm.mul_const _
    have hright : Tendsto (fun n => ∫ x, φ x * ⟪deriv (β n) (u x) • G x, v⟫)
        atTop (𝓝 (∫ x, φ x * ⟪H x, v⟫)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun x => ‖φ x • G x‖ * ‖v‖) (fun n => (hri n).aestronglyMeasurable) hdom
      · intro n
        exact Eventually.of_forall fun x => by
          calc
            _ = ‖deriv (β n) (u x) * ⟪φ x • G x, v⟫‖ := by
              congr 1
              simp only [inner_smul_left, conj_trivial]
              ring
            _ = ‖deriv (β n) (u x)‖ * ‖⟪φ x • G x, v⟫‖ := norm_mul _ _
            _ ≤ 1 * (‖φ x • G x‖ * ‖v‖) :=
              mul_le_mul (hC n (u x)) (norm_inner_le_norm _ _) (norm_nonneg _) (by norm_num)
            _ = _ := one_mul _
      · exact Eventually.of_forall fun x => by
          have ht := (((hdlim (u x)).smul_const (G x)).inner
            (tendsto_const_nhds (x := v))).const_mul (φ x)
          by_cases hx : u x = 0
          · simpa [H, hx] using ht
          · simpa [H, hx] using ht
    have heq (n : ℕ) : (∫ x, β n (u x) * fderiv ℝ φ x (L v)) =
        -(∫ x, φ x * ⟪deriv (β n) (u x) • G x, v⟫) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using (hchain n).2.2 φ v
    simpa only [zero_mul, integral_zero] using
      tendsto_nhds_unique hleft
        (hright.neg.congr' (Eventually.of_forall fun n => (heq n).symm))
  have hconstant : HasWeakGradientAlong (⊤ : Opens X) L
      (fun _ => (0 : ℝ)) (fun _ => (0 : V)) := by
    apply hasWeakGradientAlong_of_contDiff contDiff_const continuous_const
    intro x v
    simp only [fderiv_const_apply, zero_apply, inner_zero_left]
  have heq := hzero.unique hconstant
  simp only [Opens.coe_top, Measure.restrict_univ] at heq
  filter_upwards [heq] with x hx hux
  simpa [H, hux] using hx

end SpaceTimeHWI.Analysis

end
