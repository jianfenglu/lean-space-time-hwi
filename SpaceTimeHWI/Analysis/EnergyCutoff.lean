/-
Smooth energy cutoffs and genuine L1 removal of integrable tails.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy cutoffs and their integral limits

A literal smooth transition constructs a nonincreasing profile equal to one
below one and zero above two, with a bounded derivative supported in the
transition interval. Composition with an energy having compact sublevels
gives genuine compact spatial tests. The chain derivative is explicit.

For every genuinely integrable scalar field, the cutoffs converge in L1,
and its energy tails vanish. No moment or entropy assumption on that field
is required beyond its stated integrability. These ordinary providers are
used to remove energy cutoffs after the local kinetic renormalization rule;
they do not assert that source rule or its entropy conclusion.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace SpaceTimeHWI.Analysis

/-- A smooth nonincreasing cutoff profile with a genuine global derivative
bound and an explicit interval outside which its derivative is zero. -/
theorem exists_smooth_energy_cutoff_profile :
    ∃ χ : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ContDiff ℝ ∞ χ ∧ Antitone χ ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, s ≤ 1 → χ s = 1) ∧ (∀ s, 2 ≤ s → χ s = 0) ∧
      (∀ s, s < 1 ∨ 2 < s → deriv χ s = 0) ∧
      (∀ s, |deriv χ s| ≤ C) := by
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχ1 (s : ℝ) (hs : s ≤ 1) : χ s = 1 := by
    simp only [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), sub_zero]
  have hχ0 (s : ℝ) (hs : 2 ≤ s) : χ s = 0 := by
    simp only [χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - 1), sub_self]
  have hd0 (s : ℝ) (hs : s < 1 ∨ 2 < s) : deriv χ s = 0 := by
    rcases hs with hs | hs
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hs] with r hr
      exact hχ1 r hr.le
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hs] with r hr
      exact hχ0 r hr.le
  have hdc : HasCompactSupport (deriv χ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    intro s hs
    constructor
    · by_contra hh
      exact hs (hd0 s (Or.inl (lt_of_not_ge hh)))
    · by_contra hh
      exact hs (hd0 s (Or.inr (lt_of_not_ge hh)))
  obtain ⟨C, hC⟩ := hdc.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hχ).2.continuous
  refine ⟨χ, max C 0, le_max_right _ _, hχ, ?_, ?_, hχ1, hχ0, hd0, ?_⟩
  · intro s t hst
    exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hst 1)) 1
  · intro s
    constructor <;> dsimp only [χ] <;>
      linarith [Real.smoothTransition.nonneg (s - 1), Real.smoothTransition.le_one (s - 1)]
  · intro s
    exact (hC s).trans (le_max_left _ _)

/-- Composition with a positive energy scale has compact support whenever
the energy has compact sublevels. -/
theorem hasCompactSupport_energy_cutoff
    {X : Type*} [TopologicalSpace X] [T2Space X] {E : X → ℝ}
    (hsublevels : ∀ R : ℝ, IsCompact {x | E x ≤ R})
    {χ : ℝ → ℝ} (hχ0 : ∀ s, 2 ≤ s → χ s = 0) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x => χ (E x / R)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hsublevels (2 * R))
  intro x hx
  by_contra h
  have hx' : 2 * R < E x := lt_of_not_ge h
  exact hx (hχ0 _ ((le_div_iff₀ hR).mpr hx'.le))

/-- The actual chain derivative of the energy cutoff in any direction. -/
theorem fderiv_energy_cutoff_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {χ : ℝ → ℝ} {x : X} {R : ℝ}
    (hE : DifferentiableAt ℝ E x) (hχ : DifferentiableAt ℝ χ (E x / R)) (v : X) :
    fderiv ℝ (fun y => χ (E y / R)) x v =
      (deriv χ (E x / R) / R) * fderiv ℝ E x v := by
  have hEr : HasFDerivAt (fun y => E y / R) (R⁻¹ • fderiv ℝ E x) x := by
    simpa only [div_eq_mul_inv, mul_comm] using hE.hasFDerivAt.const_mul R⁻¹
  have hchain := hχ.hasDerivAt.comp_hasFDerivAt x hEr
  change HasFDerivAt (fun y => χ (E y / R)) _ x at hchain
  rw [hchain.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- At each fixed finite energy, the cutoff is eventually exactly one. -/
theorem energy_cutoff_eventually_eq_one
    {χ : ℝ → ℝ} (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (s : ℝ) :
    ∀ᶠ R : ℝ in atTop, χ (s / R) = 1 := by
  filter_upwards [eventually_ge_atTop (max s 1)] with R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
  exact hχ1 _ ((div_le_one hRpos).mpr ((le_max_left _ _).trans hR))

/-- A genuinely integrable field has integrable cutoff products at every
scale and their full real-scale L1 limit. No finite ambient measure is needed. -/
theorem integrable_and_tendsto_l1_energy_cutoff
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {E f : X → ℝ}
    (hE : AEMeasurable E μ) (hf : Integrable f μ)
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχrange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) :
    (∀ R : ℝ, Integrable (fun x => χ (E x / R) * f x) μ) ∧
      Tendsto (fun R : ℝ => ∫ x, ‖χ (E x / R) * f x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hi (R : ℝ) : Integrable (fun x => χ (E x / R) * f x) μ := by
    apply hf.bdd_mul (c := (1 : ℝ)) (hχ.measurable.comp_aemeasurable (hE.div_const R)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hχrange _).1] using (hχrange (E x / R)).2
  refine ⟨hi, ?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun R x => ‖χ (E x / R) * f x - f x‖) (f := fun _ => (0 : ℝ))
    (fun x => ‖f x‖)
    (Eventually.of_forall fun R => ((hi R).sub hf).norm.aestronglyMeasurable) ?_ hf.norm ?_
  · simpa only [integral_zero] using ht
  · filter_upwards with R
    exact Eventually.of_forall fun x => by
      rw [show χ (E x / R) * f x - f x = (χ (E x / R) - 1) * f x by ring,
        norm_norm, norm_mul]
      have hb : ‖χ (E x / R) - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hχrange (E x / R)).1, (hχrange (E x / R)).2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (f x))
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [energy_cutoff_eventually_eq_one hχ1 (E x)] with R hR
    simp only [hR, one_mul, sub_self, norm_zero]

/-- The actual norm integrals of an integrable field on receding energy
tails converge to zero, without any energy moment hypothesis. -/
theorem tendsto_integral_norm_energy_tail
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {E f : X → ℝ}
    (hE : Measurable E) (hf : Integrable f μ) :
    Tendsto (fun R : ℝ => ∫ x in {x | R ≤ E x}, ‖f x‖ ∂μ) atTop (𝓝 0) := by
  have hsets (R : ℝ) : MeasurableSet {x | R ≤ E x} := measurableSet_le measurable_const hE
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun R => ({x | R ≤ E x}).indicator (fun x => ‖f x‖))
    (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖)
    (Eventually.of_forall fun R => (hf.norm.indicator (hsets R)).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => by
      by_cases hx : R ≤ E x <;> simp [hx]) hf.norm ?_
  · simpa only [integral_indicator (hsets _), integral_zero] using ht
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (E x)] with R hR
    simp only [Set.indicator_of_notMem (show x ∉ {x | R ≤ E x} from not_le.mpr hR)]

end SpaceTimeHWI.Analysis

end
