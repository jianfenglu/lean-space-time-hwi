/-
Actual occupation compatibility for positive stationary regularizations.
-/
module

public import SpaceTimeHWI.Kinetic.RegularizedBoundaryError
public import SpaceTimeHWI.Kinetic.UniformKernelOscillation
public import SpaceTimeHWI.Kinetic.OccupationDensityAE
import Mathlib.Analysis.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Occupation compatibility of the actual regularized laws

The marginal-density identities identify the regularized occupation measures.
The literal convolved current, positive quotient, shrinking time buffers and
one common compact then imply the bounded-observable compatibility needed by
the compact characteristic-law limit. Integrability and measurability of the
actual regularized drifts are conclusions.

This is a compact-localized ordinary theorem. Original full-drift integrability
is explicit at this localized stage; it does not replace the radial hypothesis
needed for source A.5. Probability laws with the prescribed density formulas
are supplied by the existing actual regularized-current construction. No
compatibility or characteristic-law limit is assumed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction Convolution

namespace SpaceTimeHWI.Kinetic

private theorem continuous_integral_shifted_kernel_smul
    {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {η : Measure X} {f : X → F}
    (hf : Integrable f η) {k : X → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    Continuous (fun y => ∫ x, k (y - x) • f x ∂η) := by
  obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuous hk
  have hbound : BddAbove (range (fun x => ‖k x‖)) := by
    refine ⟨C, ?_⟩
    rintro v ⟨x, rfl⟩
    exact hC x
  let L : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have heq : (f ⋆[L, η] k) = (fun y => ∫ x, k (y - x) • f x ∂η) := by
    funext y
    rw [convolution_def]
    rfl
  rw [← heq]
  exact hbound.continuous_convolution_right_of_integrable L hf hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The actual positive regularized probability curves satisfy the common
bounded-observable occupation compatibility estimate. One compact and one
observable are fixed before choosing the eventual approximation index. -/
theorem occupation_compatibility_of_stationary_regularization
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E))
    {B : ℝ × E → E} (hB : Integrable B (occupationMeasure hab ν))
    {K : Set E} (hK : IsCompact K)
    (hνK : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0)
    {c d ε δ : ℕ → ℝ}
    (hca : ∀ n, c n ≤ a) (hbd : ∀ n, b ≤ d n)
    (hε0 : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hleft : ∀ n, a - c n ≤ 2 * ε n)
    (hright : ∀ n, d n - b ≤ 2 * ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n ≤ 1)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (σ : Measure E) [SFinite σ] [σ.IsAddRightInvariant]
    {ks : ℕ → ℝ × E → ℝ}
    (hks : ∀ n, Continuous (ks n)) (hkc : ∀ n, HasCompactSupport (ks n))
    (hki : ∀ n, Integrable (ks n) ((volume : Measure ℝ).prod σ))
    (hk0 : ∀ n z, 0 ≤ ks n z)
    (hkmass : ∀ n, ∫ z, ks n z ∂((volume : Measure ℝ).prod σ) = 1)
    (hshrink : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ z, ks n z ≠ 0 → ‖z‖ < r)
    {p : ℝ × E → ℝ} (hp : Measurable p) (hp0 : ∀ z, 0 < p z)
    (hpi : IntegrableOn p (Ioo a b ×ˢ (univ : Set E))
      ((volume : Measure ℝ).prod σ))
    (νs : ℕ → C(Icc a b, ProbabilityMeasure E)) :
    let hcd : ∀ n, c n ≤ d n := fun n => (hca n).trans (hab.trans (hbd n))
    let νe : (n : ℕ) → C(Icc (c n) (d n), ProbabilityMeasure E) := fun _n =>
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    let ηe := fun n => occupationMeasure (hcd n) (νe n)
    let B' := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
    let rs := fun n y => ∫ x, ks n (y - x) ∂ηe n
    let js := fun n y => ∫ x, ks n (y - x) • B' x ∂ηe n
    let qs := fun n y => (1 - δ n) * rs n y + δ n * p y
    let bs := fun n y => (qs n y)⁻¹ • ((1 - δ n) • js n y)
    (∀ n (t : Icc a b), (νs n t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal (qs n (t, x)))) →
      (∀ n, Measurable (bs n)) ∧
      (∀ n, Integrable (bs n) (occupationMeasure hab (νs n))) ∧
      ∀ G : (ℝ × E) →ᵇ E, ∀ tol : ℝ, 0 < tol →
        ∀ᶠ n in atTop,
          (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤
            (∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) + tol := by
  intro hcd νe ηe B' rs js qs bs hlaw
  let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod σ
  let S : Set (ℝ × E) := Ioo a b ×ˢ (univ : Set E)
  have hBi (n : ℕ) : Integrable B' (ηe n) := by
    have hi := (integral_norm_sub_stationary_extension (hca n) hab (hbd n)
      ν hB (0 : (ℝ × E) →ᵇ E)).1
    simpa only [FunLike.coe_zero, Pi.zero_apply, sub_zero] using hi
  have hrs (n : ℕ) : Continuous (rs n) := by
    have hi := continuous_integral_shifted_kernel_smul
      (integrable_const (1 : ℝ) : Integrable _ (ηe n)) (hks n) (hkc n)
    simpa only [smul_eq_mul, mul_one] using hi
  have hjs (n : ℕ) : Continuous (js n) :=
    continuous_integral_shifted_kernel_smul (hBi n) (hks n) (hkc n)
  have hqs (n : ℕ) : Measurable (qs n) :=
    ((hrs n).measurable.const_mul _).add (hp.const_mul _)
  have hηs (n : ℕ) : occupationMeasure hab (νs n) =
      (μ.restrict S).withDensity (fun z => ENNReal.ofReal (qs n z)) := by
    rw [occupationMeasure_eq_withDensity_prod_of_aemeasurable hab (νs n) σ
      (hqs n).aemeasurable (hlaw n), Measure.restrict_prod_eq_prod_univ]
  have hquant (n : ℕ) (G : (ℝ × E) →ᵇ E) {ω : ℝ}
      (hosc : ∀ᵐ x ∂ηe n, ∀ y, ks n (y - x) ≠ 0 → ‖G x - G y‖ ≤ ω) :
      Integrable (fun z => bs n z - G z) (occupationMeasure hab (νs n)) ∧
        (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤
          (1 - δ n) * ((∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) +
            4 * ε n * ‖G‖ + ω * (d n - c n)) +
            δ n * (∫ z in S, p z * ‖G z‖ ∂μ) := by
    rw [hηs n]
    exact integral_regularized_stationary_extension_sub_le
      (hca n) hab (hbd n) (hε0 n) (hleft n) (hright n) ν hB μ
      (hks n) (hkc n) (hki n) (hk0 n) (hkmass n) hp hp0 hpi
      (hδ0 n) (hδ1 n) G hosc
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hqs n).inv.smul ((hjs n).measurable.const_smul _)
  · intro n
    have hi := (hquant n (0 : (ℝ × E) →ᵇ E) (ω := 0)
      (Eventually.of_forall fun x y _ => by simp)).1
    simpa only [FunLike.coe_zero, Pi.zero_apply, sub_zero] using hi
  · intro G tol htol
    let C : ℝ := b - a + 4
    have hC : 0 < C := by dsimp [C]; linarith only [hab]
    let ω : ℝ := tol / (2 * C)
    have hω : 0 < ω := div_pos htol (mul_pos (by norm_num) hC)
    have hωC : ω * C = tol / 2 := by
      dsimp [ω]
      field_simp [ne_of_gt hC]
    have hc (n : ℕ) : a - 2 ≤ c n := by
      linarith only [hleft n, hε1 n]
    have hd (n : ℕ) : d n ≤ b + 2 := by
      linarith only [hright n, hε1 n]
    have hlength (n : ℕ) : d n - c n ≤ C := by
      dsimp [C]
      linarith only [hc n, hd n]
    have hosc := eventually_kernel_oscillation_for_all_concentrated_measures
      ((isCompact_Icc : IsCompact (Icc (a - 2) (b + 2))).prod hK)
      hshrink G hω
    let D : ℝ := ∫ z in S, p z * ‖G z‖ ∂μ
    have hsmall : Tendsto (fun n => 4 * ε n * ‖G‖ + δ n * D) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, zero_add] using
        ((tendsto_const_nhds.mul hεlim).mul_const ‖G‖).add (hδlim.mul_const D)
    filter_upwards [hosc, hsmall.eventually (eventually_le_nhds (half_pos htol))]
      with n hn hsmalln
    have hconc : ηe n (Icc (a - 2) (b + 2) ×ˢ K)ᶜ = 0 :=
      stationary_occupation_common_compact_concentration hab (hcd n)
        (hc n) (hd n) ν hK hνK
    have hbound := (hquant n G (hn (ηe n) hconc)).2
    let A : ℝ := ∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν
    have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
    have he : 0 ≤ 4 * ε n * ‖G‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (hε0 n)) (norm_nonneg G)
    have hl : 0 ≤ ω * (d n - c n) :=
      mul_nonneg hω.le (sub_nonneg.mpr (hcd n))
    have hδupper : 1 - δ n ≤ 1 := sub_le_self _ (hδ0 n).le
    have hfactor : (1 - δ n) * (A + 4 * ε n * ‖G‖ + ω * (d n - c n)) ≤
        A + 4 * ε n * ‖G‖ + ω * (d n - c n) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hδupper (add_nonneg (add_nonneg hA he) hl)
    have hoscwidth : ω * (d n - c n) ≤ tol / 2 :=
      (mul_le_mul_of_nonneg_left (hlength n) hω.le).trans_eq hωC
    change (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤ A + tol
    change (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤
      (1 - δ n) * (A + 4 * ε n * ‖G‖ + ω * (d n - c n)) + δ n * D at hbound
    linarith only [hbound, hfactor, hoscwidth, hsmalln]

end SpaceTimeHWI.Kinetic

end
