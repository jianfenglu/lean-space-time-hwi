/-
Actual smooth approximating path laws from compact probability curves.
-/
module

public import SpaceTimeHWI.Kinetic.PositiveCurrent
public import SpaceTimeHWI.Kinetic.CompactConvolution
public import SpaceTimeHWI.Kinetic.RegularizedContinuityEquation
public import SpaceTimeHWI.Kinetic.SmoothSuperposition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Positive regularized probability laws with actual characteristics

Product-kernel smoothing of the original occupation current, followed by a
positive stationary probability background, yields a smooth compactly supported
literal quotient drift. Actual compact concentration of the original marginals
supplies compact support; no pointwise restriction on the original drift off
its singular support is needed. The established smooth-flow theorem then
constructs a probability on characteristics with exactly the regularized
marginals, including both interval endpoints.

A concrete normalized Gaussian supplies a smooth strictly positive background
in every finite-dimensional real Hilbert space, including dimension zero.
These are ordinary regularization providers. Convergence to the original rough
curve and current, the common-observable limit criterion and outer radial
localization remain separate obligations.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal ContDiff Convolution ProbabilityTheory

namespace SpaceTimeHWI.Kinetic

/-- Every finite-dimensional real Hilbert space has a concrete smooth strictly
positive normalized Gaussian density, including the zero-dimensional space. -/
theorem exists_smooth_positive_gaussian_background
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < p x) ∧
      Integrable p volume ∧ (∫ x, p x) = 1 := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (1 : ℂ)) (by norm_num) 0 (0 : E)
  have hc : Integrable (fun x : E => Complex.exp ((-‖x‖ ^ 2 : ℝ) : ℂ)) volume := by
    simpa only [zero_mul, add_zero, neg_one_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg] using h
  have hr : Integrable (fun x : E => (Complex.exp ((-‖x‖ ^ 2 : ℝ) : ℂ)).re) volume := hc.re
  have hi : Integrable (fun x : E => Real.exp (-‖x‖ ^ 2)) volume := by
    simpa only [Complex.exp_ofReal_re] using hr
  have hpos : 0 < ∫ x : E, Real.exp (-‖x‖ ^ 2) := integral_exp_pos hi
  refine ⟨fun x => Real.exp (-‖x‖ ^ 2) / ∫ y : E, Real.exp (-‖y‖ ^ 2),
    ((contDiff_norm_sq ℝ).neg.exp).div_const _,
    (fun x => div_pos (Real.exp_pos _) hpos), hi.div_const _, ?_⟩
  rw [integral_div, div_self hpos.ne']

section CompactRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_time_space_product_kernel
    {χ : ℝ → ℝ} {ψ : E → ℝ}
    (hχ : HasCompactSupport χ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun z : ℝ × E => χ z.1 * ψ z.2) := by
  apply HasCompactSupport.intro (hχ.isCompact.prod hψ.isCompact)
  intro z hz
  by_cases ht : z.1 ∈ tsupport χ
  · have hx : z.2 ∉ tsupport ψ := fun hx => hz ⟨ht, hx⟩
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

/-- Actual compactly concentrated probability laws and their original weak
current construct smooth positive regularized laws and actual characteristic
path probabilities. The original laws may be singular, and only local full
current integrability is required. The target law and drift are the literal
product-kernel and stationary-background constructions. -/
theorem exists_path_probability_of_regularized_compact_curve
    {c a b d ε : ℝ} (hcd : c ≤ d) (hab : a ≤ b)
    (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddHaarMeasure]
    {K : Set E} (hK : IsCompact K) (hν : ∀ t : Icc c d, (ν t : Measure E) Kᶜ = 0)
    {B : ℝ × E → E}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hcd ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν) B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ tsupport χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1)
    {p : E → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ x, 0 < p x)
    (hpmass : ∫ x, p x ∂σ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let η := occupationMeasure hcd ν
    let k := fun z : ℝ × E => χ z.1 * ψ z.2
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let J := (fun z => ((1 : ℝ), B z)) ⋆[L, η] k
    let J' : ℝ × E → ℝ × E := fun z => (1 - δ) • J z + δ • (p z.2, (0 : E))
    let b' : ℝ × E → E := fun z => ((J' z).1)⁻¹ • (J' z).2
    ContDiff ℝ ∞ b' ∧ HasCompactSupport b' ∧ (∀ z, 0 < (J' z).1) ∧
      ∃ ν' : C(Icc a b, ProbabilityMeasure E),
        (∀ t : Icc a b, (ν' t : Measure E) =
          σ.withDensity (fun x => ENNReal.ofReal ((J' (t, x)).1))) ∧
        HasWeakContinuityEquation
          ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
          (occupationMeasure hab ν') b' ∧
        ∃ P : ProbabilityMeasure C(Icc a b, E),
          (∀ t : Icc a b, P.map (fun γ => γ t) = ν' t) ∧
          ∀ᵐ γ ∂(P : Measure C(Icc a b, E)),
            AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
            ∀ᵐ t ∂volume.restrict (Icc a b),
              HasDerivAt (fun s => γ (projIcc a b hab s))
                (b' (t, γ (projIcc a b hab t))) t := by
  intro η k L J J' b'
  obtain ⟨hJs, hJw, hJ0, _, ν₀, hν₀⟩ :=
    exists_smooth_measure_current_probability_curve hcd hca hbd ν σ hJ hweak
      hχ hcχ hχ0 hχmass hχsupport hψ hcψ hψ0 hψmass
  change ContDiff ℝ ∞ J at hJs
  change Analysis.HasWeakDivergenceZero _ ((volume : Measure ℝ).prod σ) J at hJw
  change ∀ z, 0 ≤ (J z).1 at hJ0
  change ∀ t : Icc a b, (ν₀ t : Measure E) =
    σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1)) at hν₀
  obtain ⟨_, hJ'pos, hbs, ν', _, hν', hν'w⟩ :=
    exists_positive_smooth_current_probability_curve hab ν₀ σ hJs hJw hJ0 hν₀
      hp hp0 hpmass hδ0 hδ1
  have hJc : HasCompactSupport J := hasCompactSupport_occupation_current_convolution
    hcd ν hK hν B (hasCompactSupport_time_space_product_kernel hcχ hcψ)
  have hbc : HasCompactSupport b' := hasCompactSupport_background_quotient_current hJc p δ
  obtain ⟨P, hmarg, hchar⟩ :=
    exists_path_probability_of_smooth_compact_timeDependent_weak_equation hab ν' hbs hbc hν'w
  exact ⟨hbs, hbc, hJ'pos, ν', hν', hν'w, P, hmarg, hchar⟩

end CompactRegularization
end SpaceTimeHWI.Kinetic
