/-
Actual spacetime convolution of locally integrable continuity currents.
-/
module

public import SpaceTimeHWI.Kinetic.ContinuityEquationLift
public import SpaceTimeHWI.Analysis.WeakDivergenceAverage
public import SpaceTimeHWI.Kinetic.OccupationDensityAE
public import Mathlib.Analysis.Convolution
import SpaceTimeHWI.Analysis.MeasurePreservingAverage
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# Smoothing the actual weak current on an interior time strip

The current is translated by genuine measure-preserving affine maps. Each
translated equation is proved on the smaller observation domain by pulling
back compact tests. Compact kernel support and compact observation support
then give genuine product integrability on their compact input image. This
justifies Fubini and proves the weak equation for the literal convolution.

For an actual narrowly continuous probability curve, its given joint density
identifies the occupation measure with the full product measure weighted by
the zero-extended density. Local integrability of the actual occupation
current supplies local integrability of that literal density-current on all
spacetime. A smooth compact kernel therefore produces a genuinely smooth
current, and the smaller interval's weak equation is derived here.

Only local integrability of the full drift is used. Global force or full
drift integrability is never inferred from the energy or the potential.
These are ordinary regularization providers; normalization, a positive
denominator, a characteristic law, and the rough superposition conclusion
are not asserted by this packet.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Distributions ContDiff Convolution

namespace SpaceTimeHWI.Kinetic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [SFinite μ]

omit [FiniteDimensional ℝ X] [SFinite μ] in
private theorem weakDivergenceZero_mono {Ω Ω' : Opens X} {J : X → X}
    (h : Analysis.HasWeakDivergenceZero Ω μ J) (hΩ : Ω' ≤ Ω) :
    Analysis.HasWeakDivergenceZero Ω' μ J := by
  refine ⟨h.1.mono_set hΩ, ?_⟩
  intro φ
  let ψ : 𝓓(Ω, ℝ) :=
    { toFun := φ
      contDiff' := φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport
      tsupport_subset' := φ.tsupport_subset.trans hΩ }
  have heq : (∫ x in Ω, fderiv ℝ ψ x (J x) ∂μ) =
      ∫ x in Ω', fderiv ℝ φ x (J x) ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hΩ
    intro x hx
    have hn : x ∉ tsupport φ := fun hh => hx.2 (φ.tsupport_subset hh)
    change fderiv ℝ φ x (J x) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  rw [← heq]
  exact h.2 ψ

omit [SFinite μ] in
/-- Translating the actual current preserves its weak equation wherever the
translated observation domain lies inside the original domain. -/
theorem hasWeakDivergenceZero_translate [μ.IsAddLeftInvariant]
    {Ω Ω' : Opens X} {J : X → X} (h : Analysis.HasWeakDivergenceZero Ω μ J)
    (y : X) (hΩ : ∀ x ∈ Ω', x - y ∈ Ω) :
    Analysis.HasWeakDivergenceZero Ω' μ (fun x => J (x - y)) := by
  let Ωy : Opens X := ⟨(fun x : X => x + y) ⁻¹' (Ω' : Set X),
    Ω'.isOpen.preimage (continuous_id.add continuous_const)⟩
  have hsub : Ωy ≤ Ω := by
    intro x hx
    have := hΩ (x + y) hx
    simpa only [add_sub_cancel_right] using this
  have hp := hasWeakDivergenceZero_map_current
    (Ω := Ωy) (Ω' := Ω')
    (f := fun x : X => x + y)
    (J' := fun x => J (x - y))
    (contDiff_id.add contDiff_const)
    (Homeomorph.addRight y).isClosedEmbedding rfl
    (weakDivergenceZero_mono h hsub) (fun x _hx => by
      have hd : HasFDerivAt (fun z : X => z + y) (ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).add_const y
      rw [hd.fderiv]
      simp only [add_sub_cancel_right, ContinuousLinearMap.id_apply])
  simpa only [(measurePreserving_add_right μ y).map_eq] using hp

private theorem integrable_weighted_translate_on_compact [μ.IsAddLeftInvariant]
    [IsLocallyFiniteMeasure μ]
    {Ω Ω' : Opens X} {J : X → X} {k : X → ℝ}
    (hJ : LocallyIntegrableOn J Ω μ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hΩ : ∀ y ∈ tsupport k, ∀ x ∈ Ω', x - y ∈ Ω)
    {K : Set X} (hKΩ : K ⊆ Ω') (hK : IsCompact K) :
    Integrable (fun q : X × X => k q.1 • J (q.2 - q.1))
      ((μ.restrict (tsupport k)).prod (μ.restrict K)) := by
  let L : Set X := (fun q : X × X => q.2 - q.1) '' (tsupport k ×ˢ K)
  have hL : IsCompact L := (hc.prod hK).image (continuous_snd.sub continuous_fst)
  have hLΩ : L ⊆ Ω := by
    rintro x ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact hΩ y hy z (hKΩ hz)
  have hfi : Integrable (L.indicator J) μ :=
    (hJ.integrableOn_compact_subset hLΩ hL).integrable_indicator hL.measurableSet
  have hki : Integrable k (μ.restrict (tsupport k)) :=
    (hk.integrable_of_hasCompactSupport hc).integrableOn
  have hi := Analysis.integrable_smul_measurePreserving_integrand
    (show Measurable (fun q : X × X => q.2 - q.1) from
      (continuous_snd.sub continuous_fst).measurable)
    (fun y => measurePreserving_sub_right μ y) hki hfi
  have hiK : Integrable (fun q : X × X => k q.1 • (L.indicator J) (q.2 - q.1))
      ((μ.restrict (tsupport k)).prod (μ.restrict K)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  apply hiK.congr
  have hleft : ∀ᵐ q : X × X ∂(μ.restrict (tsupport k)).prod (μ.restrict K),
      q.1 ∈ tsupport k :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hc.measurableSet)
  have hright : ∀ᵐ q : X × X ∂(μ.restrict (tsupport k)).prod (μ.restrict K), q.2 ∈ K :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)
  filter_upwards [hleft, hright] with q hl hr
  rw [indicator_of_mem (show q.2 - q.1 ∈ L from ⟨q, ⟨hl, hr⟩, rfl⟩)]

/-- The literal compact-kernel convolution has zero weak divergence on the
smaller domain. Compact-product integrability is derived from local current
integrability and the actual compact input image of the translations. -/
theorem hasWeakDivergenceZero_compact_convolution [μ.IsAddLeftInvariant]
    [IsLocallyFiniteMeasure μ]
    {Ω Ω' : Opens X} {J : X → X} {k : X → ℝ}
    (h : Analysis.HasWeakDivergenceZero Ω μ J)
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hΩ : ∀ y ∈ tsupport k, ∀ x ∈ Ω', x - y ∈ Ω) :
    Analysis.HasWeakDivergenceZero Ω' μ
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) := by
  have hJ : ∀ᵐ y ∂μ.restrict (tsupport k),
      Analysis.HasWeakDivergenceZero Ω' μ (fun x => J (x - y)) := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    exact hasWeakDivergenceZero_translate h y (hΩ y hy)
  have havg := Analysis.hasWeakDivergenceZero_parameter_average hJ
    (k := k) (fun K hKΩ hK => by
      simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
        (integrable_weighted_translate_on_compact h.1 hk hc hΩ hKΩ hK).swap)
  have heq : (fun x => ∫ y in tsupport k, k y • J (x - y) ∂μ) =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) := by
    funext x
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  rwa [heq] at havg

/-- A smooth compact kernel gives both actual smoothness and the derived
weak equation. Global local integrability permits convolution at every
point, without requiring a finite global integral of the current. -/
theorem smooth_weak_current_convolution [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsLocallyFiniteMeasure μ]
    {Ω Ω' : Opens X} {J : X → X} {k : X → ℝ}
    (h : Analysis.HasWeakDivergenceZero Ω μ J) (hJ : LocallyIntegrable J μ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hΩ : ∀ y ∈ tsupport k, ∀ x ∈ Ω', x - y ∈ Ω) :
    ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) ∧
      Analysis.HasWeakDivergenceZero Ω' μ
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) :=
  ⟨hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hJ,
    hasWeakDivergenceZero_compact_convolution h hk.continuous hc hΩ⟩

section TimeStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The first component is exactly the convolved density, and the second
is exactly the convolved density-weighted drift. The identities use genuine
integrability of the vector convolution, including points at vacuum. -/
theorem convolution_density_current_eq
    {τ : Measure (ℝ × E)} [SFinite τ] [τ.IsAddLeftInvariant] [τ.IsNegInvariant]
    {r : ℝ × E → ℝ} {B : ℝ × E → E} {k : ℝ × E → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hJ : LocallyIntegrable (fun z => r z • ((1 : ℝ), B z)) τ) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, τ] (fun z => r z • ((1 : ℝ), B z))) =
      fun z => ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, τ] r) z,
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, τ] (fun w => r w • B w)) z) := by
  funext z
  have hi := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hJ z
  apply Prod.ext
  · have hf := ((ContinuousLinearMap.fst ℝ ℝ E).integral_comp_comm hi).symm
    change (∫ y, k y • (r (z - y) • ((1 : ℝ), B (z - y))) ∂τ).1 =
      ∫ y, k y * (r (z - y) * 1) ∂τ at hf
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
      using hf
  · exact ((ContinuousLinearMap.snd ℝ ℝ E).integral_comp_comm hi).symm

/-- A kernel whose time support stays within the stated buffer transports
the actual larger-strip equation to the smaller strip, with smoothness. -/
theorem smooth_weak_current_time_strip_convolution
    {τ : Measure (ℝ × E)} [SFinite τ] [τ.IsAddLeftInvariant] [τ.IsNegInvariant]
    [IsLocallyFiniteMeasure τ]
    {c a b d ε : ℝ} (hca : c + ε ≤ a) (hbd : b ≤ d - ε)
    {J : ℝ × E → ℝ × E} {k : ℝ × E → ℝ}
    (h : Analysis.HasWeakDivergenceZero
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ τ J)
    (hJ : LocallyIntegrable J τ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hkt : ∀ y ∈ tsupport k, |y.1| ≤ ε) :
    ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, τ] J) ∧
      Analysis.HasWeakDivergenceZero
        ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ τ
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, τ] J) := by
  apply smooth_weak_current_convolution h hJ hk hc
  intro y hy x hx
  have hy' := abs_le.mp (hkt y hy)
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · change c < x.1 - y.1
    linarith [hx.1.1]
  · change x.1 - y.1 < d
    linarith [hx.1.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The actual occupation measure has the literal density obtained by
setting the supplied joint density to zero outside the original time strip.
All given closed-time marginal laws are retained as the source input. -/
theorem occupationMeasure_eq_withDensity_indicator
    {c d : ℝ} (hcd : c ≤ d) (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] {ρ : ℝ × E → ℝ}
    (hρ : Measurable ρ)
    (hlaw : ∀ t : Icc c d, (ν t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal (ρ (t, x)))) :
    occupationMeasure hcd ν = ((volume : Measure ℝ).prod σ).withDensity
      (fun z => ENNReal.ofReal ((Ioo c d ×ˢ (univ : Set E)).indicator ρ z)) := by
  rw [occupationMeasure_eq_withDensity_prod_of_aemeasurable hcd ν σ hρ.aemeasurable hlaw]
  have hi : (fun z => ENNReal.ofReal ((Ioo c d ×ˢ (univ : Set E)).indicator ρ z)) =
      (Ioo c d ×ˢ (univ : Set E)).indicator (fun z => ENNReal.ofReal (ρ z)) := by
    funext z
    by_cases hz : z ∈ Ioo c d ×ˢ (univ : Set E)
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [hi, withDensity_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ]

/-- Smoothing an actual probability curve's density-current gives a smooth
current with the true weak equation on the buffered interior strip. The
input is the original occupation equation, not a regularized equation. -/
theorem smooth_occupation_current_convolution
    {c a b d ε : ℝ} (hcd : c ≤ d) (hca : c + ε ≤ a) (hbd : b ≤ d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddHaarMeasure] [σ.IsNegInvariant]
    {ρ : ℝ × E → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hlaw : ∀ t : Icc c d, (ν t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal (ρ (t, x))))
    {B : ℝ × E → E}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hcd ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν) B)
    {k : ℝ × E → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hkt : ∀ y ∈ tsupport k, |y.1| ≤ ε) :
    let r := (Ioo c d ×ˢ (univ : Set E)).indicator ρ
    let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod σ
    let J := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun z => r z • ((1 : ℝ), B z))
    ContDiff ℝ ∞ J ∧
      Analysis.HasWeakDivergenceZero
        ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ μ J := by
  intro r μ J
  have : μ.IsNegInvariant := ⟨by
    change Measure.map (fun z : ℝ × E => (-z.1, -z.2)) μ = μ
    simpa only [μ, Prod.map_def] using
      (((volume : Measure ℝ).measurePreserving_neg).prod σ.measurePreserving_neg).map_eq⟩
  have hr : Measurable r := hρ.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hr0 : ∀ z, 0 ≤ r z := indicator_nonneg (fun z _hz => hρ0 z)
  have hη : occupationMeasure hcd ν = μ.withDensity (fun z => ENNReal.ofReal (r z)) :=
    occupationMeasure_eq_withDensity_indicator hcd ν σ hρ hlaw
  have hJi : LocallyIntegrable (fun z => r z • ((1 : ℝ), B z)) μ := by
    rw [← locallyIntegrableOn_univ]
    apply (Analysis.locallyIntegrableOn_withDensity_ofReal_iff_smul
      (Ω := ⊤) hr.aemeasurable (Eventually.of_forall hr0)).mp
    rw [← hη]
    exact hJ.locallyIntegrableOn _
  have hweak : Analysis.HasWeakDivergenceZero
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ μ
      (fun z => r z • ((1 : ℝ), B z)) := by
    apply (Analysis.hasWeakDivergenceZero_withDensity_ofReal_iff
      hr.aemeasurable (Eventually.of_forall hr0)).mp
    rwa [← hη]
  exact smooth_weak_current_time_strip_convolution hca hbd hweak hJi hk hc hkt

end TimeStrip

end SpaceTimeHWI.Kinetic
end
