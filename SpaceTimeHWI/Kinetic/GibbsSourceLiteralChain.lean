module

public import SpaceTimeHWI.Kinetic.GibbsSourceLocalChain
public import SpaceTimeHWI.Analysis.GibbsNormalizedPairing
public import SpaceTimeHWI.Analysis.EntropyTruncationUniqueness

/-!
# Literal local entropy-truncation chain for the original densities

The normalized mixed-field formula is converted to the source pairing using
the positive Gibbs weight. Every canonical density slice agrees with its
original prescribed representative. The source curvature equation and two
normalizations identify any C² extension on the nonnegative density domain,
including zero, so the formula uses its literal first and second derivatives.

The same constructed score works for every index, characterized extension,
compact test and pair of closed times. Actual iterated absolute integrability
is proved without imposing joint measurability on the original representatives.
This is an ordinary provider; author approval of an exact source anchor is a
separate step.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace Convolution Topology Distributions

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal source integrand and original endpoint representatives for
any C² real extension characterized by the source curvature/normalizations.
No values at negative densities are identified. Because the original slices
need not form a jointly measurable representative, absolute integrability
is stated for the actual iterated time-space integrals. -/
theorem gibbs_source_local_endpoint_chain_literal
    {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < (⊤ : ℝ≥0∞))
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < (⊤ : ℝ≥0∞))
    :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let B : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    ∃ S : Z → V, StronglyMeasurable S ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • B p) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • S p) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)
        ∂(volume.restrict (Ioo 0 T)).prod volume) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
          (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
          ∂volume.restrict (Ioo 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasWeakGradientAlong (⊤ : Opens P)
        (ContinuousLinearMap.inr ℝ V V) (g (projIcc 0 T hT t))
        (fun z => (w z)⁻¹ • S (t, z))) ∧
      (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod volume,
        ρ p = 0 → S p = 0 ∧ B p = 0) ∧
      ∀ (n : ℕ) (β : ℝ → ℝ), ContDiff ℝ 2 β →
        (∀ r : ℝ, 0 < r → deriv (deriv β) r = entropyCutoff n r / r) →
        β 1 = 0 → deriv β 1 = 0 →
      ∀ ψ : 𝓓((⊤ : Opens P), ℝ),
      let rate : Z → ℝ := fun p =>
        β (g (projIcc 0 T hT p.1) p.2) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
          deriv β (g (projIcc 0 T hT p.1) p.2) * fderiv ℝ ψ p.2 (0, W p) +
          ψ p.2 * (deriv (deriv β) (g (projIcc 0 T hT p.1) p.2) *
            ⟪W p, (w p.2)⁻¹ • S p⟫)
      let H : ℝ → ℝ := fun t => ∫ z, ψ z * β (g (projIcc 0 T hT t) z) ∂μ
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun z => rate (t, z)) μ) ∧
        Integrable (fun t => ∫ z, ‖rate (t, z)‖ ∂μ) (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun z => ψ z * β (g (projIcc 0 T hT t) z)) μ) ∧
        IntervalIntegrable (fun t => ∫ z, rate (t, z) ∂μ) volume 0 T ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          H t - H s = ∫ u in s..t, ∫ z, rate (u, z) ∂μ := by
  intro μ κ f w ρ B Ω hPDE
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨S, hS, hBn, hSn, hSaction, hweak, hzero, _, hchain⟩ :=
    gibbs_source_local_endpoint_chain_gibbs hT U hU hZ ν g hg0 hmass hν W hW hcontrol hFisher hPDE
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  have hf0 (p : Z) : 0 ≤ f p := ENNReal.toReal_nonneg
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hagree (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT t) := by
    rw [projIcc_of_mem hT ht]
    exact hrn.2.2.2 ⟨t, ht⟩
  refine ⟨S, hS, hBn, hSn, hSaction, hweak, hzero, ?_⟩
  intro n β hβ hsecond hvalue hfirst ψ rate H
  have hchar := entropyTruncation_unique_on_nonneg n hβ hsecond hvalue hfirst
  let Jg : Z → ℝ := fun p => (w p.2)⁻¹ *
    ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫
  let rateC : Z → ℝ := fun p =>
    entropyTruncation n (f p) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
      deriv (entropyTruncation n) (f p) * fderiv ℝ ψ p.2 (0, W p) +
      ψ p.2 * (entropyCutoff n (f p) * Jg p)
  let HC : ℝ → ℝ := fun t =>
    ∫ z, ψ z * entropyTruncation n (g (projIcc 0 T hT t) z) ∂μ
  have htrace (t : ℝ) :
      (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) =ᵐ[μ]
      fun z => ψ z * β (g (projIcc 0 T hT t) z) := by
    filter_upwards [hg0 (projIcc 0 T hT t)] with z hz
    rw [hchar.1 hz]
  have hH : HC = H := funext fun t => integral_congr_ae (htrace t)
  have hrate (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun z => rateC (t, z)) =ᵐ[μ] fun z => rate (t, z) := by
    filter_upwards [hagree t ht] with z hz
    have hm := entropy_cutoff_normalized_gibbs_mixed_eq_second_deriv n
      (w z) (f (t, z)) (hw0 z) (hf0 (t, z)) (W (t, z)) (S (t, z))
    change entropyCutoff n (f (t, z)) * Jg (t, z) =
      deriv (deriv (entropyTruncation n)) (f (t, z)) *
        ⟪W (t, z), (w z)⁻¹ • S (t, z)⟫ at hm
    change entropyTruncation n (f (t, z)) * fderiv ℝ ψ z (z.2, -gradient U z.1) +
      deriv (entropyTruncation n) (f (t, z)) * fderiv ℝ ψ z (0, W (t, z)) +
      ψ z * (entropyCutoff n (f (t, z)) * Jg (t, z)) = _
    rw [hm, ← hchar.1 (hf0 (t, z)), ← hchar.2.1 (hf0 (t, z)),
      ← hchar.2.2 (hf0 (t, z)), hz]
  have hrateIntegral (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ z, rateC (t, z) ∂μ) = ∫ z, rate (t, z) ∂μ := integral_congr_ae (hrate t ht)
  have hc := hchain ψ n
  change Integrable rateC (τ.prod μ) ∧
    (∀ t ∈ Icc 0 T, Integrable
      (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) μ) ∧
    IntervalIntegrable (fun t => ∫ z, rateC (t, z) ∂μ) volume 0 T ∧
    AbsolutelyContinuousOnInterval HC 0 T ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      HC t - HC s = ∫ u in s..t, ∫ z, rateC (u, z) ∂μ at hc
  rw [hH] at hc
  refine ⟨?_, ?_, ?_, ?_, hc.2.2.2.1, ?_⟩
  · filter_upwards [hc.1.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t hi ht
    exact hi.congr (hrate t (Ioo_subset_Icc_self ht))
  · apply hc.1.integral_norm_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards [hrate t (Ioo_subset_Icc_self ht)] with z hz
    exact congrArg norm hz
  · intro t ht
    exact (hc.2.1 t ht).congr (htrace t)
  · apply hc.2.2.1.congr
    intro t ht
    apply hrateIntegral t
    simpa only [uIcc_of_le hT] using uIoc_subset_uIcc ht
  · intro s hs t ht
    rw [hc.2.2.2.2 s hs t ht]
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    exact hrateIntegral u ((uIcc_subset_Icc hs ht) (uIoo_subset_uIcc_self hu))


end SpaceTimeHWI.Kinetic

end
