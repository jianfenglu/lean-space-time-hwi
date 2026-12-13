module

public import SpaceTimeHWI.Kinetic.GalileanGibbsRenormalization
public import SpaceTimeHWI.Probability.GibbsRenormalizedIntegrand
public import SpaceTimeHWI.Analysis.GalileanDensityCurrent
public import SpaceTimeHWI.Analysis.EntropyTruncation
import Mathlib.Tactic.Ring

/-!
# Actual normalized Galilean endpoint chains

The original occupation weak equation yields the genuine smoothed Gibbs
chain. Density-law convolution identities and the pointwise normalized
velocity identity expand its rate into the literal three Lebesgue terms
used by the strong rate limits. Vacuum, local current integrability and
the closed-time density traces are retained. This module does not pass
the smoothing parameter to zero or assert the original source chain.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ContDiff Convolution ENNReal NNReal Topology Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual weak kinetic equation gives the complete normalized smoothed
rate between every pair of closed times. Both the density and corrected
current are the literal convolutions used in the strong rate limits. -/
theorem galilean_gibbs_normalized_local_renormalization
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ρ : Z → ℝ) (hρ : ∀ t, Integrable (fun z => ρ (t, z)) volume)
    (hρ0 : ∀ t, ∀ᵐ z ∂volume, 0 ≤ ρ (t, z))
    (hν : ∀ t : Icc a c, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    {A : Z → V} (hA : Measurable A)
    (hfinite : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hac ν) < ⊤)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) (fun p => (p.2.2, -gradient U p.2.1 + A p)))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hkn : ∀ z, 0 ≤ k z) (ψ : 𝓓((⊤ : Opens P), ℝ)) (n : ℕ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let K : ℝ → P → ℝ := fun t y => k (y.1 - t • y.2, y.2)
    let R : Z → ℝ := fun p =>
      (K p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => ρ (p.1, z))) p.2
    let F : Z → V := fun p =>
      (K p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => ρ (p.1, z) • A (p.1, z))) p.2 +
        R p • gradient U p.2.1 -
        (K p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun z => ρ (p.1, z) • gradient U z.1)) p.2
    let S : Z → V := fun p =>
      gradient (fun v => R (p.1, (p.2.1, v))) p.2.2 + R p • p.2.2
    let q : Z → ℝ := fun p => R p / w p.2
    let rate : Z → ℝ := fun p =>
      (w p.2 * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1)) * entropyTruncation n (q p) +
        deriv (entropyTruncation n) (q p) * fderiv ℝ ψ p.2 (0, F p) +
        ψ p.2 * (entropyCutoff n (q p) *
          ⟪(Real.sqrt (R p))⁻¹ • F p, (Real.sqrt (R p))⁻¹ • S p⟫)
    (∀ t ∈ Icc a c, Integrable (fun z => ψ z * entropyTruncation n (q (t, z))) μ) ∧
      IntegrableOn (fun t => ∫ z, rate (t, z)) (Ioo a c) ∧
      AbsolutelyContinuousOnInterval (fun t => ∫ z, ψ z * entropyTruncation n (q (t, z)) ∂μ) a c ∧
      ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
        (∫ z, ψ z * entropyTruncation n (q (t, z)) ∂μ) -
          (∫ z, ψ z * entropyTruncation n (q (s, z)) ∂μ) =
          ∫ r in s..t, ∫ z, rate (r, z) := by
  intro μ w K R F S q rate
  obtain ⟨C, hC0, hC, _, _⟩ := entropyTruncation_bounded_derivatives_and_growth n
  have hCn (r : ℝ) : ‖deriv (entropyTruncation n) r‖₊ ≤ (⟨C, hC0⟩ : ℝ≥0) := by
    change ‖deriv (entropyTruncation n) r‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hC r
  have hc := galilean_gibbs_local_renormalization hac ν U hU hZ
    (fun t z => ρ (t.1, z)) (fun t => hρ t.1) (fun t => hρ0 t.1) hν hA hfinite hweak
    hk hkc (entropyTruncation_contDiff n) hCn ψ
  let κ := probabilityCurveKernel hac ν
  let Rw : Z → ℝ := fun p => ∫ y,
    k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) ∂κ p.1
  let Mw : Z → V := fun p => ∫ y,
    k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) •
      (-gradient U y.1 + A (p.1, y)) ∂κ p.1
  let qw : Z → ℝ := fun p => Rw p / w p.2
  let Ww : Z → V := fun p => (w p.2)⁻¹ • (Mw p + Rw p • gradient U p.2.1)
  let Qw : Z → ℝ := fun p =>
    entropyTruncation n (qw p) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
      fderiv ℝ (fun z => ψ z * deriv (entropyTruncation n) (qw (p.1, z))) p.2 (0, Ww p)
  have hR (t : ℝ) (ht : t ∈ Icc a c) (z : P) : Rw (t, z) = R (t, z) := by
    have hκ : (κ t : Measure P) = (ν ⟨t, ht⟩ : Measure P) :=
      probabilityCurveKernel_of_mem hac ν ht
    have h := integrable_galilean_kernel_eq_density_convolution
      (hρ t).aemeasurable (hρ0 t) (hν ⟨t, ht⟩) hk.continuous hkc t z
    change (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂κ t) = _
    rw [hκ]
    exact h.2.2
  have hTrace (t : ℝ) (ht : t ∈ Icc a c) :
      (∫ z, ψ z * entropyTruncation n (qw (t, z)) ∂μ) =
        ∫ z, ψ z * entropyTruncation n (q (t, z)) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change ψ z * entropyTruncation n (Rw (t, z) / w z) = _
      rw [hR t ht z]
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hIntegral (f : P → ℝ) : (∫ z, f z ∂μ) = ∫ z, w z * f z := by
    rw [hμ,
      integral_withDensity_eq_integral_toReal_smul hw.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hAi := integrable_of_quadratic_action hA hfinite
  have hAt : ∀ᵐ t ∂volume.restrict (Ioo a c), Integrable (fun z => A (t, z)) (κ t) :=
    (Measure.integrable_compProd_iff hAi.aestronglyMeasurable).mp hAi |>.1
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
  have hrate : (fun t => ∫ z, Qw (t, z) ∂μ) =ᵐ[volume.restrict (Ioo a c)]
      fun t => ∫ z, rate (t, z) := by
    filter_upwards [hAt, ae_restrict_mem measurableSet_Ioo] with t htA ht
    have htcc : t ∈ Icc a c := Ioo_subset_Icc_self ht
    have hκ : (κ t : Measure P) = (ν ⟨t, htcc⟩ : Measure P) :=
      probabilityCurveKernel_of_mem hac ν htcc
    have hAloc : LocallyIntegrable (fun z => A (t, z)) (ν ⟨t, htcc⟩ : Measure P) := by
      rw [← hκ]
      exact htA.locallyIntegrable
    have hB : LocallyIntegrable (fun z : P => -gradient U z.1 + A (t, z))
        (ν ⟨t, htcc⟩ : Measure P) :=
      (hgrad.comp continuous_fst).neg.locallyIntegrable.add hAloc
    have hcur (z : P) : Mw (t, z) + Rw (t, z) • gradient U z.1 = F (t, z) := by
      have h := galilean_corrected_law_current_eq_convolution
        (hρ t).aemeasurable (hρ0 t) (hν ⟨t, htcc⟩) hAloc hgrad hk.continuous hkc t z
      simp only [← hκ] at h
      exact h.2
    have hScore (z : P) : gradient (fun v => Rw (t, (z.1, v))) z.2 + Rw (t, z) • z.2 =
        S (t, z) := by
      have heq : (fun v : V => Rw (t, (z.1, v))) = fun v => R (t, (z.1, v)) :=
        funext fun v => hR t htcc (z.1, v)
      rw [heq, hR t htcc z]
    have hvel (z : P) :
        w z * fderiv ℝ (fun y => ψ y * deriv (entropyTruncation n) (qw (t, y))) z
            (0, Ww (t, z)) =
          deriv (entropyTruncation n) (q (t, z)) * fderiv ℝ ψ z (0, F (t, z)) +
          ψ z * entropyCutoff n (q (t, z)) *
            ⟪(Real.sqrt (R (t, z)))⁻¹ • F (t, z), (Real.sqrt (R (t, z)))⁻¹ • S (t, z)⟫ := by
      have hn := (gibbs_galilean_normalized_velocity_integrand U hU hZ (ν ⟨t, htcc⟩)
        (hρ t) (hρ0 t) (hν ⟨t, htcc⟩) hB hk hkc hkn t z
        (entropyTruncation_contDiff n) (mul_entropyTruncation_second_deriv n) ψ).2
      simp only [← hκ] at hn
      change w z * fderiv ℝ (fun y => ψ y * deriv (entropyTruncation n) (qw (t, y))) z
          (0, Ww (t, z)) =
        deriv (entropyTruncation n) (Rw (t, z) / w z) *
          fderiv ℝ ψ z (0, Mw (t, z) + Rw (t, z) • gradient U z.1) +
        ψ z * entropyCutoff n (Rw (t, z) / w z) *
          ⟪(Real.sqrt (Rw (t, z)))⁻¹ • (Mw (t, z) + Rw (t, z) • gradient U z.1),
            (Real.sqrt (Rw (t, z)))⁻¹ •
              (gradient (fun v => Rw (t, (z.1, v))) z.2 + Rw (t, z) • z.2)⟫ at hn
      rw [hcur z, hScore z, hR t htcc z] at hn
      exact hn
    rw [hIntegral]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change w z * (entropyTruncation n (qw (t, z)) *
        fderiv ℝ ψ z (z.2, -gradient U z.1) +
        fderiv ℝ (fun y => ψ y * deriv (entropyTruncation n) (qw (t, y))) z
          (0, Ww (t, z))) = rate (t, z)
      rw [mul_add, hvel z]
      dsimp only [rate, q, qw]
      rw [hR t htcc z]
      ring
  have htime : IntegrableOn (fun t => ∫ z, Qw (t, z) ∂μ) (Ioo a c) := hc.2.2.1
  have hAC : AbsolutelyContinuousOnInterval
      (fun t => ∫ z, ψ z * entropyTruncation n (qw (t, z)) ∂μ) a c := hc.2.2.2.1
  refine ⟨?_, htime.congr hrate, hAC.congr (fun t ht =>
    hTrace t (by simpa only [uIcc_of_le hac] using ht)), ?_⟩
  · intro t ht
    apply (hc.1 t ht).congr
    exact Eventually.of_forall fun z => by
      change ψ z * entropyTruncation n (Rw (t, z) / w z) = _
      rw [hR t ht z]
  · intro s hs t ht
    rw [← hTrace t ht, ← hTrace s hs]
    rw [hc.2.2.2.2 s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2)) hrate


end SpaceTimeHWI.Kinetic

end
