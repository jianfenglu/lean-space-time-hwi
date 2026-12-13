/-
Actual smoothed Gibbs endpoint formula from the original weak kinetic equation.
-/
module

public import SpaceTimeHWI.Kinetic.GalileanRenormalization
public import SpaceTimeHWI.Probability.GalileanGibbsPairing
public import SpaceTimeHWI.Kinetic.ControlledDrift
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actual smoothed Gibbs spatial and time chain

The original weak kinetic equation supplies the actual time derivative of
the Galilean kernel observable. Its genuine time chain is combined with
the proved nonlinear Gibbs spatial pairing. The original densities are
only nonnegative L1 representatives of the actual marginal laws; neither
their smoothness nor joint measurability is imposed here.

The conclusion preserves every endpoint and proves the time integrability
of the actual spatial rate. Each spatial term is genuinely integrable on
one full-measure set of times. The velocity term remains the derivative of
the compact nonlinear test. Expanding it into score products, proving the
separate joint L1 bounds, and passing to the smoothing and entropy limits
are subsequent source obligations. This ordinary theorem does not close
Lemma A.4.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ContDiff Distributions ENNReal NNReal

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private theorem locallyIntegrable_phase_controlled_current
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {U : V → ℝ} (hU : ContDiff ℝ 1 U)
    {A : Z → V} (hA : Measurable A)
    (hfinite : (∫⁻ q, ENNReal.ofReal (‖A q‖ ^ 2) ∂occupationMeasure hac ν) < ⊤) :
    LocallyIntegrable
      (fun q : Z => ((1 : ℝ), (q.2.2, -gradient U q.2.1 + A q)))
      (occupationMeasure hac ν) := by
  have hAi : Integrable A (occupationMeasure hac ν) :=
    integrable_of_quadratic_action hA hfinite
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv one_ne_zero)
  have hham : Continuous (fun q : Z => ((1 : ℝ), (q.2.2, -gradient U q.2.1))) :=
    continuous_const.prodMk
      (continuous_snd.snd.prodMk (hgrad.comp continuous_snd.fst).neg)
  let L : V →L[ℝ] Z :=
    (ContinuousLinearMap.inr ℝ ℝ P).comp (ContinuousLinearMap.inr ℝ V V)
  have hLi : Integrable (fun q => L (A q)) (occupationMeasure hac ν) := L.integrable_comp hAi
  apply (hham.locallyIntegrable.add hLi.locallyIntegrable).congr
  filter_upwards with q
  change ((1 : ℝ) + 0, (q.2.2, -gradient U q.2.1) + (0, A q)) = _
  simp only [Prod.mk_add_mk, add_zero]

/-- The original weak kinetic equation and finite control action imply the
actual local Gibbs endpoint formula for its genuine smoothed density.
Smoothness, time regularity, the spatial identity and the integrability of
the rate are conclusions. The compact velocity derivative is not yet
expanded into its two score terms. -/
theorem galilean_gibbs_local_renormalization
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ρ : Icc a c → P → ℝ) (hρ : ∀ t, Integrable (ρ t) volume)
    (hρ0 : ∀ t, ∀ᵐ z ∂volume, 0 ≤ ρ t z)
    (hν : ∀ t, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ t z)))
    {A : Z → V} (hA : Measurable A)
    (hfinite : (∫⁻ q, ENNReal.ofReal (‖A q‖ ^ 2) ∂occupationMeasure hac ν) < ⊤)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) (fun q => (q.2.2, -gradient U q.2.1 + A q)))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {C : ℝ≥0} (hC : ∀ r, ‖deriv β r‖₊ ≤ C)
    (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : Z → ℝ := fun p => ∫ y,
      k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
        ∂probabilityCurveKernel hac ν p.1
    let M : Z → V := fun p => ∫ y,
      k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) •
        (-gradient U y.1 + A (p.1, y)) ∂probabilityCurveKernel hac ν p.1
    let g : Z → ℝ := fun p => R p / w p.2
    let W : Z → V := fun p => (w p.2)⁻¹ • (M p + R p • gradient U p.2.1)
    let Q : Z → ℝ := fun p =>
      β (g p) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
        fderiv ℝ (fun z => ψ z * deriv β (g (p.1, z))) p.2 (0, W p)
    (∀ t ∈ Icc a c, Integrable (fun z => ψ z * β (g (t, z))) μ) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a c),
      Integrable (fun z => β (g (t, z)) * fderiv ℝ ψ z (z.2, -gradient U z.1)) μ ∧
      Integrable (fun z => fderiv ℝ (fun y => ψ y * deriv β (g (t, y))) z
        (0, W (t, z))) μ) ∧
    IntegrableOn (fun t => ∫ z, Q (t, z) ∂μ) (Ioo a c) ∧
    AbsolutelyContinuousOnInterval (fun t => ∫ z, ψ z * β (g (t, z)) ∂μ) a c ∧
    ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      (∫ z, ψ z * β (g (t, z)) ∂μ) - (∫ z, ψ z * β (g (s, z)) ∂μ) =
        ∫ r in s..t, ∫ z, Q (r, z) ∂μ := by
  intro μ w R M g W Q
  let D : Z → ℝ := fun p => ∫ y,
    fderiv ℝ (fun q : Z => k
      (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2))
      (p.1, y) (1, (y.2, -gradient U y.1 + A (p.1, y)))
        ∂probabilityCurveKernel hac ν p.1
  let J : Z → ℝ := fun p => ψ p.2 * deriv β (g p) * D p
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hInt (f : P → ℝ) : Integrable f μ ↔ Integrable (fun z => w z * f z) volume := by
    rw [hμ, integrable_withDensity_iff_integrable_smul'
      hw.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hIntegral (f : P → ℝ) : (∫ z, f z ∂μ) = ∫ z, w z * f z := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul
      hw.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hJloc := locallyIntegrable_phase_controlled_current hac ν (hU.of_le (by simp)) hA hfinite
  have htime := galilean_kernel_local_time_renormalization hac ν hJloc hweak
    hk hkc hw.continuous hw0 (hβ.of_le (by simp)) hC ψ
  change Integrable (fun p => (ψ p.2 * w p.2) * deriv β (g p) * (D p / w p.2))
      ((volume.restrict (Ioo a c)).prod volume) ∧
    (∀ t ∈ Icc a c, Integrable (fun z => (ψ z * w z) * β (g (t, z))) volume) ∧
    AbsolutelyContinuousOnInterval (fun t => ∫ z, (ψ z * w z) * β (g (t, z))) a c ∧
    ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      (∫ z, (ψ z * w z) * β (g (t, z))) - (∫ z, (ψ z * w z) * β (g (s, z))) =
        ∫ r in s..t, ∫ z, (ψ z * w z) * deriv β (g (r, z)) * (D (r, z) / w z) at htime
  have hcancel (p : Z) :
      (ψ p.2 * w p.2) * deriv β (g p) * (D p / w p.2) = J p := by
    dsimp only [J]
    field_simp [(hw0 p.2).ne']
  have hJi : Integrable J ((volume.restrict (Ioo a c)).prod volume) :=
    htime.1.congr (Eventually.of_forall hcancel)
  have htraceEq (t : ℝ) :
      (∫ z, ψ z * β (g (t, z)) ∂μ) = ∫ z, (ψ z * w z) * β (g (t, z)) := by
    rw [hIntegral]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hAi : Integrable A (occupationMeasure hac ν) := integrable_of_quadratic_action hA hfinite
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo a c),
      Integrable (fun y => A (t, y)) (probabilityCurveKernel hac ν t) :=
    (Measure.integrable_compProd_iff hAi.aestronglyMeasurable).mp hAi |>.1
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
  have hspatial : ∀ᵐ t ∂volume.restrict (Ioo a c),
      Integrable (fun z => β (g (t, z)) * fderiv ℝ ψ z (z.2, -gradient U z.1)) μ ∧
      Integrable (fun z => fderiv ℝ (fun y => ψ y * deriv β (g (t, y))) z
        (0, W (t, z))) μ ∧
      (∫ z, J (t, z)) = ∫ z, Q (t, z) ∂μ := by
    filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with t hAt ht
    have htcc : t ∈ Icc a c := Ioo_subset_Icc_self ht
    have hκ := probabilityCurveKernel_of_mem hac ν htcc
    have hB : LocallyIntegrable (fun y : P => -gradient U y.1 + A (t, y))
        (ν ⟨t, htcc⟩ : Measure P) := by
      rw [← hκ]
      exact (hgrad.comp continuous_fst).neg.locallyIntegrable.add hAt.locallyIntegrable
    have hfixed := gibbs_galilean_renormalized_pairing U hU hZ (ν ⟨t, htcc⟩)
      (hρ ⟨t, htcc⟩) (hρ0 ⟨t, htcc⟩) (hν ⟨t, htcc⟩) hB hk hkc t hβ ψ
    simp only [← hκ] at hfixed
    exact ⟨hfixed.2.1, hfixed.2.2.1, hfixed.2.2.2⟩
  have heq : (fun t => ∫ z, J (t, z)) =ᵐ[volume.restrict (Ioo a c)]
      (fun t => ∫ z, Q (t, z) ∂μ) := hspatial.mono (fun _ ht => ht.2.2)
  have hrate : IntegrableOn (fun t => ∫ z, Q (t, z) ∂μ) (Ioo a c) :=
    hJi.integral_prod_left.congr heq
  refine ⟨?_, hspatial.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), hrate, ?_, ?_⟩
  · intro t ht
    apply (hInt _).mpr
    refine (htime.2.1 t ht).congr (Eventually.of_forall fun z => ?_)
    change (ψ z * w z) * β (g (t, z)) = w z * (ψ z * β (g (t, z)))
    ring
  · exact htime.2.2.1.congr (fun t _ => (htraceEq t).symm)
  · intro s hs t ht
    rw [htraceEq t, htraceEq s, htime.2.2.2 s hs t ht]
    calc
      _ = ∫ r in s..t, ∫ z, J (r, z) := by
        apply intervalIntegral.integral_congr
        intro r _hr
        apply integral_congr_ae
        exact Eventually.of_forall fun z => hcancel (r, z)
      _ = _ := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2)) heq

end SpaceTimeHWI.Kinetic

end
