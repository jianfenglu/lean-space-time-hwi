module

public import SpaceTimeHWI.Kinetic.EntropyOscillation
public import SpaceTimeHWI.Kinetic.CurveDensity
public import SpaceTimeHWI.Kinetic.OccupationDensity
public import SpaceTimeHWI.Probability.ConditionalEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Entropy of the actual spacetime law

The jointly measurable kernel RN density identifies KL of the actual
composition-product law with the extended integral of fiber KL divergences.
The normalized time law is the literal T⁻¹-scaled restriction of volume.
Finite fiber entropy and actual interval integrability then identify its
real KL value with the time average in source lines 239–242.

The final ordinary provider discharges those finiteness and integrability
premises from the original weak kinetic data and proves the entropy
oscillation estimate of source lines 1205–1208 centered at the actual
spacetime-law entropy. No jointly measurable supplied density is assumed,
and no unapproved source-facing surface is imported.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace Distributions

namespace SpaceTimeHWI.Probability

/-- A dominated Markov family has measurable fiber entropy and its actual
joint-law entropy is the integral of those fiber entropies. Infinite values
are retained; no entropy integrability is assumed. -/
theorem kernel_klDiv_measurable_and_compProd_eq_lintegral
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated S X]
    (τ : Measure S) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel S X) [IsMarkovKernel κ] (hκ : ∀ s, κ s ≪ μ) :
    Measurable (fun s => klDiv (κ s) μ) ∧
      klDiv (τ ⊗ₘ κ) (τ.prod μ) = ∫⁻ s, klDiv (κ s) μ ∂τ := by
  let f : S × X → ℝ := fun p => (κ.rnDeriv (Kernel.const S μ) p.1 p.2).toReal
  have hf : Measurable f := measurable_toReal_kernel_rnDeriv_const κ μ
  have hn (p : S × X) : 0 ≤ f p := ENNReal.toReal_nonneg
  have hrep := kernel_density_integrable_mass_withDensity κ μ hκ
  have hm (s : S) : ∫ x, f (s, x) ∂μ = 1 := (hrep s).2.1
  have hlaw (s : S) : μ.withDensity (fun x => ENNReal.ofReal (f (s, x))) = κ s :=
    (hrep s).2.2
  have hjoint : τ ⊗ₘ κ = (τ.prod μ).withDensity (fun p => ENNReal.ofReal (f p)) :=
    Kinetic.compProd_eq_withDensity_prod_of_ae_eq hf.ennreal_ofReal
      (Eventually.of_forall fun s => (hlaw s).symm)
  constructor
  · have h := measurable_fiber_klDiv_of_normalized_density hf hn hm
    simpa only [hlaw] using h
  · rw [hjoint, klDiv_prod_withDensity_eq_lintegral_fiber hf hn hm]
    simp only [hlaw]

end SpaceTimeHWI.Probability

namespace SpaceTimeHWI.Kinetic

/-- The literal normalized open time interval is a probability measure. -/
theorem normalized_open_time_isProbabilityMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)) := by
  constructor
  simp only [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top

/-- All finite closed-time fiber entropies and their genuine interval
integrability identify the entropy of the actual normalized spacetime law
with the real time average. These are explicit hypotheses of this ordinary
measure-theoretic bridge, to be discharged by the original-data chain. -/
theorem narrow_curve_spacetime_klDiv_eq_average
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
    {T : ℝ} (hT : 0 < T) (ν : C(Icc 0 T, ProbabilityMeasure X))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hac : ∀ s, (ν s : Measure X) ≪ μ)
    (hfinite : ∀ s, klDiv (ν s : Measure X) μ < ⊤)
    (hI : IntervalIntegrable
      (fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure X) μ).toReal) volume 0 T) :
    let τ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    let κ := probabilityCurveKernel hT.le ν
    klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal =
        (∫ t in 0..T, (klDiv (ν (projIcc 0 T hT.le t) : Measure X) μ).toReal) / T := by
  intro τ κ
  let : IsProbabilityMeasure τ := normalized_open_time_isProbabilityMeasure hT
  have hκ (t : ℝ) : κ t ≪ μ := hac (projIcc 0 T hT.le t)
  have hdata := Probability.kernel_klDiv_measurable_and_compProd_eq_lintegral τ μ κ hκ
  let H : ℝ → ℝ := fun t => (klDiv (κ t) μ).toReal
  have hH0 (t : ℝ) : 0 ≤ H t := ENNReal.toReal_nonneg
  have hi₀ : Integrable H (volume.restrict (Ioo 0 T)) :=
    hI.1.mono_set Ioo_subset_Ioc_self
  have hi : Integrable H τ := hi₀.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hT).ne')
  have hlin : (∫⁻ t, klDiv (κ t) μ ∂τ) = ENNReal.ofReal (∫ t, H t ∂τ) := by
    calc
      _ = ∫⁻ t, ENNReal.ofReal (H t) ∂τ := lintegral_congr fun t =>
        (ENNReal.ofReal_toReal (hfinite (projIcc 0 T hT.le t)).ne).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall hH0)).symm
  have hmean : (∫ t, H t ∂τ) = (∫ t in 0..T, H t) / T := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
      smul_eq_mul, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact mul_comm _ _
  rw [hdata.2, hlin]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg hH0), hmean]
  rfl

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Genuine original kinetic data give finite entropy of their actual
normalized spacetime law and the source entropy-oscillation bound centered
at that law's KL divergence. All finite fiber entropy and integrability
premises of the preceding measure-theoretic bridge are proved internally. -/
theorem gibbs_source_spacetime_entropy_oscillation
    {T : ℝ} (hT : 0 < T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ t, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g t z)
    (hmass : ∀ t, (∫ z, g t z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hlaw : ∀ t, (ν t : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g t z)))
    (hinit : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT.le ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let B : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let A : ℝ≥0∞ := ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
    let I : ℝ≥0∞ := ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)
    let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
    let τ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ < ⊤) ∧
      IntervalIntegrable H volume 0 T ∧
      klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal = (∫ u in 0..T, H u) / T ∧
      ∀ t ∈ Icc 0 T,
        |H t - (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal| ≤
          T * Real.sqrt ((A.toReal / T) * (I.toReal / T)) := by
  intro μ κ f w ρ B Ω A I H τ hPDE
  obtain ⟨hfinite, hI, _, havg⟩ := gibbs_source_entropy_oscillation hT U hU hZ hK
    ν g hg0 hmass hlaw hinit W hW hcontrol hFisher hPDE
  have hac (s : Icc 0 T) : (ν s : Measure P) ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hfinite' (s : Icc 0 T) : klDiv (ν s : Measure P) μ < ⊤ := by
    have h := hfinite s.1 s.2
    simpa only [projIcc_of_mem hT.le s.2] using h
  have hspace := narrow_curve_spacetime_klDiv_eq_average hT ν μ hac hfinite' hI
  refine ⟨hfinite, hI, hspace.1, hspace.2, ?_⟩
  intro t ht
  rw [hspace.2]
  exact havg t ht

end SpaceTimeHWI.Kinetic
