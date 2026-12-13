module

public import SpaceTimeHWI.Kinetic.GibbsSourceControl
public import SpaceTimeHWI.Kinetic.GalileanGibbsNormalizedChain
public import SpaceTimeHWI.Probability.GibbsWeakRatio
public import SpaceTimeHWI.Probability.GalileanGibbsRateLimit
public import SpaceTimeHWI.Probability.GalileanGibbsTrace
public import SpaceTimeHWI.Analysis.SpaceTimeChainLimit
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Local Gibbs renormalization from the original source data

The original narrow density curve, literal source current, finite integrated
control action, finite velocity Fisher information and genuine weak PDE
produce one global weak score. A tensor product of normalized smooth bumps
is constructed within the proof. The actual Galilean smoothed endpoint
identity, full positive-scale rate limits and every fixed-time trace limit
then give the original local entropy-truncation chain at all closed times.

Both ordinary Lebesgue and Gibbs reference measure forms are supplied. The
Gibbs mixed rate is globally integrable by the constructed normalized L2
fields and positive-weight cancellation. No joint measurability of the
original density representatives, assumed convergence, positive-time finite
entropy, or preexisting local chain is required. These ordinary providers
are not themselves approved source anchors.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace Convolution Topology Distributions

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual local endpoint chain from the original narrow Gibbs curve,
literal source W action, genuine weak equation, and source velocity Fisher.
The score and its global action are constructed once before all compact
tests, truncation indices and endpoint times. -/
theorem gibbs_source_local_endpoint_chain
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
      ∀ (ψ : 𝓓((⊤ : Opens P), ℝ)) (n : ℕ),
      let rate : Z → ℝ := fun p =>
        (w p.2 * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1)) *
            entropyTruncation n (ρ p / w p.2) +
          deriv (entropyTruncation n) (ρ p / w p.2) * fderiv ℝ ψ p.2 (0, B p) +
          ψ p.2 * (entropyCutoff n (ρ p / w p.2) *
            ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫)
      let H : ℝ → ℝ := fun t => ∫ z, ψ z * entropyTruncation n (g (projIcc 0 T hT t) z) ∂μ
      Integrable rate ((volume.restrict (Ioo 0 T)).prod volume) ∧
        (∀ t ∈ Icc 0 T, Integrable
          (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) μ) ∧
        IntervalIntegrable (fun t => ∫ z, rate (t, z)) volume 0 T ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          H t - H s = ∫ u in s..t, ∫ z, rate (u, z) := by
  intro μ κ f w ρ B Ω hPDE
  let b : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  let θ : P → ℝ := fun z => b.normed volume z.1 * b.normed volume z.2
  have hθ : ContDiff ℝ ∞ θ :=
    (b.contDiff_normed.comp contDiff_fst).mul (b.contDiff_normed.comp contDiff_snd)
  have hcθ : HasCompactSupport θ := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((b.hasCompactSupport_normed (μ := volume)).prod
        (b.hasCompactSupport_normed (μ := volume)))
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hθ0 (z : P) : 0 ≤ θ z := mul_nonneg (b.nonneg_normed _) (b.nonneg_normed _)
  have hθmass : ∫ y, θ y = 1 := by
    change (∫ y, b.normed volume y.1 * b.normed volume y.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul, b.integral_normed, one_mul]
  let k : ℝ → ℝ → P → ℝ := fun ε t y =>
    (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2))
  let R : ℝ → Z → ℝ := fun ε p =>
    (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => ρ (p.1, z))) p.2
  let Bε : ℝ → Z → V := fun ε p =>
    (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun z => B (p.1, z))) p.2 +
      R ε p • gradient U p.2.1 -
      (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun z => ρ (p.1, z) • gradient U z.1)) p.2
  let Sε : ℝ → Z → V := fun ε p =>
    gradient (fun v => R ε (p.1, (p.2.1, v))) p.2.2 + R ε p • p.2.2
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let A : Z → V := fun p => (ρ p)⁻¹ • B p
  have hd := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hρint : Integrable ρ (τ.prod volume) := hd.2.2.2.2.1
  have hρ0 : ∀ᵐ p ∂τ.prod volume, 0 ≤ ρ p := Eventually.of_forall hd.2.1
  have hcurrent := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g
    hg0 hmass hν W hW hcontrol
  have hB : Measurable B := hcurrent.1
  have hBfinite : (∫⁻ p, (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) ≠ ⊤ :=
    (hcurrent.2.2.2.2.trans_lt hcontrol).ne
  obtain ⟨S, hS, _, hSnorm, hSzero, hscore, hSaction⟩ :=
    narrow_gibbs_curve_joint_score hT τ U hU hZ ν g hg0 hmass hν hFisher
  have hSfinite : (∫⁻ p, (‖S p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂τ.prod volume) ≠ ⊤ :=
    (hSaction.trans_lt hFisher).ne
  have hc := narrow_gibbs_curve_weak_continuity_of_source hT U hU hZ ν g
    hg0 hmass hν W hW hcontrol hPDE
  have hfactor : ∀ᵐ p ∂τ.prod volume, ρ p • A p = B p :=
    (narrow_gibbs_curve_control_of_source hT U hU hZ ν g hg0 hmass hν W hW hcontrol).2.1
  have hfactor_slice : ∀ᵐ t ∂τ, ∀ᵐ z ∂volume, ρ (t, z) • A (t, z) = B (t, z) :=
    Measure.ae_ae_of_ae_prod hfactor
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hμac : μ ≪ (volume : Measure P) := by
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _
  have hratio (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun z => ρ (t, z) / w z) =ᵐ[volume] g (projIcc 0 T hT t) := by
    filter_upwards [hd.2.2.2.1 ⟨t, ht⟩] with z hz
    change ρ (t, z) = w z * g ⟨t, ht⟩ z at hz
    rw [projIcc_of_mem hT ht, hz]
    exact mul_div_cancel_left₀ _ (hw0 z).ne'
  have hweakg : ∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens P)
      (ContinuousLinearMap.inr ℝ V V) (g (projIcc 0 T hT t))
      (fun z => (w z)⁻¹ • S (t, z)) := by
    filter_upwards [hscore, ae_restrict_mem measurableSet_Ioo] with t ht htmem
    exact (gibbs_density_ratio_weak_velocity_gradient U hU hZ ht).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using
        hratio t (Ioo_subset_Icc_self htmem)) Filter.EventuallyEq.rfl
  refine ⟨S, hS, hcurrent.2.2.1, hSnorm, hSaction, hweakg, ?_, ?_⟩
  · filter_upwards [hcurrent.2.2.2.1] with p hp hzero
    exact ⟨hSzero p hzero, hp hzero⟩
  · intro ψ n rate H
    let rateε : ℝ → Z → ℝ := fun ε p =>
      (w p.2 * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1)) *
          entropyTruncation n (R ε p / w p.2) +
        deriv (entropyTruncation n) (R ε p / w p.2) * fderiv ℝ ψ p.2 (0, Bε ε p) +
        ψ p.2 * (entropyCutoff n (R ε p / w p.2) *
          ⟪(Real.sqrt (R ε p))⁻¹ • Bε ε p, (Real.sqrt (R ε p))⁻¹ • Sε ε p⟫)
    let Hε : ℝ → ℝ → ℝ := fun ε t =>
      ∫ z, ψ z * entropyTruncation n (R ε (t, z) / w z) ∂μ
    have hlimit := tendsto_gibbs_galilean_rate_zero_right U hU hZ hT hρint hρ0
      hB.aestronglyMeasurable hS.aestronglyMeasurable hBfinite hSfinite hscore
      hθ hcθ hθ0 hθmass ψ n
    change Integrable rate (τ.prod volume) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (rateε ε) (τ.prod volume)) ∧
      Tendsto (fun ε : ℝ => ∫ p, ‖rateε ε p - rate p‖ ∂τ.prod volume)
        (𝓝[>] 0) (𝓝 0) at hlimit
    have hlaw (s : Icc 0 T) : (ν s : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ (s.1, z))) := by
      rw [← probabilityCurveKernel_of_mem hT ν s.2]
      exact (hd.2.2.1 s.1).2.2.symm
    have hkε (ε : ℝ) : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) :=
      contDiff_const.mul (hθ.comp (contDiff_id.const_smul ε⁻¹))
    have hckε (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (scaledPhaseKernel θ ε) :=
      (hcθ.comp_smul (inv_ne_zero hε.ne')).mul_left
    have hknε (ε : ℝ) (hε : 0 < ε) (z : P) : 0 ≤ scaledPhaseKernel θ ε z :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (hθ0 _)
    have hchain : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T,
        Hε ε t - Hε ε 0 = ∫ u in 0..t, ∫ z, rateε ε (u, z) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      let FA : Z → V := fun p =>
        (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun z => ρ (p.1, z) • A (p.1, z))) p.2 + R ε p • gradient U p.2.1 -
          (k ε p.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun z => ρ (p.1, z) • gradient U z.1)) p.2
      let rateA : Z → ℝ := fun p =>
        (w p.2 * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1)) *
            entropyTruncation n (R ε p / w p.2) +
          deriv (entropyTruncation n) (R ε p / w p.2) * fderiv ℝ ψ p.2 (0, FA p) +
          ψ p.2 * (entropyCutoff n (R ε p / w p.2) *
            ⟪(Real.sqrt (R ε p))⁻¹ • FA p, (Real.sqrt (R ε p))⁻¹ • Sε ε p⟫)
      have hsm := galilean_gibbs_normalized_local_renormalization hT ν U hU hZ ρ
        (fun t => (hd.2.2.1 t).1) (fun t => Eventually.of_forall fun z => hd.2.1 (t, z))
        hlaw hc.1 hc.2.1 hc.2.2 (hkε ε) (hckε ε hε) (hknε ε hε) ψ n
      have heq : (fun t => ∫ z, rateA (t, z)) =ᵐ[τ]
          fun t => ∫ z, rateε ε (t, z) := by
        filter_upwards [hfactor_slice] with t ht
        have hconv := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
          (f := k ε t) Filter.EventuallyEq.rfl ht
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          have hF : FA (t, z) = Bε ε (t, z) := by
            dsimp only [FA, Bε]
            rw [hconv]
          dsimp only [rateA, rateε]
          rw [hF]
      intro t ht
      have he := hsm.2.2.2 0 ⟨le_rfl, hT⟩ t ht
      change Hε ε t - Hε ε 0 = ∫ u in 0..t, ∫ z, rateA (u, z) at he
      apply he.trans
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) heq
    obtain ⟨Cβ, hβ⟩ := entropyTruncation_exists_lipschitzWith n
    have htraces (t : ℝ) (ht : t ∈ Icc 0 T) :
        Integrable (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) μ ∧
        Tendsto (fun ε : ℝ => Hε ε t) (𝓝[>] 0) (𝓝 (H t)) := by
      have htr := tendsto_gibbs_galilean_trace_zero_right U hU hZ (ν ⟨t, ht⟩)
        (hd.2.2.1 t).1 (Eventually.of_forall fun z => hd.2.1 (t, z)) (hlaw ⟨t, ht⟩)
        hθ.continuous hcθ hθ0 hθmass t hβ ψ.continuous ψ.hasCompactSupport
      let Rlaw : ℝ → P → ℝ := fun ε z => ∫ y,
        (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2))
        ∂(ν ⟨t, ht⟩ : Measure P)
      have hRlaw (ε : ℝ) (hε : 0 < ε) (z : P) : Rlaw ε z = R ε (t, z) :=
        (integrable_galilean_kernel_eq_density_convolution (hd.2.2.1 t).1.aemeasurable
          (Eventually.of_forall fun y => hd.2.1 (t, y)) (hlaw ⟨t, ht⟩)
          (hkε ε).continuous (hckε ε hε) t z).2.2
      have hratioμ := hμac.ae_le (hratio t ht)
      have htarget : (fun z => ψ z * entropyTruncation n (ρ (t, z) / w z)) =ᵐ[μ]
          fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z) := by
        filter_upwards [hratioμ] with z hz
        rw [hz]
      have htarget' : (∫ z, ψ z * entropyTruncation n (ρ (t, z) / w z) ∂μ) = H t :=
        integral_congr_ae htarget
      refine ⟨htr.2.1.congr htarget, ?_⟩
      have hscalar : Tendsto (fun ε : ℝ => ∫ z, ψ z * entropyTruncation n (Rlaw ε z / w z) ∂μ)
          (𝓝[>] 0) (𝓝 (H t)) := by
        rw [← htarget']
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ htr.2.2
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [← integral_sub (htr.1 ε hε) htr.2.1]
        exact norm_integral_le_integral_norm _
      apply hscalar.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change ψ z * entropyTruncation n (Rlaw ε z / w z) =
          ψ z * entropyTruncation n (R ε (t, z) / w z)
        rw [hRlaw ε hε z]
    have hfinal := absoluteContinuous_endpoint_chain_of_spacetime_l1 hT
      hlimit.1 hlimit.2.1 hlimit.2.2 (fun t ht => (htraces t ht).2) hchain
    exact ⟨hlimit.1, fun t ht => (htraces t ht).1, hfinal⟩

/-- The same original-data endpoint chain under the Gibbs reference measure.
The globally integrable normalized mixed rate is derived from the constructed
L2 fields and the positive reference weight, with no integrability premise. -/
theorem gibbs_source_local_endpoint_chain_gibbs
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
      let Jg : Z → ℝ := fun p => (w p.2)⁻¹ *
        ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫
      Integrable Jg ((volume.restrict (Ioo 0 T)).prod μ) ∧
      ∀ (ψ : 𝓓((⊤ : Opens P), ℝ)) (n : ℕ),
      let rate : Z → ℝ := fun p =>
        entropyTruncation n (f p) * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1) +
          deriv (entropyTruncation n) (f p) * fderiv ℝ ψ p.2 (0, W p) +
          ψ p.2 * (entropyCutoff n (f p) * Jg p)
      let H : ℝ → ℝ := fun t => ∫ z, ψ z * entropyTruncation n (g (projIcc 0 T hT t) z) ∂μ
      Integrable rate ((volume.restrict (Ioo 0 T)).prod μ) ∧
        (∀ t ∈ Icc 0 T, Integrable
          (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) μ) ∧
        IntervalIntegrable (fun t => ∫ z, rate (t, z) ∂μ) volume 0 T ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          H t - H s = ∫ u in s..t, ∫ z, rate (u, z) ∂μ := by
  intro μ κ f w ρ B Ω hPDE
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨S, hS, hBn, hSn, hSaction, hweak, hzero, hchain⟩ :=
    gibbs_source_local_endpoint_chain hT U hU hZ ν g hg0 hmass hν W hW hcontrol hFisher hPDE
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hprod : τ.prod μ = (τ.prod volume).withDensity
      (fun p => ENNReal.ofReal (w p.2)) := by
    rw [hμ, prod_withDensity_right hw.continuous.measurable.ennreal_ofReal]
  have hIntegral (a : P → ℝ) : (∫ z, a z ∂μ) = ∫ z, w z * a z := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul
      hw.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hIntegrable (a : Z → ℝ) : Integrable a (τ.prod μ) ↔
      Integrable (fun p => w p.2 * a p) (τ.prod volume) := by
    rw [hprod]
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul'
        (μ := τ.prod (volume : Measure P))
        (hw.continuous.measurable.comp measurable_snd).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g := a))
  refine ⟨S, hS, hBn, hSn, hSaction, hweak, hzero, ?_⟩
  intro Jg
  have hJ : Integrable (fun p : Z =>
      ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫) (τ.prod volume) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hBn hSn)
  have hJg : Integrable Jg (τ.prod μ) := (hIntegrable Jg).mpr (by
    simpa only [Jg, ← mul_assoc, mul_inv_cancel₀ (hw0 _).ne', one_mul] using hJ)
  refine ⟨hJg, ?_⟩
  intro ψ n rate H
  let rateO : Z → ℝ := fun p =>
    (w p.2 * fderiv ℝ ψ p.2 (p.2.2, -gradient U p.2.1)) *
        entropyTruncation n (ρ p / w p.2) +
      deriv (entropyTruncation n) (ρ p / w p.2) * fderiv ℝ ψ p.2 (0, B p) +
      ψ p.2 * (entropyCutoff n (ρ p / w p.2) *
        ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫)
  have hweight (p : Z) : w p.2 * rate p = rateO p := by
    have hq : ρ p / w p.2 = f p := mul_div_cancel_left₀ _ (hw0 p.2).ne'
    have hBpair : ((0 : V), B p) = w p.2 • ((0 : V), W p) := by
      simp only [B, Prod.smul_mk, smul_zero]
    have hBder : fderiv ℝ ψ p.2 (0, B p) = w p.2 * fderiv ℝ ψ p.2 (0, W p) := by
      rw [hBpair, map_smul, smul_eq_mul]
    dsimp only [rate, rateO, Jg]
    rw [hq, hBder]
    field_simp [(hw0 p.2).ne']
  have hrateInt : (fun t => ∫ z, rate (t, z) ∂μ) = fun t => ∫ z, rateO (t, z) := by
    funext t
    rw [hIntegral]
    exact integral_congr_ae (Eventually.of_forall fun z => hweight (t, z))
  have hc := hchain ψ n
  change Integrable rateO (τ.prod volume) ∧
    (∀ t ∈ Icc 0 T, Integrable
      (fun z => ψ z * entropyTruncation n (g (projIcc 0 T hT t) z)) μ) ∧
    IntervalIntegrable (fun t => ∫ z, rateO (t, z)) volume 0 T ∧
    AbsolutelyContinuousOnInterval H 0 T ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      H t - H s = ∫ u in s..t, ∫ z, rateO (u, z) at hc
  refine ⟨(hIntegrable rate).mpr ?_, hc.2.1, ?_, hc.2.2.2.1, ?_⟩
  · exact hc.1.congr (Eventually.of_forall fun p => (hweight p).symm)
  · rw [hrateInt]
    exact hc.2.2.1
  · rw [hrateInt]
    exact hc.2.2.2.2


end SpaceTimeHWI.Kinetic

end
