module

public import SpaceTimeHWI.Kinetic.EntropyChainAssembly
public import SpaceTimeHWI.Analysis.ChainOscillation
import Mathlib.Tactic.FieldSimp

/-!
# Original-data entropy oscillation

The actual original-data entropy chain and normalized current/score fields
give a Cauchy--Schwarz oscillation bound. Weak-gradient uniqueness identifies
the score in the chain with the score whose exact Fisher action is known.
The time-average estimate is the ordinary step in source §5, equation
`eq:entropy-oscillation`; it does not assert the boundary-free LSI theorem.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace Distributions

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual original weak kinetic data give the pairwise entropy bound
and deviation from the actual time average. Its coefficient is the product
of the square roots of the original integrated current action and Fisher
information, with the source's normalized-time expression also retained.
All real conversions use the explicitly assumed finite extended actions. -/
theorem gibbs_source_entropy_oscillation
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
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ < ⊤) ∧
      IntervalIntegrable H volume 0 T ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |H t - H s| ≤ Real.sqrt A.toReal * Real.sqrt I.toReal) ∧
      ∀ t ∈ Icc 0 T,
        |H t - (∫ u in 0..T, H u) / T| ≤
          T * Real.sqrt ((A.toReal / T) * (I.toReal / T)) := by
  intro μ κ f w ρ B Ω A I H hPDE
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨S, hS, hBn, hSn, hweak, hJ, _, hfinite, hAC, hchain⟩ :=
    gibbs_source_normalized_entropy_chain hT.le U hU hZ hK ν g hg0 hmass hlaw
      hinit W hW hcontrol hFisher hPDE
  have hd := narrow_gibbs_curve_joint_lebesgue_density hT.le τ U hU hZ ν g hg0 hmass hlaw
  have hcurrent := narrow_gibbs_curve_ordinary_current_of_source hT.le τ U hU hZ ν g
    hg0 hmass hlaw W hW hcontrol
  obtain ⟨S₀, hS₀, _, _, _, hweak₀, haction₀⟩ :=
    narrow_gibbs_curve_joint_score hT.le τ U hU hZ ν g hg0 hmass hlaw hFisher
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hratio (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun z => ρ (t, z) / w z) =ᵐ[volume] g (projIcc 0 T hT.le t) := by
    filter_upwards [hd.2.2.2.1 ⟨t, ht⟩] with z hz
    change ρ (t, z) = w z * g ⟨t, ht⟩ z at hz
    rw [projIcc_of_mem hT.le ht, hz]
    exact mul_div_cancel_left₀ _ (hw0 z).ne'
  have hscoreEq : S =ᵐ[τ.prod volume] S₀ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hS.measurable hS₀.measurable)).mpr
    filter_upwards [hweak, hweak₀, ae_restrict_mem measurableSet_Ioo] with t ht ht₀ htm
    have hweakG₀ := (gibbs_density_ratio_weak_velocity_gradient U hU hZ ht₀).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using
        hratio t (Ioo_subset_Icc_self htm)) Filter.EventuallyEq.rfl
    have heq := ht.unique hweakG₀
    simp only [Opens.coe_top, Measure.restrict_univ] at heq
    filter_upwards [heq] with z hz
    change (w z)⁻¹ • S (t, z) = (w z)⁻¹ • S₀ (t, z) at hz
    have hc := congrArg (fun v : V => w z • v) hz
    simpa only [smul_smul, mul_inv_cancel₀ (hw0 z).ne', one_smul] using hc
  have hBaction : (∫⁻ p, quadraticAction (ρ p).toNNReal (B p) ∂τ.prod volume) = A :=
    hcurrent.2.2.2.2
  have hSaction : (∫⁻ p, quadraticAction (ρ p).toNNReal (S p) ∂τ.prod volume) = I := by
    calc
      _ = ∫⁻ p, quadraticAction (ρ p).toNNReal (S₀ p) ∂τ.prod volume :=
        lintegral_congr_ae (hscoreEq.mono fun p hp => by rw [hp])
      _ = I := haction₀
  have hBfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (B p) ∂τ.prod volume) ≠ ⊤ :=
    (hBaction.trans_lt hcontrol).ne
  have hSfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (S p) ∂τ.prod volume) ≠ ⊤ :=
    (hSaction.trans_lt hFisher).ne
  have hBsq : (∫ p, ‖(Real.sqrt (ρ p))⁻¹ • B p‖ ^ 2 ∂τ.prod volume) = A.toReal := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hBn]
    exact (norm_toLp_inv_sqrt_smul_sq_eq_real_action hd.1.aemeasurable
      (Eventually.of_forall hd.2.1) hcurrent.1.aestronglyMeasurable hBfinite).trans
      (congrArg ENNReal.toReal hBaction)
  have hSsq : (∫ p, ‖(Real.sqrt (ρ p))⁻¹ • S p‖ ^ 2 ∂τ.prod volume) = I.toReal := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hSn]
    exact (norm_toLp_inv_sqrt_smul_sq_eq_real_action hd.1.aemeasurable
      (Eventually.of_forall hd.2.1) hS.aestronglyMeasurable hSfinite).trans
      (congrArg ENNReal.toReal hSaction)
  have hprod := (integrable_inner_and_integral_norm_le_sqrt hBn hSn).2
  rw [hBsq, hSsq] at hprod
  have hpair : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |H t - H s| ≤ Real.sqrt A.toReal * Real.sqrt I.toReal := by
    intro s hs t ht
    rw [hchain s hs t ht]
    exact (abs_intervalIntegral_fiber_le_integral_norm hJ hs ht).trans hprod
  have hcont : ContinuousOn H (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hAC.continuousOn
  have hHint : IntervalIntegrable H volume 0 T :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT.le] using hcont)
  refine ⟨fun t ht => (hfinite t ht).1, hHint, hpair, ?_⟩
  intro t ht
  have hscale : T * Real.sqrt ((A.toReal / T) * (I.toReal / T)) =
      Real.sqrt A.toReal * Real.sqrt I.toReal := by
    rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      Real.sqrt_mul_self hT.le, Real.sqrt_mul ENNReal.toReal_nonneg]
    field_simp
  rw [hscale]
  exact abs_sub_time_average_le_of_pairwise_bound hT hcont hpair ht

end SpaceTimeHWI.Kinetic
