/-
Gaussian HWI inequality, logarithmic Sobolev inequality, and score-mean identity
under weak velocity gradients (Li--Lu, arXiv:2611.04831v2, Section 2).
-/
module

public import SpaceTimeHWI.Probability.Entropy
public import SpaceTimeHWI.Probability.WeakGaussian
public import SpaceTimeHWI.Analysis.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import SpaceTimeHWI.Algebra.MatrixLogDet
import SpaceTimeHWI.Algebra.Quadratic
import SpaceTimeHWI.Analysis.ConvolutionL1
import SpaceTimeHWI.Analysis.ConvolutionL2
import SpaceTimeHWI.Analysis.StandardMollifier
import SpaceTimeHWI.Analysis.WeakConvolution
import SpaceTimeHWI.Analysis.WeakGradientCutoff
import SpaceTimeHWI.Analysis.WeakGradientProduct
import SpaceTimeHWI.Analysis.WeakSquareLocal
import SpaceTimeHWI.Analysis.WeakWeightedSquare
import SpaceTimeHWI.Analysis.WeightedAction
import SpaceTimeHWI.Analysis.WeightedActionConvolution
import SpaceTimeHWI.Probability.Entropy
import SpaceTimeHWI.Probability.EntropyConvergence
import SpaceTimeHWI.Probability.EntropyMoment
import SpaceTimeHWI.Transport.ConvexStressIBP
import SpaceTimeHWI.Transport.CurrentBound
import SpaceTimeHWI.Transport.MapUniqueness
import SpaceTimeHWI.Transport.TotalVariationWasserstein
import SpaceTimeHWI.Transport.TransportJacobian
import MathlibExt.InformationTheory.DonskerVaradhan
import MathlibExt.MeasureTheory.OptimalTransport.Brenier
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian HWI, Gaussian LSI, and Score-Mean Identity

We establish three foundational inequalities for probability densities `h`
relative to the standard Gaussian `κ = stdGaussian (EuclideanSpace ℝ (Fin d))`
whose square root `√h` admits a weak gradient `G ∈ L²(κ)`:

1. `gaussian_hwi`: `klDiv η κ < ⊤` and
   `(klDiv η κ).toReal ≤ W₂(η, κ) * √(4 ∫ ‖G‖² dκ) - (1 / 2) * W₂(η, κ)²`.
2. `gaussian_lsi`: `klDiv η κ < ⊤` and `(klDiv η κ).toReal ≤ 2 ∫ ‖G‖² dκ`.
3. `gaussian_score_mean`: `∫ (2 √h) • G dκ = ∫ v dη`.

The proof of `gaussian_hwi` follows the smooth-perturbation -> smooth-compact
-> compact-weak-gradient (via Gaussian smoothing) -> general finite-second-moment
weak-gradient approximation ladder. No smoothness or unproved LSI/HWI is assumed.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set TopologicalSpace Metric
open MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Transport
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Convolution BoundedContinuousFunction

namespace SpaceTimeHWI.Probability

section GaussianMomentsAndHelpers

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- `exp (-‖v‖² / 4)` is Lebesgue integrable on `V`. -/
private lemma integrable_exp_neg_quarter_norm_sq :
    Integrable (fun v : V => Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
  refine h.re.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [zero_mul, add_zero, RCLike.re_to_complex,
    show (-(1 / 4 : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) = ((-(1 / 4 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_ofReal_re]

/-- Any polynomial norm power multiplied by `stdGaussianPDFReal` is Lebesgue integrable on `V`. -/
theorem integrable_pow_norm_mul_stdGaussianPDFReal (k : ℕ) :
    Integrable (fun v : V => ‖v‖ ^ k * stdGaussianPDFReal v) volume := by
  have hexp_int : Integrable (fun v : V => Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume :=
    integrable_exp_neg_quarter_norm_sq
  let m : ℕ := k + 1
  let c : ℝ := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹
  let C : ℝ := c * (4 : ℝ) ^ m * (m.factorial : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hcont : Continuous (fun v : V => ‖v‖ ^ k * stdGaussianPDFReal v) :=
    (continuous_norm.pow k).mul contDiff_stdGaussianPDFReal.continuous
  refine (hexp_int.const_mul (max C c)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hnn : 0 ≤ ‖v‖ ^ k * stdGaussianPDFReal v :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (stdGaussianPDFReal_nonneg v)
  rw [Real.norm_of_nonneg hnn]
  have hpoly : ‖v‖ ^ (2 * m) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by
    have hexp_tay := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) (by positivity) m
    have hpow : ((1 / 4 : ℝ) * ‖v‖ ^ 2) ^ m = ‖v‖ ^ (2 * m) / (4 : ℝ) ^ m := by
      rw [mul_pow, div_pow, one_pow, ← pow_mul, mul_comm 2 m]
      ring
    rw [hpow] at hexp_tay
    calc
      ‖v‖ ^ (2 * m) = (‖v‖ ^ (2 * m) / (4 : ℝ) ^ m / (m.factorial : ℝ)) * ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
        field_simp
      _ ≤ Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * ((4 : ℝ) ^ m * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_tay (by positivity)
      _ = (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by ring
  by_cases hv1 : ‖v‖ ≤ 1
  · have h1 : ‖v‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hv1
    have h2 : stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    have h3 : Real.exp (-(‖v‖ ^ 2) / 2) ≤ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖v‖])
    calc
      ‖v‖ ^ k * stdGaussianPDFReal v ≤ 1 * (c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) :=
        mul_le_mul h1 (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hc_nn)
          (stdGaussianPDFReal_nonneg v) zero_le_one
      _ = c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := one_mul _
      _ ≤ max C c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [not_le] at hv1
    have hk_le : ‖v‖ ^ k ≤ ‖v‖ ^ (2 * m) :=
      pow_le_pow_right₀ hv1.le (by dsimp [m]; omega)
    have h2 : stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    have hexp_mul : Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * Real.exp (-(‖v‖ ^ 2) / 2) =
        Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ‖v‖ ^ k * stdGaussianPDFReal v ≤ ‖v‖ ^ (2 * m) * (c * Real.exp (-(‖v‖ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_right hk_le (stdGaussianPDFReal_nonneg v)
      _ ≤ ((4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2)) *
          (c * Real.exp (-(‖v‖ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_right hpoly (stdGaussianPDFReal_nonneg v)
      _ = C * (Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2) * Real.exp (-(‖v‖ ^ 2) / 2)) := by
        dsimp [C]; ring
      _ = C * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by rw [hexp_mul]
      _ ≤ max C c * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- The standard Gaussian has finite second moment (`∫⁻ ‖v‖ₑ² dκ < ⊤`). -/
theorem lintegral_eNorm_sq_stdGaussian_lt_top :
    (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂(stdGaussian V)) < ⊤ := by
  have hint : Integrable (fun v : V => ‖v‖ ^ 2) (stdGaussian V) := by
    rw [stdGaussian_eq_withDensity,
      integrable_withDensity_iff_integrable_smul₀' measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).congr (Eventually.of_forall fun v => ?_)
    simp only [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg _), smul_eq_mul, mul_comm]
  have heq : (fun v : V => ‖v‖ₑ ^ (2 : ℝ)) = fun v : V => ENNReal.ofReal (‖v‖ ^ 2) := by
    funext v
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Any polynomial norm power is integrable under `stdGaussian V`. -/
theorem integrable_pow_norm_stdGaussian (k : ℕ) :
    Integrable (fun v : V => ‖v‖ ^ k) (stdGaussian V) := by
  rw [stdGaussian_eq_withDensity,
    integrable_withDensity_iff_integrable_smul₀' measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) k).congr (Eventually.of_forall fun v => ?_)
  simp only [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg _), smul_eq_mul, mul_comm]

private lemma integrable_sq_of_lintegral_lt_top
    {μ : Measure V} [IsFiniteMeasure μ]
    (hμ2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂μ) < ⊤) :
    Integrable (fun v : V => ‖v‖ ^ 2) μ ∧ Integrable (fun v : V => ‖v‖) μ := by
  have hsq : Integrable (fun v : V => ‖v‖ ^ 2) μ := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ v : V, ‖‖v‖ ^ 2‖ₑ ∂μ) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) hμ2
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two]
  have h1 : Integrable (fun v : V => ‖v‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' continuous_norm.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖v‖ - 1)]
  exact ⟨hsq, h1⟩

private lemma stdGaussianPDFReal_pos (v : V) : 0 < stdGaussianPDFReal v := by
  unfold stdGaussianPDFReal
  positivity

private lemma memLp_id_two_of_second_moment {η : Measure V}
    (hη : ∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂η < ⊤) : MemLp id 2 η := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    aestronglyMeasurable_id).2
  simpa using hη

private lemma stdGaussian_ae_eq_volume {β : Type*} {f g : V → β} :
    f =ᵐ[stdGaussian V] g ↔ f =ᵐ[volume] g := by
  have hac1 : stdGaussian V ≪ volume := by
    rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hac2 : volume ≪ stdGaussian V := by
    rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous' measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun v => (ENNReal.ofReal_pos.mpr (stdGaussianPDFReal_pos v)).ne')
  exact ⟨hac2.ae_eq, hac1.ae_eq⟩

private lemma integral_stdGaussian_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) :
    (∫ v : V, f v ∂stdGaussian V) = ∫ v : V, stdGaussianPDFReal v • f v := by
  simpa only [Measure.restrict_univ] using setIntegral_stdGaussian_eq MeasurableSet.univ f

private lemma integrable_stdGaussian_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} :
    Integrable f (stdGaussian V) ↔ Integrable (fun v : V => stdGaussianPDFReal v • f v) volume := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    integrableOn_stdGaussian_iff (ι := Fin d) MeasurableSet.univ (f := f)

/-- Unconditional KL lower semicontinuity along narrow convergence for a target
limit `η = μ.withDensity (ofReal h)`: if `liminf klDiv (νs n) μ < ⊤`, then
`klDiv η μ ≠ ⊤` and `klDiv η μ ≤ liminf klDiv (νs n) μ`. -/
private lemma klDiv_ne_top_and_le_liminf_of_withDensity
    (μ : Measure V) [IsProbabilityMeasure μ]
    {h : V → ℝ} (hh_m : Measurable h) (hh_nn : ∀ᵐ v ∂μ, 0 ≤ h v) (hh_mass : ∫ v, h v ∂μ = 1)
    (νs : ℕ → ProbabilityMeasure V) (η : ProbabilityMeasure V)
    (hη : (η : Measure V) = μ.withDensity (fun v => ENNReal.ofReal (h v)))
    (hconv : Tendsto νs atTop (𝓝 η))
    {B : ℝ} (hB : 0 ≤ B)
    (hlim : liminf (fun n => klDiv (νs n : Measure V) μ) atTop ≤ ENNReal.ofReal B) :
    klDiv (η : Measure V) μ ≠ ⊤ ∧
      klDiv (η : Measure V) μ ≤ liminf (fun n => klDiv (νs n : Measure V) μ) atTop := by
  let r : V → ℝ := fun v => max (h v) 0
  have hr_m : Measurable r := hh_m.max measurable_const
  have hr0 : ∀ v, 0 ≤ r v := fun v => le_max_right _ _
  have hre : r =ᵐ[μ] h := hh_nn.mono fun v hv => max_eq_left hv
  have hη_r : (η : Measure V) = μ.withDensity (fun v => ENNReal.ofReal (r v)) := by
    rw [hη]
    refine withDensity_congr_ae (hre.symm.mono fun v hv => by dsimp only; rw [hv])
  have hr_int : Integrable r μ := (integrable_of_integral_eq_one hh_mass).congr hre.symm
  have hr_int_one : ∫ v, r v ∂μ = 1 := (integral_congr_ae hre).trans hh_mass
  let fM : ℕ → V → ℝ := fun M v =>
    if r v = 0 then -(M : ℝ) else max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v)))
  have hfM_m (M : ℕ) : Measurable (fM M) :=
    Measurable.ite (hr_m (MeasurableSet.singleton 0)) measurable_const
      (measurable_const.max (measurable_const.min hr_m.log))
  have hfM_bdd (M : ℕ) (v : V) : |fM M v| ≤ (M : ℝ) := by
    dsimp only [fM]
    split_ifs with hz
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  let κ : Measure V := (η : Measure V) + μ
  have hfM_bound (M : ℕ) :
      ENNReal.ofReal (∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ)) ≤
        liminf (fun n => klDiv (νs n : Measure V) μ) atTop := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε0 : (0 : ℝ) < (ε : ℝ) := hε
    let δ : ℝ := (ε : ℝ) / (2 * (1 + Real.exp (2 * (M : ℝ))))
    have hδ0 : 0 < δ := by positivity
    have hκ_int : Integrable (fM M) κ :=
      Integrable.of_bound (hfM_m M).aestronglyMeasurable M (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]; exact hfM_bdd M v)
    obtain ⟨G, hG_err, _⟩ := hκ_int.exists_boundedContinuous_integral_sub_le hδ0
    let Gc : V →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun v => max (-(M : ℝ)) (min (M : ℝ) (G v)),
        continuous_const.max (continuous_const.min G.continuous)⟩
      (2 * (M : ℝ)) (fun x y => by
        have hx : |max (-(M : ℝ)) (min (M : ℝ) (G x))| ≤ M := by
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
        have hy : |max (-(M : ℝ)) (min (M : ℝ) (G y))| ≤ M := by
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
        rw [Real.dist_eq]
        calc
          |max (-(M : ℝ)) (min (M : ℝ) (G x)) - max (-(M : ℝ)) (min (M : ℝ) (G y))|
            ≤ |max (-(M : ℝ)) (min (M : ℝ) (G x))| + |max (-(M : ℝ)) (min (M : ℝ) (G y))| :=
              abs_sub _ _
          _ ≤ (M : ℝ) + (M : ℝ) := add_le_add hx hy
          _ = 2 * (M : ℝ) := by ring)
    have hGc_bdd (v : V) : |Gc v| ≤ (M : ℝ) := by
      change |max (-(M : ℝ)) (min (M : ℝ) (G v))| ≤ M
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have hpt_err (v : V) : ‖Gc v - fM M v‖ ≤ ‖G v - fM M v‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      change |max (-(M : ℝ)) (min (M : ℝ) (G v)) - fM M v| ≤ _
      have hminM : -(M : ℝ) ≤ fM M v := (abs_le.mp (hfM_bdd M v)).1
      have hmaxM : fM M v ≤ (M : ℝ) := (abs_le.mp (hfM_bdd M v)).2
      rcases le_total (G v) (-(M : ℝ)) with h1 | h1
      · have h2 : G v ≤ M := h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
        rw [min_eq_right h2, max_eq_left h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total (G v) (M : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M]),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
    have hGc_int_sub : (∫ v, ‖Gc v - fM M v‖ ∂κ) ≤ δ := by
      have hG_err' : (∫ v, ‖G v - fM M v‖ ∂κ) ≤ δ := by simpa only [norm_sub_rev] using hG_err
      exact (integral_mono ((Gc.integrable κ).sub hκ_int).norm ((G.integrable κ).sub hκ_int).norm
        hpt_err).trans hG_err'
    have hGc_err_η : |∫ v, Gc v ∂(η : Measure V) - ∫ v, fM M v ∂(η : Measure V)| ≤ δ := by
      rw [← integral_sub (Gc.integrable _) (hκ_int.mono_measure (Measure.le_add_right le_rfl))]
      calc
        |∫ v, Gc v - fM M v ∂(η : Measure V)|
          ≤ ∫ v, ‖Gc v - fM M v‖ ∂(η : Measure V) := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (fun v => Gc v - fM M v) (μ := (η : Measure V)))
        _ ≤ ∫ v, ‖Gc v - fM M v‖ ∂κ :=
            integral_mono_measure (Measure.le_add_right le_rfl) (Eventually.of_forall fun _ => norm_nonneg _)
              ((Gc.integrable _).sub hκ_int).norm
        _ ≤ δ := hGc_int_sub
    have hGc_err_μ : (∫ v, ‖Gc v - fM M v‖ ∂μ) ≤ δ :=
      (integral_mono_measure (Measure.le_add_left le_rfl) (Eventually.of_forall fun _ => norm_nonneg _)
        ((Gc.integrable _).sub hκ_int).norm).trans hGc_int_sub
    have h_exp_lip (v : V) :
        |Real.exp (Gc v) - Real.exp (fM M v)| ≤ Real.exp (M : ℝ) * ‖Gc v - fM M v‖ := by
      have hconvex : Convex ℝ (Icc (-(M : ℝ)) (M : ℝ)) := convex_Icc _ _
      have hder : ∀ z ∈ Icc (-(M : ℝ)) (M : ℝ), ‖deriv Real.exp z‖ ≤ Real.exp (M : ℝ) := by
        intro z hz
        rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hz.2
      have hmvt := hconvex.norm_image_sub_le_of_norm_deriv_le (fun _ _ => Real.differentiableAt_exp)
        hder (abs_le.mp (hfM_bdd M v)) (abs_le.mp (hGc_bdd v))
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hexp_Gc_int : Integrable (fun v => Real.exp (Gc v)) μ :=
      Integrable.of_bound (Real.continuous_exp.comp Gc.continuous).measurable.aestronglyMeasurable
        (Real.exp M) (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hGc_bdd v)).2)
    have hexp_f_int : Integrable (fun v => Real.exp (fM M v)) μ :=
      Integrable.of_bound ((hfM_m M).exp).aestronglyMeasurable (Real.exp M)
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hfM_bdd M v)).2)
    have hexp_diff : |∫ v, Real.exp (Gc v) ∂μ - ∫ v, Real.exp (fM M v) ∂μ| ≤
        Real.exp M * δ := by
      rw [← integral_sub hexp_Gc_int hexp_f_int]
      have hrhs_int : Integrable (fun v => Real.exp (M : ℝ) * ‖Gc v - fM M v‖) μ :=
        (((Gc.integrable _).sub (hκ_int.mono_measure (Measure.le_add_left le_rfl))).norm).const_mul _
      have hsub_abs : Integrable (fun v => |Real.exp (Gc v) - Real.exp (fM M v)|) μ :=
        (hexp_Gc_int.sub hexp_f_int).norm
      calc
        |∫ v, Real.exp (Gc v) - Real.exp (fM M v) ∂μ|
          ≤ ∫ v, |Real.exp (Gc v) - Real.exp (fM M v)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (fun v => Real.exp (Gc v) - Real.exp (fM M v)) (μ := μ))
        _ ≤ ∫ v, Real.exp (M : ℝ) * ‖Gc v - fM M v‖ ∂μ :=
            integral_mono hsub_abs hrhs_int h_exp_lip
        _ = Real.exp (M : ℝ) * ∫ v, ‖Gc v - fM M v‖ ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (M : ℝ) * δ := mul_le_mul_of_nonneg_left hGc_err_μ (Real.exp_pos _).le
    have hA_low : Real.exp (-(M : ℝ)) ≤ ∫ v, Real.exp (Gc v) ∂μ := by
      rw [← show (∫ _ : V, Real.exp (-(M : ℝ)) ∂μ) = Real.exp (-(M : ℝ)) by simp [integral_const]]
      exact integral_mono (integrable_const _) hexp_Gc_int fun v =>
        Real.exp_le_exp.mpr (abs_le.mp (hGc_bdd v)).1
    have hB_low : Real.exp (-(M : ℝ)) ≤ ∫ v, Real.exp (fM M v) ∂μ := by
      rw [← show (∫ _ : V, Real.exp (-(M : ℝ)) ∂μ) = Real.exp (-(M : ℝ)) by simp [integral_const]]
      exact integral_mono (integrable_const _) hexp_f_int fun v =>
        Real.exp_le_exp.mpr (abs_le.mp (hfM_bdd M v)).1
    have hlog_err : |Real.log (∫ v, Real.exp (Gc v) ∂μ) - Real.log (∫ v, Real.exp (fM M v) ∂μ)| ≤
        Real.exp (2 * (M : ℝ)) * δ := by
      have hconv_Ici : Convex ℝ (Ici (Real.exp (-(M : ℝ)))) := convex_Ici _
      have hder : ∀ z ∈ Ici (Real.exp (-(M : ℝ))), ‖deriv Real.log z‖ ≤ Real.exp (M : ℝ) := by
        intro z hz
        have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz
        rw [Real.deriv_log, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_eq_one_div, div_le_iff₀ hzpos]
        have h1 : 1 = Real.exp (-(M : ℝ)) * Real.exp (M : ℝ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [h1, mul_comm (Real.exp (M : ℝ)) z]
        exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      have hmvt := hconv_Ici.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => Real.differentiableAt_log (lt_of_lt_of_le (Real.exp_pos _) hz).ne')
        hder hB_low hA_low
      calc
        |Real.log (∫ v, Real.exp (Gc v) ∂μ) - Real.log (∫ v, Real.exp (fM M v) ∂μ)|
          ≤ Real.exp (M : ℝ) * |∫ v, Real.exp (Gc v) ∂μ - ∫ v, Real.exp (fM M v) ∂μ| := by
            simpa only [Real.norm_eq_abs] using hmvt
        _ ≤ Real.exp (M : ℝ) * (Real.exp (M : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left hexp_diff (Real.exp_pos _).le
        _ = Real.exp (2 * (M : ℝ)) * δ := by rw [← mul_assoc, ← Real.exp_add, two_mul]
    have hdiff_total :
        (∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ)) ≤
          (∫ v, Gc v ∂(η : Measure V) - Real.log (∫ v, Real.exp (Gc v) ∂μ)) + (ε : ℝ) := by
      have h1 : ∫ v, fM M v ∂(η : Measure V) - ∫ v, Gc v ∂(η : Measure V) ≤ δ := by
        linarith [(abs_le.mp hGc_err_η).1, (abs_le.mp hGc_err_η).2]
      have h2 : Real.log (∫ v, Real.exp (Gc v) ∂μ) - Real.log (∫ v, Real.exp (fM M v) ∂μ) ≤
          Real.exp (2 * (M : ℝ)) * δ := (abs_le.mp hlog_err).2
      have hsum : (1 + Real.exp (2 * (M : ℝ))) * δ ≤ (ε : ℝ) := by
        dsimp only [δ]
        have hp : 0 < 1 + Real.exp (2 * (M : ℝ)) := by positivity
        nlinarith [mul_div_cancel₀ (ε : ℝ) (show 2 * (1 + Real.exp (2 * (M : ℝ))) ≠ 0 by positivity)]
      linarith
    have hGc_lim :
        Tendsto (fun n => ENNReal.ofReal (∫ v, Gc v ∂(νs n : Measure V) -
            Real.log (∫ v, Real.exp (Gc v) ∂μ)))
          atTop (𝓝 (ENNReal.ofReal (∫ v, Gc v ∂(η : Measure V) -
            Real.log (∫ v, Real.exp (Gc v) ∂μ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) Gc).sub tendsto_const_nhds)
    have hdv (n : ℕ) :
        ENNReal.ofReal (∫ v, Gc v ∂(νs n : Measure V) - Real.log (∫ v, Real.exp (Gc v) ∂μ)) ≤
          klDiv (νs n : Measure V) μ :=
      MathlibExt.InformationTheory.DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv
        Gc.continuous.measurable hGc_bdd
    have hliminf_Gc :
        ENNReal.ofReal (∫ v, Gc v ∂(η : Measure V) - Real.log (∫ v, Real.exp (Gc v) ∂μ)) ≤
          liminf (fun n => klDiv (νs n : Measure V) μ) atTop :=
      hGc_lim.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall hdv)
    calc
      ENNReal.ofReal (∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ))
        ≤ ENNReal.ofReal ((∫ v, Gc v ∂(η : Measure V) -
            Real.log (∫ v, Real.exp (Gc v) ∂μ)) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hdiff_total
      _ ≤ ENNReal.ofReal (∫ v, Gc v ∂(η : Measure V) - Real.log (∫ v, Real.exp (Gc v) ∂μ)) +
            ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => klDiv (νs n : Measure V) μ) atTop + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hliminf_Gc le_rfl
  -- Now prove `r * max 0 (log r)` has finite `lintegral`, hence `klDiv η μ ≠ ⊤`
  have hη_eq_r (M : ℕ) :
      ∫ v, fM M v ∂(η : Measure V) = ∫ v, r v * fM M v ∂μ := by
    rw [hη_r, integral_withDensity_eq_integral_toReal_smul₀ hr_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hr0 _), smul_eq_mul]
  let posPart : ℕ → V → ℝ := fun M v => max 0 (r v * fM M v)
  let negPart : ℕ → V → ℝ := fun M v => max 0 (-(r v * fM M v))
  have hpos_m (M : ℕ) : Measurable (posPart M) :=
    measurable_const.max (hr_m.mul (hfM_m M))
  have hneg_m (M : ℕ) : Measurable (negPart M) :=
    measurable_const.max ((hr_m.mul (hfM_m M)).neg)
  have hneg_bd (M : ℕ) (v : V) : negPart M v ≤ 1 := by
    dsimp only [negPart, fM]
    refine max_le zero_le_one ?_
    by_cases hz : r v = 0
    · simp [hz]
    · have hrpos : 0 < r v := lt_of_le_of_ne (hr0 v) (Ne.symm hz)
      simp only [hz, ↓reduceIte]
      by_cases hr1 : 1 ≤ r v
      · have hlog0 : 0 ≤ Real.log (r v) := Real.log_nonneg hr1
        have hmin0 : 0 ≤ min (M : ℝ) (Real.log (r v)) := le_min (Nat.cast_nonneg _) hlog0
        have hmax0 : 0 ≤ max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v))) := le_max_of_le_right hmin0
        exact (neg_nonpos.mpr (mul_nonneg hrpos.le hmax0)).trans zero_le_one
      · rw [not_le] at hr1
        have hlog_le : Real.log (r v) ≤ max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v))) :=
          le_max_of_le_right (le_min (Real.log_nonpos hrpos.le hr1.le |>.trans (Nat.cast_nonneg _)) le_rfl)
        have hmul : -(r v * max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v)))) ≤ -(r v * Real.log (r v)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hlog_le hrpos.le)
        have hinv : Real.log (r v)⁻¹ ≤ (r v)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
        rw [Real.log_inv] at hinv
        have hbound1 : -(r v * Real.log (r v)) ≤ 1 - r v := by
          have := mul_le_mul_of_nonneg_left hinv hrpos.le
          rw [mul_sub, mul_inv_cancel₀ hrpos.ne', mul_one, mul_neg] at this
          exact this
        linarith [hrpos]
  have hpos_int (M : ℕ) : Integrable (posPart M) μ :=
    (hr_int.const_mul (M : ℝ)).mono' (hpos_m M).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        refine max_le (mul_nonneg (Nat.cast_nonneg _) (hr0 v)) ?_
        have h1 : |r v * fM M v| = r v * |fM M v| := by rw [abs_mul, abs_of_nonneg (hr0 v)]
        exact (le_abs_self _).trans (by
          rw [h1]
          exact (mul_le_mul_of_nonneg_left (hfM_bdd M v) (hr0 v)).trans_eq (mul_comm _ _)))
  have hneg_int (M : ℕ) : Integrable (negPart M) μ :=
    Integrable.of_bound (hneg_m M).aestronglyMeasurable 1 (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact hneg_bd M v)
  have hexp_int_le (M : ℕ) : ∫ v, Real.exp (fM M v) ∂μ ≤ 2 := by
    have hpt (v : V) : Real.exp (fM M v) ≤ 1 + r v := by
      dsimp only [fM]
      split_ifs with hz
      · exact (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])).trans (by linarith [hr0 v])
      · have hrpos : 0 < r v := lt_of_le_of_ne (hr0 v) (Ne.symm hz)
        by_cases hr1 : r v ≤ 1
        · have hmax : max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v))) ≤ 0 :=
            max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_of_right_le (Real.log_nonpos (hr0 v) hr1))
          exact (Real.exp_le_one_iff.mpr hmax).trans (by linarith [hr0 v])
        · rw [not_le] at hr1
          have hmax : max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v))) ≤ Real.log (r v) :=
            max_le (by linarith [Nat.cast_nonneg (α := ℝ) M, Real.log_pos hr1]) (min_le_right _ _)
          exact (Real.exp_le_exp.mpr hmax).trans (by rw [Real.exp_log hrpos]; linarith)
    have hexp_i : Integrable (fun v => Real.exp (fM M v)) μ :=
      Integrable.of_bound ((hfM_m M).exp).aestronglyMeasurable (Real.exp M)
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hfM_bdd M v)).2)
    refine (integral_mono hexp_i ((integrable_const 1).add hr_int) hpt).trans_eq ?_
    rw [show (fun x : V => (1 : ℝ)) + r = fun x => 1 + r x from rfl]
    change (∫ x : V, (1 + r x) ∂μ) = 2
    rw [integral_add (integrable_const 1) hr_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hr_int_one]
    norm_num
  have hlog_exp_le (M : ℕ) : Real.log (∫ v, Real.exp (fM M v) ∂μ) ≤ Real.log 2 := by
    refine Real.log_le_log ?_ (hexp_int_le M)
    have hbot : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
    have hlow : Real.exp (-(M : ℝ)) ≤ ∫ v, Real.exp (fM M v) ∂μ := by
      rw [← show (∫ _ : V, Real.exp (-(M : ℝ)) ∂μ) = Real.exp (-(M : ℝ)) by simp [integral_const]]
      exact integral_mono (integrable_const _) (Integrable.of_bound ((hfM_m M).exp).aestronglyMeasurable
        (Real.exp M) (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hfM_bdd M v)).2))
        (fun v => Real.exp_le_exp.mpr (abs_le.mp (hfM_bdd M v)).1)
    exact hbot.trans_le hlow
  have hpos_bound (M : ℕ) : ∫ v, posPart M v ∂μ ≤ B + 1 + Real.log 2 := by
    have hle_B : ENNReal.ofReal (∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ)) ≤
        ENNReal.ofReal B := (hfM_bound M).trans hlim
    have hreal : ∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ) ≤ B := by
      rcases le_total (∫ v, fM M v ∂(η : Measure V) - Real.log (∫ v, Real.exp (fM M v) ∂μ)) 0 with hn | hp
      · exact hn.trans hB
      · exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle_B
    have hsplit : ∫ v, r v * fM M v ∂μ = (∫ v, posPart M v ∂μ) - ∫ v, negPart M v ∂μ := by
      have hsub : (fun v => r v * fM M v) = fun v => posPart M v - negPart M v := by
        funext v
        dsimp only [posPart, negPart]
        rcases le_total 0 (r v * fM M v) with h0 | h0
        · rw [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0), sub_zero]
        · rw [max_eq_left h0, max_eq_right (neg_nonneg.mpr h0), zero_sub, neg_neg]
      rw [hsub, integral_sub (hpos_int M) (hneg_int M)]
    have hneg_int_le : ∫ v, negPart M v ∂μ ≤ 1 := by
      calc
        ∫ v, negPart M v ∂μ ≤ ∫ _ : V, (1 : ℝ) ∂μ :=
          integral_mono (hneg_int M) (integrable_const 1) (hneg_bd M)
        _ = 1 := by simp [integral_const]
    linarith [hη_eq_r M, hsplit, hneg_int_le, hlog_exp_le M]
  have hpos_mono : Monotone (fun M v => ENNReal.ofReal (posPart M v)) := by
    intro M N hMN v
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [posPart, fM]
    split_ifs with hz
    · simp [hz]
    · have hrpos : 0 < r v := lt_of_le_of_ne (hr0 v) (Ne.symm hz)
      by_cases hr1 : 1 ≤ r v
      · have hM0 : -(M : ℝ) ≤ min (M : ℝ) (Real.log (r v)) :=
          (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (le_min (Nat.cast_nonneg _) (Real.log_nonneg hr1))
        have hN0 : -(N : ℝ) ≤ min (N : ℝ) (Real.log (r v)) :=
          (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (le_min (Nat.cast_nonneg _) (Real.log_nonneg hr1))
        rw [max_eq_right hM0, max_eq_right hN0]
        exact max_le (le_max_left _ _) (le_max_of_le_right (mul_le_mul_of_nonneg_left
          (min_le_min (Nat.cast_le.mpr hMN) le_rfl) hrpos.le))
      · rw [not_le] at hr1
        have hlog0 : Real.log (r v) ≤ 0 := Real.log_nonpos (hr0 v) hr1.le
        have hM_le : max (-(M : ℝ)) (min (M : ℝ) (Real.log (r v))) ≤ 0 :=
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_of_right_le hlog0)
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hrpos.le hM_le)]
        exact le_max_left _ _
  have hsup_le : (∫⁻ v, ⨆ M, ENNReal.ofReal (posPart M v) ∂μ) ≤ ENNReal.ofReal (B + 1 + Real.log 2) := by
    rw [lintegral_iSup (fun M => (hpos_m M).ennreal_ofReal) hpos_mono]
    refine iSup_le fun M => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hpos_int M) (Eventually.of_forall fun _ => le_max_left _ _)]
    exact ENNReal.ofReal_le_ofReal (hpos_bound M)
  have hlog_pos_int : Integrable (fun v => max 0 (r v * Real.log (r v))) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (measurable_const.max (hr_m.mul hr_m.log)).aestronglyMeasurable
      (Eventually.of_forall fun _ => le_max_left _ _)).mp ?_
    have hpt_sup : ∀ v : V, ENNReal.ofReal (max 0 (r v * Real.log (r v))) ≤
        ⨆ M, ENNReal.ofReal (posPart M v) := by
      intro v
      by_cases hgt : 1 ≤ r v
      · obtain ⟨N, hN⟩ := exists_nat_ge (Real.log (r v))
        have hrpos : 0 < r v := zero_lt_one.trans_le hgt
        have hfN : fM N v = Real.log (r v) := by
          dsimp only [fM]
          simp only [hrpos.ne', ite_false, min_eq_right hN,
            max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Real.log_nonneg hgt))]
        refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
        change max 0 (r v * Real.log (r v)) ≤ max 0 (r v * fM N v)
        rw [hfN]
      · rw [not_le] at hgt
        have hle0 : r v * Real.log (r v) ≤ 0 := by
          by_cases hz : r v = 0
          · simp [hz]
          · exact mul_nonpos_of_nonneg_of_nonpos (hr0 v)
              (Real.log_nonpos (hr0 v) hgt.le)
        rw [max_eq_left hle0, ENNReal.ofReal_zero]
        exact bot_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono hpt_sup).trans hsup_le)
  have hlog_neg_bd : ∀ v : V, max 0 (-(r v * Real.log (r v))) ≤ 1 := by
    intro v
    refine max_le zero_le_one ?_
    by_cases hz : r v = 0
    · simp [hz]
    · have hrpos : 0 < r v := lt_of_le_of_ne (hr0 v) (Ne.symm hz)
      by_cases hgt : 1 ≤ r v
      · exact (neg_nonpos.mpr (mul_nonneg hrpos.le (Real.log_nonneg hgt))).trans zero_le_one
      · rw [not_le] at hgt
        have hinv : Real.log (r v)⁻¹ ≤ (r v)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
        rw [Real.log_inv] at hinv
        have h1 := mul_le_mul_of_nonneg_left hinv hrpos.le
        rw [mul_sub, mul_inv_cancel₀ hrpos.ne', mul_one, mul_neg] at h1
        linarith
  have hlog_neg_int : Integrable (fun v => max 0 (-(r v * Real.log (r v)))) μ :=
    Integrable.of_bound (measurable_const.max (hr_m.mul hr_m.log).neg).aestronglyMeasurable 1
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]; exact hlog_neg_bd v)
  have hrlog_int : Integrable (fun v => r v * Real.log (r v)) μ := by
    have hsub : (fun v => r v * Real.log (r v)) =
        fun v => max 0 (r v * Real.log (r v)) - max 0 (-(r v * Real.log (r v))) := by
      funext v
      rcases le_total 0 (r v * Real.log (r v)) with h0 | h0
      · rw [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_left h0, max_eq_right (neg_nonneg.mpr h0), zero_sub, neg_neg]
    rw [hsub]
    exact hlog_pos_int.sub hlog_neg_int
  have hhlog_int : Integrable (fun v => h v * Real.log (h v)) μ :=
    hrlog_int.congr (hre.mono fun v hv => by dsimp only; rw [hv])
  have hfin : klDiv (η : Measure V) μ ≠ ⊤ := by
    rw [hη]
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable hh_m.aemeasurable hh_nn hh_mass).mpr hhlog_int
  exact ⟨hfin, le_liminf_klDiv_of_narrow_tendsto μ νs η hconv hfin⟩

end GaussianMomentsAndHelpers

section SmoothPerturbationGaussianHWI

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma divMat_diag_smul_stdGaussian {h f : V → ℝ} {δ : ℝ}
    (hf : ContDiff ℝ 1 f) (hh : ∀ v, h v = δ + f v) (v : V) :
    -divMat (fun y => (h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) v =
      stdGaussianPDFReal v • (h v • v - gradient f v) := by
  ext i
  have hf_diff : DifferentiableAt ℝ f v := hf.differentiable one_ne_zero v
  have hg_diff : DifferentiableAt ℝ (stdGaussianPDFReal (ι := Fin d)) v :=
    (contDiff_stdGaussianPDFReal.of_le (by simp)).differentiable one_ne_zero v
  have h_eq : (fun y : V => h y * stdGaussianPDFReal y) =
      fun y => (δ + f y) * stdGaussianPDFReal y := funext fun y => by rw [hh y]
  have hfd_h : HasFDerivAt h (fderiv ℝ f v) v := by
    have hfd1 : HasFDerivAt (fun y : V => δ + f y) (0 + fderiv ℝ f v) v :=
      (hasFDerivAt_const δ v).add hf_diff.hasFDerivAt
    rw [zero_add] at hfd1
    change HasFDerivAt h (fderiv ℝ f v) v
    rw [show h = fun y => δ + f y from funext hh]
    exact hfd1
  have hfd_prod : HasFDerivAt (fun y : V => h y * stdGaussianPDFReal y)
      (h v • fderiv ℝ stdGaussianPDFReal v + stdGaussianPDFReal v • fderiv ℝ f v) v :=
    hfd_h.mul hg_diff.hasFDerivAt
  have hsum : (∑ j : Fin d, fderiv ℝ (fun y : V =>
      ((h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) v
        (EuclideanSpace.single j (1 : ℝ))) =
      fderiv ℝ (fun y : V => h y * stdGaussianPDFReal y) v (EuclideanSpace.single i (1 : ℝ)) := by
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y : V => ((h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) v
          (EuclideanSpace.single j (1 : ℝ)) =
        if j = i then fderiv ℝ (fun y : V => h y * stdGaussianPDFReal y) v (EuclideanSpace.single i (1 : ℝ))
        else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [ite_true]
        have h1 : (fun y : V => ((h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) j j) =
            fun y => h y * stdGaussianPDFReal y := funext fun y => by simp [Matrix.smul_apply]
        rw [h1]
      · have hzero : (fun y : V => ((h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) =
            fun _ => 0 := by
          funext y; simp [Matrix.smul_apply, Ne.symm hji]
        rw [hzero]; simp [hji]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hv_i : ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = v i := by
    rw [EuclideanSpace.inner_single_right, one_mul]; rfl
  have hgrad_i : gradient f v i = fderiv ℝ f v (EuclideanSpace.single i (1 : ℝ)) := by
    rw [gradient]
    have h1 : ⟪EuclideanSpace.single i (1 : ℝ), (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f v)⟫ =
        ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f v)) i := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [← h1, real_inner_comm]
    simp only [InnerProductSpace.toDual_symm_apply]
  change -(divMat (fun y => (h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) v) i =
    stdGaussianPDFReal v * (h v * v i - gradient f v i)
  rw [show divMat (fun y => (h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) v i =
    ∑ j : Fin d, fderiv ℝ (fun y : V =>
      ((h y * stdGaussianPDFReal y) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) v
        (EuclideanSpace.single j (1 : ℝ)) from rfl, hsum, hfd_prod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_stdGaussianPDFReal_apply]
  rw [hv_i, ← hgrad_i]
  ring

/-- **Stage 1 (`gaussian_hwi_smooth_perturbation`)**: Gaussian HWI inequality for a
smooth compact positive perturbation `h = δ + f` (`δ > 0`, `f ≥ 0`, `supp f` compact). -/
theorem gaussian_hwi_smooth_perturbation
    {δ : ℝ} (hδ : 0 < δ) {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ v : V, 0 ≤ f v)
    {R : ℝ} (hsupp : ∀ v : V, R < ‖v‖ → f v = 0)
    (hmass : (∫ v : V, (δ + f v) ∂stdGaussian V) = 1) :
    let κ : Measure V := stdGaussian V
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    let h : V → ℝ := fun v => δ + f v
    let η_meas : Measure V := κ.withDensity (fun v => ENNReal.ofReal (h v))
    let η : ProbabilityMeasure V := ⟨η_meas, isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall fun v => by linarith [hf0 v]) hmass⟩
    klDiv η_meas κ ≠ ⊤ ∧
      (klDiv η_meas κ).toReal ≤
        (wasserstein 2 η κ_pm).toReal * Real.sqrt (∫ v : V, ‖gradient f v‖ ^ 2 / h v ∂κ) -
          (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2 := by
  intro κ κ_pm h η_meas η
  have : IsProbabilityMeasure η_meas := η.prop
  have hnn : ∀ v : V, 0 ≤ h v := fun v => (lt_of_lt_of_le hδ (by linarith [hf0 v])).le
  have hge_δ : ∀ v : V, δ ≤ h v := fun v => by dsimp [h]; linarith [hf0 v]
  have hf_cd1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hgradf_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hf_bdd : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ v : V, f v ≤ M_f := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V) (max R 0)).bddAbove_image hf.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : ‖v‖ ≤ max R 0
    · exact (hM₀ ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩).trans (le_max_left _ _)
    · rw [not_le] at hv
      rw [hsupp v (lt_of_le_of_lt (le_max_left R 0) hv)]
      exact le_max_right _ _
  obtain ⟨M_f, hMf0, hf_le⟩ := hf_bdd
  have hgradf_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ v : V, ‖gradient f v‖ ≤ M_g := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V) (max R 1)).bddAbove_image
      hgradf_cont.norm.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : ‖v‖ ≤ max R 1
    · exact (hM₀ ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩).trans (le_max_left _ _)
    · rw [not_le] at hv
      have hev : f =ᶠ[𝓝 v] 0 := by
        refine Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds
          (show v ∈ (closedBall (0 : V) R)ᶜ from by
            simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
            exact lt_of_le_of_lt (le_max_left R 1) hv)) fun y hy => ?_
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
        exact hsupp y hy
      have hfd0 : fderiv ℝ f v = 0 := by rw [hev.fderiv_eq]; simp
      simp only [gradient, hfd0, map_zero, norm_zero]
      exact le_max_right _ _
  obtain ⟨M_g, hMg0, hgradf_le⟩ := hgradf_bdd
  have hh_le : ∀ v : V, h v ≤ δ + M_f := fun v => by dsimp [h]; linarith [hf_le v]
  have hh_cont : Continuous h := continuous_const.add hf.continuous
  have hh_meas : Measurable h := hh_cont.measurable
  have hη_kl_ne_top : klDiv η_meas κ ≠ ⊤ := by
    refine (klDiv_withDensity_ofReal_ne_top_iff_integrable hh_meas.aemeasurable
      (Eventually.of_forall hnn) hmass).mpr ?_
    have hlog_bd : ∀ v : V, |h v * Real.log (h v)| ≤
        (δ + M_f) * max |Real.log δ| |Real.log (δ + M_f)| := fun v => by
      have hp : 0 < h v := lt_of_lt_of_le hδ (hge_δ v)
      have hlog1 : Real.log δ ≤ Real.log (h v) := Real.log_le_log hδ (hge_δ v)
      have hlog2 : Real.log (h v) ≤ Real.log (δ + M_f) := Real.log_le_log hp (hh_le v)
      have hlog_abs : |Real.log (h v)| ≤ max |Real.log δ| |Real.log (δ + M_f)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
          hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [abs_mul, abs_of_nonneg (hnn v)]
      exact mul_le_mul (hh_le v) hlog_abs (abs_nonneg _) (by positivity)
    exact Integrable.of_bound (hh_meas.mul hh_meas.log).aestronglyMeasurable _
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hlog_bd v)
  have hκ2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ) < ⊤ := lintegral_eNorm_sq_stdGaussian_lt_top
  have hη2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂η_meas) < ⊤ := by
    have hle : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ.withDensity (fun v => ENNReal.ofReal (h v))) ≤
        ENNReal.ofReal (δ + M_f) * ∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hh_meas.ennreal_ofReal.aemeasurable
          (measurable_eNorm.pow_const _).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hh_le v)) le_rfl
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ2)
  have hη_eq_vol : η_meas = volume.withDensity (fun v => ENNReal.ofReal (h v * stdGaussianPDFReal v)) := by
    dsimp only [η_meas, κ]
    rw [stdGaussian_eq_withDensity, ← withDensity_mul _ measurable_stdGaussianPDFReal.ennreal_ofReal
      hh_meas.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun v => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg v), mul_comm]
  have hη_ac_vol : η_meas ≪ volume := by
    rw [hη_eq_vol]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac_η : volume ≪ η_meas := by
    rw [hη_eq_vol]
    exact withDensity_absolutelyContinuous'
      (hh_meas.mul measurable_stdGaussianPDFReal).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun v => (ENNReal.ofReal_pos.mpr
        (mul_pos (lt_of_lt_of_le hδ (hge_δ v)) (stdGaussianPDFReal_pos v))).ne')
  -- Apply Brenier from `η` to `κ_pm`
  obtain ⟨T, hT_meas, hT_push, hT_opt, _⟩ :=
    exists_optimal_map_ae_unique η κ_pm hη2 hκ2 hη_ac_vol
  obtain ⟨T_b, hTb_meas, πT, hπ_eq, hπ_cpl, hπ_cost, _, U_dom, ψ, hU_open, hU_conv, hU_null,
      _, hψ_grad⟩ :=
    MathlibExt.MeasureTheory.BrenierWanted.brenier η κ_pm hη2 hκ2 hη_ac_vol
  have hTb_pair : Measurable (fun v : V => (v, T_b v)) := measurable_id.prodMk hTb_meas
  have hTb_push : η_meas.map T_b = κ := by
    have hh := hπ_cpl.2.symm
    change ((πT : Measure (V × V)).map Prod.snd) = κ at hh
    rwa [hπ_eq, Measure.map_map measurable_snd hTb_pair] at hh
  have hTb_opt : (∫⁻ v : V, edist v (T_b v) ^ (2 : ℝ) ∂η_meas) = transportCost 2 η κ_pm := by
    have hmc : Measurable (fun z : V × V => edist z.1 z.2 ^ (2 : ℝ)) := measurable_edist.pow_const 2
    have hη_eq : (η : Measure V) = η_meas := rfl
    rw [← hη_eq]
    simpa only [hπ_eq, lintegral_map hmc hTb_pair] using hπ_cost
  obtain ⟨_, _, _, _, huniq⟩ := exists_optimal_map_ae_unique η κ_pm hη2 hκ2 hη_ac_vol
  have hT_push' : η_meas.map T = κ := hT_push
  have hT_opt' : (∫⁻ v : V, edist v (T v) ^ (2 : ℝ) ∂η_meas) = transportCost 2 η κ_pm := hT_opt
  have hT_ae_Tb : T =ᵐ[η_meas] T_b :=
    (huniq T hT_meas hT_push' hT_opt').trans (huniq T_b hTb_meas hTb_push hTb_opt).symm
  have hU_dom_univ : U_dom = univ :=
    convex_open_eq_univ_of_volume_compl_eq_zero hU_open hU_conv (hvol_ac_η hU_null)
  have hψ_univ : ConvexOn ℝ univ ψ := by rwa [← hU_dom_univ]
  have hT_ae_grad_η : T =ᵐ[η_meas] gradient ψ := by
    filter_upwards [hT_ae_Tb, hψ_grad] with v hv1 hv2
    rw [hv1, hv2.gradient]
  have hT_ae_grad_vol : T =ᵐ[volume] gradient ψ := hvol_ac_η.ae_eq hT_ae_grad_η
  -- Moment integrability
  obtain ⟨hv_sq_int, hv_1_int⟩ := integrable_sq_of_lintegral_lt_top hη2
  obtain ⟨hκ_sq_int, hκ_1_int⟩ := integrable_sq_of_lintegral_lt_top hκ2
  have hT_sq_int : Integrable (fun v : V => ‖T v‖ ^ 2) η_meas :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hT_push'])
  have hT_1_int : Integrable (fun v : V => ‖T v‖) η_meas :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hT_push'])
  have hvT_prod_int : Integrable (fun v : V => ‖v‖ * ‖T v‖) η_meas := by
    refine ((hv_sq_int.add hT_sq_int).div_const 2).mono'
      (continuous_norm.aestronglyMeasurable.mul hT_meas.norm.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.div_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖v‖ - ‖T v‖)]
  have hdiff_sq_int : Integrable (fun v : V => ‖v - T v‖ ^ 2) η_meas := by
    refine ((hv_sq_int.add hT_sq_int).const_mul 2).mono'
      ((measurable_id.sub hT_meas).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖v - T v‖ ≤ ‖v‖ + ‖T v‖ := norm_sub_le v (T v)
    nlinarith [sq_nonneg (‖v‖ - ‖T v‖), sq_le_sq' (by linarith [norm_nonneg (v - T v), norm_nonneg v, norm_nonneg (T v)]) htri]
  have hdiff_1_int : Integrable (fun v : V => ‖v - T v‖) η_meas :=
    (hv_1_int.add hT_1_int).mono' (measurable_id.sub hT_meas).norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  -- Transport cost real value
  have hcost_real : (transportCost 2 η κ_pm).toReal = ∫ v : V, ‖v - T v‖ ^ 2 ∂η_meas := by
    rw [← hT_opt']
    have hcongr : (∫⁻ v : V, edist v (T v) ^ (2 : ℝ) ∂η_meas) =
        ∫⁻ v : V, ENNReal.ofReal (‖v - T v‖ ^ 2) ∂η_meas := by
      refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdiff_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)
  have hW_sq_eq : (wasserstein 2 η κ_pm).toReal ^ 2 = (transportCost 2 η κ_pm).toReal := by
    rw [wasserstein, ← ENNReal.toReal_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  -- Transfer helpers between `η_meas`, `κ`, and `volume`
  have hρ_meas : Measurable (fun v : V => h v * stdGaussianPDFReal v) :=
    hh_meas.mul measurable_stdGaussianPDFReal
  have hρ_nn : ∀ v : V, 0 ≤ h v * stdGaussianPDFReal v := fun v =>
    mul_nonneg (hnn v) (stdGaussianPDFReal_nonneg v)
  have hvol_of_η : ∀ {φ : V → ℝ}, Integrable φ η_meas →
      Integrable (fun v : V => (h v * stdGaussianPDFReal v) * φ v) volume ∧
      ∫ v : V, (h v * stdGaussianPDFReal v) * φ v ∂volume = ∫ v : V, φ v ∂η_meas := by
    intro φ hφ
    have hφ' : Integrable φ (volume.withDensity (fun v => ENNReal.ofReal (h v * stdGaussianPDFReal v))) := by
      simpa only [← hη_eq_vol] using hφ
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hφ'
    have hi : Integrable (fun v : V => (h v * stdGaussianPDFReal v) * φ v) volume :=
      hφ'.congr (Eventually.of_forall fun v => by
        dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn v), smul_eq_mul])
    have heq : ∫ v : V, φ v ∂η_meas = ∫ v : V, (h v * stdGaussianPDFReal v) * φ v ∂volume := by
      rw [hη_eq_vol, integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun v => by
        dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn v), smul_eq_mul])
    exact ⟨hi, heq.symm⟩
  have hη_of_vol : ∀ {φ : V → ℝ}, Integrable (fun v : V => (h v * stdGaussianPDFReal v) * φ v) volume →
      Integrable φ η_meas ∧
      ∫ v : V, φ v ∂η_meas = ∫ v : V, (h v * stdGaussianPDFReal v) * φ v ∂volume := by
    intro φ hφ
    have hi : Integrable φ η_meas := by
      rw [hη_eq_vol, integrable_withDensity_iff_integrable_smul₀' hρ_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hφ.congr (Eventually.of_forall fun v => by
        dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn v), smul_eq_mul])
    exact ⟨hi, (hvol_of_η hi).2.symm⟩
  have hvol_of_κ : ∀ {φ : V → ℝ}, Integrable φ κ →
      Integrable (fun v : V => stdGaussianPDFReal v * φ v) volume ∧
      ∫ v : V, stdGaussianPDFReal v * φ v ∂volume = ∫ v : V, φ v ∂κ := by
    intro φ hφ
    exact ⟨integrable_stdGaussian_iff.mp hφ, (integral_stdGaussian_eq φ).symm⟩
  have hκ_of_η : ∀ {φ : V → ℝ}, Integrable φ η_meas → Integrable φ κ := by
    intro φ hφ
    have hi : Integrable (fun v : V => stdGaussianPDFReal v * φ v) volume := by
      refine ((hvol_of_η hφ.norm).1.const_mul δ⁻¹).mono'
        (measurable_stdGaussianPDFReal.aestronglyMeasurable.mul
          (hφ.aestronglyMeasurable.mono_ac hvol_ac_η))
        (Eventually.of_forall fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (stdGaussianPDFReal_nonneg v), Real.norm_eq_abs]
      calc
        stdGaussianPDFReal v * |φ v| = δ⁻¹ * (δ * stdGaussianPDFReal v * |φ v|) := by
          field_simp [hδ.ne']
        _ ≤ δ⁻¹ * ((h v * stdGaussianPDFReal v) * ‖φ v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hge_δ v) (stdGaussianPDFReal_nonneg v)) (abs_nonneg _)
    exact integrable_stdGaussian_iff.mpr (hi.congr (Eventually.of_forall fun v => by
      dsimp only; rw [smul_eq_mul]))
  -- Convex stress IBP for `M v = (h v * stdGaussianPDFReal v) • 1`
  let M : V → Matrix (Fin d) (Fin d) ℝ := fun v =>
    (h v * stdGaussianPDFReal v) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j) := by
    intro i j
    have hprod : ContDiff ℝ 1 (fun y : V => h y * stdGaussianPDFReal y) :=
      (contDiff_const.add hf_cd1).mul (contDiff_stdGaussianPDFReal.of_le (by simp))
    by_cases hij : i = j
    · have h1 : (fun y : V => M y i j) = fun y => h y * stdGaussianPDFReal y :=
        funext fun y => by simp [M, Matrix.smul_apply, hij]
      rw [h1]; exact hprod
    · have h0 : (fun y : V => M y i j) = fun _ => 0 :=
        funext fun y => by simp [M, Matrix.smul_apply, hij]
      rw [h0]; exact contDiff_const
  have hM_psd : ∀ v : V, (M v).PosSemidef := fun v => by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨Matrix.PosSemidef.one.isHermitian.smul (IsSelfAdjoint.all _), fun x => ?_⟩
    simpa [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_nonneg (hρ_nn v) (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg x)
  have hdiv_eq : ∀ v : V, -divMat M v = stdGaussianPDFReal v • (h v • v - gradient f v) :=
    fun v => divMat_diag_smul_stdGaussian hf_cd1 (fun y => rfl) v
  have hdiv_bd : ∀ v : V, ‖divMat M v‖ ≤ stdGaussianPDFReal v * ((δ + M_f) * ‖v‖ + M_g) := by
    intro v
    rw [← norm_neg, hdiv_eq v, norm_smul, Real.norm_of_nonneg (stdGaussianPDFReal_nonneg v)]
    refine mul_le_mul_of_nonneg_left ?_ (stdGaussianPDFReal_nonneg v)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hgradf_le v))
    rw [norm_smul, Real.norm_of_nonneg (hnn v)]
    exact mul_le_mul_of_nonneg_right (hh_le v) (norm_nonneg v)
  have hdiv_meas : Measurable (divMat M) := by
    rw [show divMat M = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i =>
        ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ)) from rfl]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((hM_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have hM_tr_eq : ∀ v : V, (M v).trace = (d : ℝ) * (h v * stdGaussianPDFReal v) := fun v => by
    simp [M, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hT_κ_1 : Integrable (fun v : V => ‖T v‖) κ := hκ_of_η hT_1_int
  have hT_κ_sq : Integrable (fun v : V => ‖T v‖ ^ 2) κ := hκ_of_η hT_sq_int
  have hvT_κ_prod : Integrable (fun v : V => ‖v‖ * ‖T v‖) κ := by
    refine ((hκ_sq_int.add hT_κ_sq).div_const 2).mono'
      (continuous_norm.aestronglyMeasurable.mul hT_meas.norm.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.div_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖v‖ - ‖T v‖)]
  have hT_div : Integrable (fun v : V => ⟪gradient ψ v, divMat M v⟫) volume := by
    have hdom := ((hvol_of_κ hvT_κ_prod).1.const_mul (δ + M_f)).add ((hvol_of_κ hT_κ_1).1.const_mul M_g)
    refine hdom.mono' ((continuous_inner.measurable.comp
        (hT_meas.prodMk hdiv_meas)).aestronglyMeasurable.congr
      (hT_ae_grad_vol.mono fun v hv => by dsimp only [Function.comp_def]; rw [hv]))
      (hT_ae_grad_vol.mono fun v hv => ?_)
    dsimp only [Pi.add_apply]
    rw [← hv, Real.norm_eq_abs]
    calc
      |⟪T v, divMat M v⟫| ≤ ‖T v‖ * ‖divMat M v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T v‖ * (stdGaussianPDFReal v * ((δ + M_f) * ‖v‖ + M_g)) :=
          mul_le_mul_of_nonneg_left (hdiv_bd v) (norm_nonneg _)
      _ = (δ + M_f) * (stdGaussianPDFReal v * (‖v‖ * ‖T v‖)) + M_g * (stdGaussianPDFReal v * ‖T v‖) := by ring
  have hT_trace : Integrable (fun v : V => (M v).trace * ‖gradient ψ v‖) volume := by
    have hdom := (hvol_of_η hT_1_int).1.const_mul (d : ℝ)
    have hM_tr_c : Continuous (fun v : V => (M v).trace) :=
      (continuous_const.mul (hh_cont.mul contDiff_stdGaussianPDFReal.continuous)).congr
        (fun v => (hM_tr_eq v).symm)
    refine hdom.mono' ((hM_tr_c.measurable.mul hT_meas.norm).aestronglyMeasurable.congr
      (hT_ae_grad_vol.mono fun v hv => by dsimp only [Pi.mul_apply]; rw [hv]))
      (hT_ae_grad_vol.mono fun v hv => ?_)
    rw [← hv, Real.norm_eq_abs, hM_tr_eq v,
      abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hρ_nn v)) (norm_nonneg _))]
    linarith [show (d : ℝ) * (h v * stdGaussianPDFReal v) * ‖T v‖ =
      (d : ℝ) * (h v * stdGaussianPDFReal v * ‖T v‖) by ring]
  have hid_div : Integrable (fun v : V => ⟪v, divMat M v⟫) volume := by
    have hdom := ((hvol_of_κ hκ_sq_int).1.const_mul (δ + M_f)).add ((hvol_of_κ hκ_1_int).1.const_mul M_g)
    refine hdom.mono' (continuous_inner.measurable.comp
        (measurable_id.prodMk hdiv_meas)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    calc
      |⟪v, divMat M v⟫| ≤ ‖v‖ * ‖divMat M v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (stdGaussianPDFReal v * ((δ + M_f) * ‖v‖ + M_g)) :=
          mul_le_mul_of_nonneg_left (hdiv_bd v) (norm_nonneg _)
      _ = (δ + M_f) * (stdGaussianPDFReal v * ‖v‖ ^ 2) + M_g * (stdGaussianPDFReal v * ‖v‖) := by ring
  have hM_tr_int : Integrable (fun v : V => (M v).trace) volume := by
    refine ((hvol_of_η (integrable_const (1 : ℝ))).1.const_mul (d : ℝ)).congr (Eventually.of_forall fun v => ?_)
    dsimp only; rw [hM_tr_eq v]; ring
  have hM_tr_norm : Integrable (fun v : V => (M v).trace * ‖v‖) volume := by
    refine ((hvol_of_η hv_1_int).1.const_mul (d : ℝ)).congr (Eventually.of_forall fun v => ?_)
    dsimp only; rw [hM_tr_eq v]; ring
  let G_mat : V → Matrix (Fin d) (Fin d) ℝ := fun v => SpaceTimeHWI.Analysis.alexandrovMatrix ψ v
  obtain ⟨hMG_int, hibp_le⟩ :=
    convex_displacement_stress_ibp_le hψ_univ hM_cd hM_psd hT_div hT_trace hid_div hM_tr_int hM_tr_norm
  have hMG_vol_eq : (fun v : V => (M v * G_mat v).trace) =
      fun v => (h v * stdGaussianPDFReal v) * (G_mat v).trace := funext fun v => by
    change ((h v * stdGaussianPDFReal v) • (1 : Matrix (Fin d) (Fin d) ℝ) * G_mat v).trace = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hG_tr_int : Integrable (fun v : V => (G_mat v).trace) η_meas :=
    (hη_of_vol (by rwa [← hMG_vol_eq])).1
  -- Evaluate both sides of `hibp_le`
  have hvv_η_int : Integrable (fun v : V => ⟪v - T v, v⟫) η_meas := by
    refine (hv_sq_int.add hvT_prod_int).mono'
      (continuous_inner.measurable.comp ((measurable_id.sub hT_meas).prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans_eq (by ring))
  have hvgrad_κ_int : Integrable (fun v : V => ⟪v - T v, gradient f v⟫) κ := by
    have hdiff_κ_1 : Integrable (fun v : V => ‖v - T v‖) κ := hκ_of_η hdiff_1_int
    refine (hdiff_κ_1.const_mul M_g).mono'
      (continuous_inner.measurable.comp ((measurable_id.sub hT_meas).prodMk hgradf_cont.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgradf_le v) (norm_nonneg _))
  have hIBP_bound : (∫ v : V, ⟪v - T v, v⟫ ∂η_meas) - (∫ v : V, ⟪v - T v, gradient f v⟫ ∂κ) ≤
      ∫ v : V, ((d : ℝ) - (G_mat v).trace) ∂η_meas := by
    have hlhs_eq : (∫ v : V, ⟪v - gradient ψ v, -divMat M v⟫ ∂volume) =
        (∫ v : V, ⟪v - T v, v⟫ ∂η_meas) - ∫ v : V, ⟪v - T v, gradient f v⟫ ∂κ := by
      have hsub_ae : (fun v : V => ⟪v - gradient ψ v, -divMat M v⟫) =ᵐ[volume]
          fun v => (h v * stdGaussianPDFReal v) * ⟪v - T v, v⟫ -
            stdGaussianPDFReal v * ⟪v - T v, gradient f v⟫ := by
        refine hT_ae_grad_vol.mono fun v hv => ?_
        dsimp only
        rw [← hv, hdiv_eq v, inner_smul_right, inner_sub_right, inner_smul_right]
        ring
      rw [integral_congr_ae hsub_ae, integral_sub (hvol_of_η hvv_η_int).1 (hvol_of_κ hvgrad_κ_int).1,
        (hvol_of_η hvv_η_int).2, (hvol_of_κ hvgrad_κ_int).2]
    have hrhs_eq : (∫ v : V, ((M v).trace - (M v * G_mat v).trace) ∂volume) =
        ∫ v : V, ((d : ℝ) - (G_mat v).trace) ∂η_meas := by
      rw [integral_sub hM_tr_int hMG_int]
      have hm1 : ∫ v : V, (M v).trace ∂volume = ∫ _ : V, (d : ℝ) ∂η_meas := by
        simpa only [hM_tr_eq, mul_comm (d : ℝ)] using
          (hvol_of_η (integrable_const (d : ℝ) : Integrable (fun _ : V => (d : ℝ)) η_meas)).2
      have hm2 : ∫ v : V, (M v * G_mat v).trace ∂volume = ∫ v : V, (G_mat v).trace ∂η_meas := by
        simpa only [hMG_vol_eq] using (hvol_of_η hG_tr_int).2
      rw [hm1, hm2, integral_sub (integrable_const (d : ℝ)) hG_tr_int]
    linarith [hibp_le]
  -- Transport entropy identity with `U_quad v = ‖v‖^2 / 2`
  let U_quad : V → ℝ := fun v => ‖v‖ ^ 2 / 2
  let Z_x : ℝ := (Real.sqrt (2 * Real.pi)) ^ d
  have hZ_pos : 0 < Z_x := by positivity
  have hpdf_eq : ∀ v : V, stdGaussianPDFReal v = Real.exp (-U_quad v) / Z_x := fun v => by
    change ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) =
      Real.exp (-(‖v‖ ^ 2 / 2)) / (Real.sqrt (2 * Real.pi)) ^ d
    rw [Fintype.card_fin, neg_div, mul_comm, ← div_eq_mul_inv]
  have hμ_def_q : η_meas = volume.withDensity
      (fun v : V => ENNReal.ofReal (h v * (Real.exp (-U_quad v) / Z_x))) := by
    rw [hη_eq_vol]
    refine withDensity_congr_ae (Eventually.of_forall fun v => by dsimp only; rw [hpdf_eq v])
  have hpush_1 : η_meas.map T = volume.withDensity
      (fun y : V => ENNReal.ofReal ((1 : ℝ) * (Real.exp (-U_quad y) / Z_x))) := by
    rw [hT_push']
    dsimp only [κ]
    rw [stdGaussian_eq_withDensity]
    refine withDensity_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [one_mul, hpdf_eq y])
  have hq_log_int : Integrable (fun v : V => Real.log (h v)) η_meas := by
    have hlog_bd : ∀ v : V, |Real.log (h v)| ≤ max |Real.log δ| |Real.log (δ + M_f)| := fun v => by
      have hp : 0 < h v := lt_of_lt_of_le hδ (hge_δ v)
      have h1 : Real.log δ ≤ Real.log (h v) := Real.log_le_log hδ (hge_δ v)
      have h2 : Real.log (h v) ≤ Real.log (δ + M_f) := Real.log_le_log hp (hh_le v)
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
        h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact Integrable.of_bound (hh_meas.log).aestronglyMeasurable _
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hlog_bd v)
  have hs_log_int : Integrable (fun _ : V => Real.log (1 : ℝ)) (η_meas.map T) := by
    rw [Real.log_one]
    exact integrable_zero _ _ _
  have hU_int : Integrable U_quad η_meas := hv_sq_int.div_const 2
  have hUT_int : Integrable (fun v : V => U_quad (T v)) η_meas := hT_sq_int.div_const 2
  obtain ⟨hlogG_int, h_ent_id⟩ := transport_entropy_identity hψ_univ hT_meas hT_ae_grad_vol
    hZ_pos (show Measurable U_quad from (continuous_norm.pow 2 |>.div_const 2).measurable)
    hh_meas (Eventually.of_forall hnn)
    measurable_const (Eventually.of_forall fun _ => zero_le_one) hμ_def_q hpush_1
    hq_log_int hs_log_int hU_int hUT_int
  have hG_det_pos : ∀ᵐ v ∂η_meas, 0 < (G_mat v).det := by
    have hjac := ae_transport_jacobian hψ_univ hT_meas hT_ae_grad_vol
      hρ_meas (Eventually.of_forall hρ_nn)
      measurable_stdGaussianPDFReal (Eventually.of_forall stdGaussianPDFReal_nonneg)
      hη_eq_vol (hT_push'.trans (by dsimp only [κ]; exact stdGaussian_eq_withDensity))
    exact hjac.mono fun _ hv => hv.1
  have hkl_eq_int : (klDiv η_meas κ).toReal = ∫ v : V, Real.log (h v) ∂η_meas := by
    rw [toReal_klDiv_withDensity_ofReal hh_meas.aemeasurable (Eventually.of_forall hnn) hmass hη_kl_ne_top]
    rw [hη_eq_vol, integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_stdGaussian_eq]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn v), smul_eq_mul, smul_eq_mul]
    ring
  have hlogG_le_tr : ∫ v : V, Real.log (G_mat v).det ∂η_meas ≤
      ∫ v : V, ((G_mat v).trace - (d : ℝ)) ∂η_meas := by
    refine integral_mono_ae hlogG_int (hG_tr_int.sub (integrable_const (d : ℝ))) ?_
    filter_upwards [hG_det_pos] with v hvdet
    have hmat := trace_sub_trace_mul_add_log_det_le_of_posSemidef_fin
      (Matrix.PosDef.one (n := Fin d)) (alexandrovMatrix_posSemidef hψ_univ v) hvdet
    rw [Matrix.one_mul, Matrix.trace_one, Matrix.det_one, Real.log_one, Fintype.card_fin] at hmat
    linarith
  have hU_alg : (fun v : V => Real.log (G_mat v).det + U_quad v - U_quad (T v)) =
      fun v => Real.log (G_mat v).det + (⟪v - T v, v⟫ - (1 / 2 : ℝ) * ‖v - T v‖ ^ 2) := by
    funext v
    dsimp only [U_quad]
    have hnorm : ‖v - T v‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, T v⟫ + ‖T v‖ ^ 2 := norm_sub_sq_real v (T v)
    have hinn : ⟪v - T v, v⟫ = ‖v‖ ^ 2 - ⟪v, T v⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have h_ent_split : (klDiv η_meas κ).toReal + (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2 ≤
      ∫ v : V, ⟪v - T v, gradient f v⟫ ∂κ := by
    have h0 : ∫ _ : V, Real.log (1 : ℝ) ∂(η_meas.map T) = 0 := by simp
    have h_ent_id'' : ∫ v : V, Real.log (h v) ∂η_meas =
        ∫ v : V, (Real.log (G_mat v).det + (⟪v - T v, v⟫ - (1 / 2 : ℝ) * ‖v - T v‖ ^ 2)) ∂η_meas := by
      have h1 : ∫ v : V, Real.log (h v) ∂η_meas =
          ∫ v : V, (Real.log (G_mat v).det + U_quad v - U_quad (T v)) ∂η_meas := by
        simpa only [h0, sub_zero] using h_ent_id
      exact h1.trans (integral_congr_ae (Eventually.of_forall fun v => congrFun hU_alg v))
    have h_ent_id' : (klDiv η_meas κ).toReal =
        (∫ v : V, Real.log (G_mat v).det ∂η_meas) +
          ((∫ v : V, ⟪v - T v, v⟫ ∂η_meas) - (1 / 2 : ℝ) * ∫ v : V, ‖v - T v‖ ^ 2 ∂η_meas) := by
      have hsub_int : ∫ v : V, (Real.log (G_mat v).det + (⟪v - T v, v⟫ - (1 / 2 : ℝ) * ‖v - T v‖ ^ 2)) ∂η_meas =
          (∫ v : V, Real.log (G_mat v).det ∂η_meas) +
            ∫ v : V, (⟪v - T v, v⟫ - (1 / 2 : ℝ) * ‖v - T v‖ ^ 2) ∂η_meas :=
        integral_add hlogG_int (hvv_η_int.sub (hdiff_sq_int.const_mul (1 / 2 : ℝ)))
      have hsub_int2 : ∫ v : V, (⟪v - T v, v⟫ - (1 / 2 : ℝ) * ‖v - T v‖ ^ 2) ∂η_meas =
          (∫ v : V, ⟪v - T v, v⟫ ∂η_meas) - ∫ v : V, (1 / 2 : ℝ) * ‖v - T v‖ ^ 2 ∂η_meas :=
        integral_sub hvv_η_int (hdiff_sq_int.const_mul (1 / 2 : ℝ))
      have hcmul_int : ∫ v : V, (1 / 2 : ℝ) * ‖v - T v‖ ^ 2 ∂η_meas =
          (1 / 2 : ℝ) * ∫ v : V, ‖v - T v‖ ^ 2 ∂η_meas :=
        integral_const_mul (1 / 2 : ℝ) (fun v : V => ‖v - T v‖ ^ 2)
      rw [hkl_eq_int, h_ent_id'', hsub_int, hsub_int2, hcmul_int]
    have htr_opp : (∫ v : V, ((d : ℝ) - (G_mat v).trace) ∂η_meas) =
        -(∫ v : V, ((G_mat v).trace - (d : ℝ)) ∂η_meas) := by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun v => by ring)
    linarith [h_ent_id', hlogG_le_tr, hIBP_bound, htr_opp, hcost_real, hW_sq_eq]
  -- Cauchy--Schwarz on `∫ ⟪v - T v, gradient f v⟫ dκ`
  let A : V → V := fun v => Real.sqrt (h v) • (v - T v)
  let B : V → V := fun v => (Real.sqrt (h v))⁻¹ • gradient f v
  have hA_sq_int : Integrable (fun v : V => ‖A v‖ ^ 2) κ := by
    have hη_diff : Integrable (fun v : V => h v * ‖v - T v‖ ^ 2) κ := by
      rw [integrable_stdGaussian_iff]
      refine (hvol_of_η hdiff_sq_int).1.congr (Eventually.of_forall fun v => ?_)
      dsimp only; rw [smul_eq_mul]; ring
    refine hη_diff.congr (Eventually.of_forall fun v => ?_)
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hnn v), mul_comm]
  have hB_sq_int : Integrable (fun v : V => ‖B v‖ ^ 2) κ := by
    have hmeas : AEStronglyMeasurable B κ :=
      (hh_meas.sqrt.inv.aestronglyMeasurable).smul hgradf_cont.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mp ?_
    refine MemLp.of_bound hmeas (M_g / Real.sqrt δ) (Eventually.of_forall fun v => ?_)
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]
    exact div_le_div₀ (by positivity) (hgradf_le v) (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (hge_δ v))
  have hA_mem : MemLp A 2 κ := (memLp_two_iff_integrable_sq_norm
    (hh_cont.sqrt.aestronglyMeasurable.smul (measurable_id.sub hT_meas).aestronglyMeasurable)).mpr hA_sq_int
  have hB_mem : MemLp B 2 κ := (memLp_two_iff_integrable_sq_norm
    ((hh_cont.sqrt.inv₀ (fun v => (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ (hge_δ v))).ne')).aestronglyMeasurable.smul
      hgradf_cont.aestronglyMeasurable)).mpr hB_sq_int
  have hAB_eq : (fun v : V => ⟪A v, B v⟫) = fun v => ⟪v - T v, gradient f v⟫ := by
    funext v
    dsimp only [A, B]
    have hsq_pos : Real.sqrt (h v) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ (hge_δ v))).ne'
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hsq_pos, one_mul]
  have hcs := integral_inner_sq_le_of_memLp_two hA_mem hB_mem
  rw [hAB_eq] at hcs
  have hA_int_eq : (∫ v : V, ‖A v‖ ^ 2 ∂κ) = (wasserstein 2 η κ_pm).toReal ^ 2 := by
    have h1 : (∫ v : V, ‖A v‖ ^ 2 ∂κ) = ∫ v : V, ‖v - T v‖ ^ 2 ∂η_meas := by
      rw [integral_stdGaussian_eq, ← (hvol_of_η hdiff_sq_int).2]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [A]
      rw [smul_eq_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hnn v)]
      ring
    rw [h1, ← hcost_real, hW_sq_eq]
  have hB_int_eq : (∫ v : V, ‖B v‖ ^ 2 ∂κ) = ∫ v : V, ‖gradient f v‖ ^ 2 / h v ∂κ := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, Real.sq_sqrt (hnn v), inv_mul_eq_div]
  rw [hA_int_eq, hB_int_eq] at hcs
  have hcs_root : ∫ v : V, ⟪v - T v, gradient f v⟫ ∂κ ≤
      (wasserstein 2 η κ_pm).toReal * Real.sqrt (∫ v : V, ‖gradient f v‖ ^ 2 / h v ∂κ) := by
    refine (le_abs_self _).trans ?_
    have hsqrt := Real.le_sqrt_of_sq_le hcs
    have hmul : Real.sqrt ((wasserstein 2 η κ_pm).toReal ^ 2 * ∫ v : V, ‖gradient f v‖ ^ 2 / h v ∂κ) =
        (wasserstein 2 η κ_pm).toReal * Real.sqrt (∫ v : V, ‖gradient f v‖ ^ 2 / h v ∂κ) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [← hmul]
    exact hsqrt
  exact ⟨hη_kl_ne_top, by linarith⟩

end SmoothPerturbationGaussianHWI

section SmoothCompactGaussianHWI

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- At a zero of a globally nonnegative differentiable function, its gradient vanishes. -/
private lemma gradient_eq_zero_of_nonneg_of_eq_zero
    {h : V → ℝ} (hh : Differentiable ℝ h) (hh0 : ∀ v : V, 0 ≤ h v) {v : V} (hv : h v = 0) :
    gradient h v = 0 := by
  have hmin : IsLocalMin h v := Eventually.of_forall fun y => by rw [hv]; exact hh0 y
  have hfd : fderiv ℝ h v = 0 := hmin.hasFDerivAt_eq_zero (hh v).hasFDerivAt
  simp [gradient, hfd]

/-- For a nonnegative `C²` compactly supported function `h : V → ℝ`, the Fisher ratio
`‖gradient h v‖² / h v` is uniformly bounded wherever `h v ≠ 0`. -/
private lemma exists_bound_norm_sq_gradient_div_of_nonneg_compact
    {h : V → ℝ} (hh : ContDiff ℝ ∞ h) (hh0 : ∀ v : V, 0 ≤ h v)
    {R : ℝ} (hsupp : ∀ v : V, R < ‖v‖ → h v = 0) :
    ∃ C_fish : ℝ, 0 ≤ C_fish ∧ ∀ v : V, h v ≠ 0 → ‖gradient h v‖ ^ 2 / h v ≤ C_fish := by
  have hgrad_cd1 : ContDiff ℝ 1 (gradient h) := by
    have hfd_cd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by simp)
    exact (InnerProductSpace.toDual ℝ V).symm.contDiff.comp hfd_cd
  have hgrad_zero_out : ∀ y : V, R < ‖y‖ → gradient h y = 0 := fun y hy => by
    have hopen : IsOpen {z : V | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hfd : HasFDerivAt h (0 : V →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hsupp z hz)
    rw [gradient, hfd.fderiv, map_zero]
  have hfgrad_zero_out : ∀ y : V, R < ‖y‖ → fderiv ℝ (gradient h) y = 0 := fun y hy => by
    have hopen : IsOpen {z : V | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hfd : HasFDerivAt (gradient h) (0 : V →L[ℝ] V) y :=
      (hasFDerivAt_const (0 : V) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hgrad_zero_out z hz)
    exact hfd.fderiv
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V) (max R 1)).bddAbove_image
    ((hgrad_cd1.continuous_fderiv (by simp)).norm.continuousOn)
  let M₂ : ℝ := max M₀ 0
  let M' : ℝ := max M₂ 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hhess_bd : ∀ y : V, ‖fderiv ℝ (gradient h) y‖ ≤ M' := fun y => by
    by_cases hy : ‖y‖ ≤ max R 1
    · exact ((hM₀ ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩).trans (le_max_left _ _)).trans
        (le_max_left _ _)
    · rw [not_le] at hy
      rw [hfgrad_zero_out y (lt_of_le_of_lt (le_max_left R 1) hy), norm_zero]
      exact hM'_pos.le
  refine ⟨4 * M', by positivity, fun v hv0 => ?_⟩
  have hv_pos : 0 < h v := lt_of_le_of_ne (hh0 v) (Ne.symm hv0)
  let g : V := gradient h v
  by_cases hg0 : g = 0
  · simp [g, hg0, hM'_pos.le]
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  let u : V := (-(‖g‖⁻¹)) • g
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hgn.ne']
  let t : ℝ := ‖g‖ / (2 * M')
  have ht_pos : 0 < t := div_pos hgn (by positivity)
  let φ : ℝ → ℝ := fun s => h (v + s • u)
  let φ' : ℝ → ℝ := fun s => ⟪gradient h (v + s • u), u⟫
  have hline_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => v + τ • u) u s := fun s => by
    have h1 := ((hasDerivAt_id s).smul_const u).const_add v
    simpa using h1
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
    have hfd := (hh.differentiable (by simp) (v + s • u)).hasFDerivAt
    have hc := hfd.comp_hasDerivAt s (hline_deriv s)
    dsimp only [φ, φ']
    rwa [show fderiv ℝ h (v + s • u) u = ⟪gradient h (v + s • u), u⟫ from by
      rw [gradient, InnerProductSpace.toDual_symm_apply]] at hc
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' ⟪fderiv ℝ (gradient h) (v + s • u) u, u⟫ s := fun s => by
    have hfd_g := ((hgrad_cd1.differentiable (by simp) (v + s • u)).hasFDerivAt).comp_hasDerivAt s
      (hline_deriv s)
    have hc := (InnerProductSpace.toDual ℝ V u).hasFDerivAt.comp_hasDerivAt s hfd_g
    dsimp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hc
    rw [show (fun x => ⟪u, gradient h (v + x • u)⟫) = φ' from funext fun x => real_inner_comm _ _,
      real_inner_comm] at hc
    exact hc
  have hφ'_bd : ∀ s : ℝ, ‖deriv φ' s‖ ≤ M' := fun s => by
    rw [(hφ'_deriv s).deriv]
    calc
      ‖⟪fderiv ℝ (gradient h) (v + s • u) u, u⟫‖
          ≤ ‖fderiv ℝ (gradient h) (v + s • u) u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient h) (v + s • u)‖ * ‖u‖) * ‖u‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M' * 1) * 1 := by
        rw [hu_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hhess_bd _) zero_le_one) zero_le_one
      _ = M' := by ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
    (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => hφ_deriv s)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun s _ => (hφ'_deriv s).differentiableAt) (fun s _ => hφ'_bd s)
    convex_univ (mem_univ (0 : ℝ)) (mem_univ c)
  have hc_abs : |φ' c - φ' 0| ≤ M' * t := by
    calc
      |φ' c - φ' 0| = ‖φ' c - φ' 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ M' * ‖c - 0‖ := hlip
      _ = M' * c := by rw [sub_zero, Real.norm_of_nonneg hc_mem.1.le]
      _ ≤ M' * t := mul_le_mul_of_nonneg_left hc_mem.2.le hM'_pos.le
  have hφ'0 : φ' 0 = -‖g‖ := by
    dsimp only [φ', u, g]
    rw [zero_smul, add_zero, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgn.ne']
  have hc_le : φ' c ≤ -‖g‖ + M' * t := by
    linarith [(abs_le.mp hc_abs).2, hφ'0]
  have hslope_ge : (0 - h v) / (t - 0) ≤ (φ t - φ 0) / (t - 0) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    dsimp only [φ]
    rw [zero_smul, add_zero]
    exact sub_le_sub_right (hh0 _) _
  have hmid : (0 - h v) / (t - 0) ≤ -‖g‖ + M' * t :=
    hslope_ge.trans (hc_eq.symm.trans_le hc_le)
  have hmul : -h v ≤ (-‖g‖ + M' * t) * t := by
    have hmul' := mul_le_mul_of_nonneg_right hmid ht_pos.le
    rw [sub_zero, div_mul_cancel₀ _ ht_pos.ne'] at hmul'
    linarith [hmul']
  have hhv_ge : ‖g‖ ^ 2 / (4 * M') ≤ h v := by
    have ht_eq : (-‖g‖ + M' * t) * t = -(‖g‖ ^ 2 / (4 * M')) := by
      dsimp only [t]
      field_simp [hM'_pos.ne']
      ring
    linarith [hmul, ht_eq]
  rw [div_le_iff₀ hv_pos]
  have hmul4 : 4 * M' * h v ≥ ‖g‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hhv_ge (by positivity : (0 : ℝ) ≤ 4 * M')
    field_simp [hM'_pos.ne'] at this
    linarith
  linarith

/-- **Stage 2 (`gaussian_hwi_smooth_compact`)**: Gaussian HWI inequality for any
smooth compactly supported nonnegative probability density `h` relative to `stdGaussian V`. -/
theorem gaussian_hwi_smooth_compact
    {h : V → ℝ} (hh : ContDiff ℝ ∞ h) (hh0 : ∀ v : V, 0 ≤ h v)
    {R : ℝ} (hsupp : ∀ v : V, R < ‖v‖ → h v = 0)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1) :
    let κ : Measure V := stdGaussian V
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    let η_meas : Measure V := κ.withDensity (fun v => ENNReal.ofReal (h v))
    let η : ProbabilityMeasure V := ⟨η_meas, isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall hh0) hmass⟩
    klDiv η_meas κ ≠ ⊤ ∧
      (klDiv η_meas κ).toReal ≤
        (wasserstein 2 η κ_pm).toReal *
          Real.sqrt (∫ v : V, (if h v = 0 then 0 else ‖gradient h v‖ ^ 2 / h v) ∂κ) -
          (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2 := by
  intro κ κ_pm η_meas η
  have : IsProbabilityMeasure η_meas := η.prop
  have hh_meas : Measurable h := hh.continuous.measurable
  have hh_bdd : ∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ v : V, h v ≤ M_h := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V) (max R 0)).bddAbove_image
      hh.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : ‖v‖ ≤ max R 0
    · exact (hM₀ ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩).trans (le_max_left _ _)
    · rw [not_le] at hv
      rw [hsupp v (lt_of_le_of_lt (le_max_left R 0) hv)]
      exact le_max_right _ _
  obtain ⟨M_h, hMh0, hh_le⟩ := hh_bdd
  have hh_int : Integrable h κ := integrable_of_integral_eq_one hmass
  have hgrad0 : ∀ v : V, h v = 0 → gradient h v = 0 := fun v hv =>
    gradient_eq_zero_of_nonneg_of_eq_zero (hh.differentiable (by simp)) hh0 hv
  obtain ⟨C_fish, hCfish0, hfish_bd⟩ :=
    exists_bound_norm_sq_gradient_div_of_nonneg_compact hh hh0 hsupp
  let fish : V → ℝ := fun v => if h v = 0 then 0 else ‖gradient h v‖ ^ 2 / h v
  have hgrad_cont : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hh.continuous_fderiv (by simp))
  have hfish_meas : Measurable fish :=
    Measurable.ite (hh_meas (measurableSet_singleton 0)) measurable_const
      ((hgrad_cont.norm.pow 2).measurable.div hh_meas)
  have hfish_nn : ∀ v : V, 0 ≤ fish v := fun v => by
    dsimp only [fish]
    split_ifs with hv
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hh0 v)
  have hfish_int : Integrable fish κ :=
    Integrable.of_bound hfish_meas.aestronglyMeasurable C_fish (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hfish_nn v)]
      dsimp only [fish]
      split_ifs with hv
      · exact hCfish0
      · exact hfish_bd v hv)
  let I_fish : ℝ := ∫ v : V, fish v ∂κ
  have hIfish_nn : 0 ≤ I_fish := integral_nonneg hfish_nn
  let δ : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 2)
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_lt_one (n : ℕ) : δ n < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr (fun n => by dsimp [δ]; push_cast; ring)
  let fn : ℕ → V → ℝ := fun n v => (1 - δ n) * h v
  let hn : ℕ → V → ℝ := fun n v => δ n + fn n v
  have hfn_cd (n : ℕ) : ContDiff ℝ ∞ (fn n) := contDiff_const.mul hh
  have hfn_nn (n : ℕ) (v : V) : 0 ≤ fn n v :=
    mul_nonneg (sub_nonneg.mpr (hδ_lt_one n).le) (hh0 v)
  have hfn_supp (n : ℕ) (v : V) (hv : R < ‖v‖) : fn n v = 0 := by
    dsimp only [fn]; rw [hsupp v hv, mul_zero]
  have hhn_mass (n : ℕ) : (∫ v : V, (δ n + fn n v) ∂κ) = 1 := by
    have hi : Integrable (fn n) κ := hh_int.const_mul (1 - δ n)
    rw [integral_add (integrable_const (δ n)) hi, integral_const, Measure.real]
    have hκ_univ : κ univ = 1 := measure_univ
    rw [hκ_univ, ENNReal.toReal_one, one_smul]
    rw [show (∫ v : V, fn n v ∂κ) = (1 - δ n) * ∫ v : V, h v ∂κ from
      integral_const_mul (1 - δ n) h, hmass]
    ring
  have hhn_meas (n : ℕ) : Measurable (hn n) :=
    measurable_const.add (measurable_const.mul hh_meas)
  have hhn_nn (n : ℕ) (v : V) : 0 ≤ hn n v := by
    dsimp only [hn]; linarith [hδ_pos n, hfn_nn n v]
  let ηn_meas : ℕ → Measure V := fun n => κ.withDensity (fun v => ENNReal.ofReal (hn n v))
  let ηn : ℕ → ProbabilityMeasure V := fun n =>
    ⟨ηn_meas n, isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall (hhn_nn n)) (hhn_mass n)⟩
  have hgrad_fn (n : ℕ) (v : V) : gradient (fn n) v = (1 - δ n) • gradient h v := by
    have hfd : fderiv ℝ (fn n) v = (1 - δ n) • fderiv ℝ h v :=
      (hasFDerivAt_const (1 - δ n) v |>.mul (hh.differentiable (by simp) v).hasFDerivAt |>.congr_fderiv
        (by ext w; simp)).fderiv
    change (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fn n) v) =
      (1 - δ n) • (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ h v)
    rw [hfd, map_smul]
  have hfish_n_le (n : ℕ) (v : V) :
      ‖gradient (fn n) v‖ ^ 2 / hn n v ≤ fish v := by
    dsimp only [fish]
    rw [hgrad_fn n v, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hδ_lt_one n).le), mul_pow]
    split_ifs with hv
    · rw [hgrad0 v hv]
      simp
    · have hv_pos : 0 < h v := lt_of_le_of_ne (hh0 v) (Ne.symm hv)
      have h1md_pos : 0 < 1 - δ n := sub_pos.mpr (hδ_lt_one n)
      have hden_ge : (1 - δ n) * h v ≤ hn n v := by
        dsimp only [hn, fn]; linarith [hδ_pos n]
      have hden_pos : 0 < (1 - δ n) * h v := mul_pos h1md_pos hv_pos
      calc
        (1 - δ n) ^ 2 * ‖gradient h v‖ ^ 2 / hn n v
            ≤ (1 - δ n) ^ 2 * ‖gradient h v‖ ^ 2 / ((1 - δ n) * h v) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
        _ = (1 - δ n) * (‖gradient h v‖ ^ 2 / h v) := by
          field_simp [h1md_pos.ne', hv_pos.ne']
        _ ≤ 1 * (‖gradient h v‖ ^ 2 / h v) := by
          refine mul_le_mul_of_nonneg_right (by linarith [hδ_pos n]) (by positivity)
        _ = ‖gradient h v‖ ^ 2 / h v := one_mul _
  have hfish_n_int (n : ℕ) : Integrable (fun v : V => ‖gradient (fn n) v‖ ^ 2 / hn n v) κ := by
    have hm : Measurable (fun v : V => ‖gradient (fn n) v‖ ^ 2 / hn n v) :=
      (((Continuous.comp (InnerProductSpace.toDual ℝ V).symm.continuous
        ((hfn_cd n).continuous_fderiv (by simp))).norm.pow 2).measurable).div (hhn_meas n)
    exact hfish_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hhn_nn n v))]
      exact hfish_n_le n v)
  have hpert (n : ℕ) : klDiv (ηn_meas n) κ ≠ ⊤ ∧
      (klDiv (ηn_meas n) κ).toReal ≤
        (wasserstein 2 (ηn n) κ_pm).toReal * Real.sqrt I_fish -
          (1 / 2 : ℝ) * (wasserstein 2 (ηn n) κ_pm).toReal ^ 2 := by
    obtain ⟨hkl, hle⟩ := gaussian_hwi_smooth_perturbation (hδ_pos n) (hfn_cd n) (hfn_nn n)
      (hfn_supp n) (hhn_mass n)
    refine ⟨hkl, hle.trans ?_⟩
    have hsqrt_le : Real.sqrt (∫ v : V, ‖gradient (fn n) v‖ ^ 2 / hn n v ∂κ) ≤ Real.sqrt I_fish :=
      Real.sqrt_le_sqrt (integral_mono (hfish_n_int n) hfish_int (hfish_n_le n))
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (ENNReal.toReal_nonneg (a := wasserstein 2 (ηn n) κ_pm))
    linarith
  -- Show `W₂(ηn n, η) → 0`, hence `ηn n → η` weakly and `W₂(ηn n, κ) → W₂(η, κ)`
  have hκ2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ) < ⊤ := lintegral_eNorm_sq_stdGaussian_lt_top
  have hκ_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(κ_pm : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂κ) < ⊤
    convert hκ2 using 3
    rw [edist_zero_left]
    rfl
  have hη_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(η : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂η_meas) < ⊤
    simp only [edist_zero_left]
    have hle' : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂η_meas) ≤
        ENNReal.ofReal M_h * ∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hh_meas.ennreal_ofReal.aemeasurable
          (measurable_eNorm.pow_const _).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v => mul_le_mul' (ENNReal.ofReal_le_ofReal (hh_le v)) le_rfl
    exact lt_of_le_of_lt hle' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ2)
  have hηn_mom2 (n : ℕ) : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(ηn n : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂ηn_meas n) < ⊤
    simp only [edist_zero_left]
    have hle' : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂ηn_meas n) ≤
        ENNReal.ofReal (1 + M_h) * ∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ (hhn_meas n).ennreal_ofReal.aemeasurable
          (measurable_eNorm.pow_const _).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v => mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        dsimp only [hn, fn]
        nlinarith [hh0 v, hh_le v, hδ_pos n, hδ_lt_one n])) le_rfl
    exact lt_of_le_of_lt hle' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ2)
  have hW_n_η_lt (n : ℕ) : wasserstein 2 (ηn n) η ≠ ⊤ :=
    (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηn_mom2 n) hη_mom2).ne
  have hW_n_η_toReal : Tendsto (fun n => (wasserstein 2 (ηn n) η).toReal) atTop (𝓝 0) := by
    have hsq_le (n : ℕ) : (wasserstein 2 (ηn n) η).toReal ^ 2 ≤
        2 * δ n * (1 + M_h) * (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ).toReal := by
      have hcost := wasserstein_two_sq_le_two_lintegral_norm_sq_sub κ (ηn n) η
        (hhn_meas n) hh_meas (Eventually.of_forall (hhn_nn n)) (Eventually.of_forall hh0)
        rfl rfl
      have hl_bd : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |hn n v - h v| ∂κ) ≤
          ENNReal.ofReal (δ n * (1 + M_h)) * ∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun v => ?_
        have hdiff_bd : |hn n v - h v| ≤ δ n * (1 + M_h) := by
          have hid : hn n v - h v = δ n * (1 - h v) := by dsimp [hn, fn]; ring
          rw [hid, abs_mul, abs_of_pos (hδ_pos n)]
          refine mul_le_mul_of_nonneg_left ?_ (hδ_pos n).le
          exact (abs_sub _ _).trans (by
            rw [abs_one, abs_of_nonneg (hh0 v)]
            linarith [hh_le v])
        rw [mul_comm (ENNReal.ofReal (δ n * (1 + M_h)))]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiff_bd) _
      have hfin := hcost.trans (mul_le_mul_right hl_bd 2)
      have hreal := ENNReal.toReal_mono (by
        refine ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ2.ne)) hfin
      rw [← ENNReal.toReal_rpow, Real.rpow_two,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by positivity)] at hreal
      linarith
    have hrhs_tend : Tendsto (fun n => 2 * δ n * (1 + M_h) * (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ).toReal)
        atTop (𝓝 0) := by
      have h := ((hδ_tendsto.const_mul 2).mul_const (1 + M_h)).mul_const
        (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ).toReal
      simpa only [mul_zero, zero_mul] using h
    have hsq_tend : Tendsto (fun n => (wasserstein 2 (ηn n) η).toReal ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
        (fun _ => sq_nonneg _) hsq_le
    have hsqrt_tend := hsq_tend.sqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (ENNReal.toReal_nonneg)] using hsqrt_tend
  have hW_n_η_tend : Tendsto (fun n => wasserstein 2 (ηn n) η) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hW_n_η_toReal
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr (fun n => ENNReal.ofReal_toReal (hW_n_η_lt n))
  have hweak_conv : Tendsto ηn atTop (𝓝 η) :=
    tendsto_of_tendsto_wasserstein (by norm_num) hW_n_η_tend
  have hW_κ_tend : Tendsto (fun n => (wasserstein 2 (ηn n) κ_pm).toReal) atTop
      (𝓝 (wasserstein 2 η κ_pm).toReal) := by
    have hη_lt : wasserstein 2 η κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) hη_mom2 hκ_mom2).ne
    have hηn_lt (n : ℕ) : wasserstein 2 (ηn n) κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηn_mom2 n) hκ_mom2).ne
    have hdiff_le (n : ℕ) : |(wasserstein 2 (ηn n) κ_pm).toReal - (wasserstein 2 η κ_pm).toReal| ≤
        (wasserstein 2 (ηn n) η).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_n_η_lt n, hη_lt⟩)
        (wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) (ηn n) η κ_pm)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_n_η_lt n, hηn_lt n⟩)
        (by simpa only [wasserstein_comm 2 η (ηn n)] using
          wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) η (ηn n) κ_pm)
      rw [ENNReal.toReal_add (hW_n_η_lt n) hη_lt] at h1
      rw [ENNReal.toReal_add (hW_n_η_lt n) (hηn_lt n)] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_n_η_toReal
      (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hdiff_le n)
  let B_rhs : ℝ := (wasserstein 2 η κ_pm).toReal * Real.sqrt I_fish -
    (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2
  have hB_nn : 0 ≤ B_rhs := by
    have hBn_nn (n : ℕ) : 0 ≤ (wasserstein 2 (ηn n) κ_pm).toReal * Real.sqrt I_fish -
        (1 / 2 : ℝ) * (wasserstein 2 (ηn n) κ_pm).toReal ^ 2 :=
      ENNReal.toReal_nonneg.trans (hpert n).2
    have hBn_tend : Tendsto (fun n => (wasserstein 2 (ηn n) κ_pm).toReal * Real.sqrt I_fish -
        (1 / 2 : ℝ) * (wasserstein 2 (ηn n) κ_pm).toReal ^ 2) atTop (𝓝 B_rhs) :=
      (hW_κ_tend.mul_const (Real.sqrt I_fish)).sub ((hW_κ_tend.pow 2).const_mul (1 / 2 : ℝ))
    exact ge_of_tendsto hBn_tend (Eventually.of_forall hBn_nn)
  have hBn_tend : Tendsto (fun n => (wasserstein 2 (ηn n) κ_pm).toReal * Real.sqrt I_fish -
      (1 / 2 : ℝ) * (wasserstein 2 (ηn n) κ_pm).toReal ^ 2) atTop (𝓝 B_rhs) :=
    (hW_κ_tend.mul_const (Real.sqrt I_fish)).sub ((hW_κ_tend.pow 2).const_mul (1 / 2 : ℝ))
  let B : ℝ := B_rhs + 1
  have hB_pos : 0 ≤ B := by linarith
  have hkl_ev : ∀ᶠ n in atTop, klDiv (ηn_meas n) κ ≤ ENNReal.ofReal B := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B))] with n hnB
    rw [← ENNReal.ofReal_toReal (hpert n).1]
    exact ENNReal.ofReal_le_ofReal ((hpert n).2.trans hnB.le)
  have hlim_le_B : liminf (fun n => klDiv (ηn_meas n) κ) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le' hkl_ev.frequently
  obtain ⟨hη_kl_ne_top, hlim_kl⟩ := klDiv_ne_top_and_le_liminf_of_withDensity κ hh_meas
    (Eventually.of_forall hh0) hmass ηn η rfl hweak_conv hB_pos hlim_le_B
  refine ⟨hη_kl_ne_top, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hfev : ∀ᶠ n in atTop, klDiv (ηn_meas n) κ ≤ ENNReal.ofReal (B_rhs + ε) := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B_rhs + ε))] with n hnε
    rw [← ENNReal.ofReal_toReal (hpert n).1]
    exact ENNReal.ofReal_le_ofReal ((hpert n).2.trans hnε.le)
  have hkle : klDiv η_meas κ ≤ ENNReal.ofReal (B_rhs + ε) :=
    hlim_kl.trans (liminf_le_of_frequently_le' hfev.frequently)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

end SmoothCompactGaussianHWI

section CompactWeakGaussianHWI

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma norm_add_sq_le_eps {ε : ℝ} (hε : 0 < ε) (a b : V) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr
  have hcross : 2 * ‖a‖ * ‖b‖ ≤ ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 := by
    have h0 : 0 ≤ (ε * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
    have h1 := div_nonneg h0 hε.le
    field_simp [hε.ne'] at h1 ⊢
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  nlinarith

private lemma quadraticAction_smul_sqrt_le {r : ℝ} (hr : 0 ≤ r) (g : V) :
    quadraticAction r.toNNReal ((2 * Real.sqrt r) • g) ≤ ENNReal.ofReal (4 * ‖g‖ ^ 2) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [quadraticAction_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hnum : (‖(2 * Real.sqrt r) • g‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (4 * r * ‖g‖ ^ 2) := by
      have hnorm : ‖(2 * Real.sqrt r) • g‖ ^ 2 = 4 * r * ‖g‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, hsq]
        ring
      rw [← hnorm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
      rfl
    have hden : (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr]
    change (‖(2 * Real.sqrt r) • g‖₊ : ℝ≥0∞) ^ 2 / (r.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (4 * ‖g‖ ^ 2)
    rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hr_pos]
    exact ENNReal.ofReal_le_ofReal (by
      have heq : 4 * r * ‖g‖ ^ 2 / r = 4 * ‖g‖ ^ 2 := by field_simp [hr_pos.ne']
      exact heq.le)

/-- **Stage 3 (`gaussian_hwi_compact_weak`)**: Gaussian HWI inequality for any
compactly supported measurable nonnegative probability density `h` whose square root
has a weak gradient `G ∈ L²(stdGaussian V)`. -/
theorem gaussian_hwi_compact_weak
    {h : V → ℝ} (hh_m : Measurable h) (hh0 : ∀ v : V, 0 ≤ h v)
    {R : ℝ} (hsupp : ∀ v : V, R < ‖v‖ → h v = 0)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    {G : V → V}
    (hG : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (h v)) G)
    (hG_mem : MemLp G 2 (stdGaussian V)) :
    let κ : Measure V := stdGaussian V
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    let η_meas : Measure V := κ.withDensity (fun v => ENNReal.ofReal (h v))
    let η : ProbabilityMeasure V := ⟨η_meas, isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall hh0) hmass⟩
    klDiv η_meas κ ≠ ⊤ ∧
      (klDiv η_meas κ).toReal ≤
        (wasserstein 2 η κ_pm).toReal * Real.sqrt (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) -
          (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2 := by
  intro κ κ_pm η_meas η
  have : IsProbabilityMeasure η_meas := η.prop
  have hh_int : Integrable h κ := integrable_of_integral_eq_one hmass
  have hG_sq_int : Integrable (fun v : V => ‖G v‖ ^ 2) κ := hG_mem.norm.integrable_sq
  have hG_sq_nn : 0 ≤ ∫ v : V, ‖G v‖ ^ 2 ∂κ := integral_nonneg fun _ => sq_nonneg _
  have hsqrt_mem : MemLp (fun v : V => Real.sqrt (h v)) 2 κ := by
    refine (memLp_two_iff_integrable_sq hh_m.sqrt.aestronglyMeasurable).mpr ?_
    exact hh_int.congr (Eventually.of_forall fun v => (Real.sq_sqrt (hh0 v)).symm)
  let ρ : V → ℝ := fun v => stdGaussianPDFReal v * h v
  let S : V → V := fun v => (2 * stdGaussianPDFReal v * Real.sqrt (h v)) • G v
  have hρ_meas : Measurable ρ := measurable_stdGaussianPDFReal.mul hh_m
  have hρ_nn : ∀ v : V, 0 ≤ ρ v := fun v => mul_nonneg (stdGaussianPDFReal_nonneg v) (hh0 v)
  have hρ_int : Integrable ρ volume := integrable_stdGaussian_iff.mp hh_int
  have hρ_mass : (∫ v : V, ρ v) = 1 := by
    change (∫ v : V, stdGaussianPDFReal v • h v) = 1
    rw [← integral_stdGaussian_eq h, hmass]
  have hρ_supp : ∀ v : V, R < ‖v‖ → ρ v = 0 := fun v hv => by
    dsimp only [ρ]; rw [hsupp v hv, mul_zero]
  have hρx_int : Integrable (fun v : V => ρ v • v) volume := by
    refine (hρ_int.const_mul (max R 0)).mono'
      (hρ_meas.aestronglyMeasurable.smul measurable_id.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ_nn v)]
    by_cases hv : ‖v‖ ≤ max R 0
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right hv (hρ_nn v)
    · rw [not_le] at hv
      have h0 : ρ v = 0 := hρ_supp v (lt_of_le_of_lt (le_max_left R 0) hv)
      rw [h0, zero_mul, mul_zero]
  have hS_meas : AEStronglyMeasurable S volume :=
    ((measurable_const.mul measurable_stdGaussianPDFReal).mul hh_m.sqrt).aestronglyMeasurable.smul
      (hG_mem.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous'
        measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun v => (ENNReal.ofReal_pos.mpr (stdGaussianPDFReal_pos v)).ne')
        |>.trans (by rw [← stdGaussian_eq_withDensity])))
  have hS_int : Integrable S volume := by
    have hdom : Integrable (fun v : V => ρ v + stdGaussianPDFReal v * ‖G v‖ ^ 2) volume :=
      hρ_int.add (by simpa only [smul_eq_mul] using integrable_stdGaussian_iff.mp hG_sq_int)
    refine hdom.mono' hS_meas (Eventually.of_forall fun v => ?_)
    dsimp only [S]
    rw [norm_smul, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (stdGaussianPDFReal_nonneg v)) (Real.sqrt_nonneg _))]
    have hbd : 2 * Real.sqrt (h v) * ‖G v‖ ≤ h v + ‖G v‖ ^ 2 := by
      have := sq_nonneg (Real.sqrt (h v) - ‖G v‖)
      nlinarith [Real.sq_sqrt (hh0 v)]
    calc
      2 * stdGaussianPDFReal v * Real.sqrt (h v) * ‖G v‖
          = stdGaussianPDFReal v * (2 * Real.sqrt (h v) * ‖G v‖) := by ring
      _ ≤ stdGaussianPDFReal v * (h v + ‖G v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (stdGaussianPDFReal_nonneg v)
      _ = ρ v + stdGaussianPDFReal v * ‖G v‖ ^ 2 := by dsimp [ρ]; ring
  have hρ_wg : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      ρ (fun v => S v - ρ v • v) := by
    have hw := hG.weighted_square_of_memLp_withDensity_pos contDiff_stdGaussianPDFReal
      stdGaussianPDFReal_pos
      (by rwa [← stdGaussian_eq_withDensity])
      (by rwa [← stdGaussian_eq_withDensity])
    refine hw.congr_ae (Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · dsimp only [ρ]
      rw [Real.sq_sqrt (hh0 v)]
    · have hriesz : (InnerProductSpace.toDual ℝ V).symm
          ((fderiv ℝ stdGaussianPDFReal v).comp (ContinuousLinearMap.id ℝ V)) =
          (-stdGaussianPDFReal v) • v := by
        apply ext_inner_right ℝ; intro w
        rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, fderiv_stdGaussianPDFReal_apply,
          inner_smul_left, conj_trivial, neg_mul]
      dsimp only [S, ρ]
      have hneg : h v • ((-stdGaussianPDFReal v) • v) = -((stdGaussianPDFReal v * h v) • v) := by
        rw [smul_smul, mul_neg, neg_smul, mul_comm]
      rw [hriesz, Real.sq_sqrt (hh0 v), hneg, ← sub_eq_add_neg]
  have hS_act_bd : ∀ v : V, quadraticAction (ρ v).toNNReal (S v) ≤
      ENNReal.ofReal (4 * (stdGaussianPDFReal v * ‖G v‖ ^ 2)) := fun v => by
    have hq_S : S v = (2 * Real.sqrt (ρ v)) • (Real.sqrt (stdGaussianPDFReal v) • G v) := by
      dsimp only [S, ρ]
      rw [Real.sqrt_mul (stdGaussianPDFReal_nonneg v), smul_smul]
      congr 1
      calc
        2 * stdGaussianPDFReal v * Real.sqrt (h v)
            = 2 * Real.sqrt (stdGaussianPDFReal v) ^ 2 * Real.sqrt (h v) := by
          rw [Real.sq_sqrt (stdGaussianPDFReal_nonneg v)]
        _ = 2 * (Real.sqrt (stdGaussianPDFReal v) * Real.sqrt (h v)) *
              Real.sqrt (stdGaussianPDFReal v) := by ring
    rw [hq_S]
    refine (quadraticAction_smul_sqrt_le (hρ_nn v) _).trans_eq ?_
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (stdGaussianPDFReal_nonneg v)]
  have hS_lint_le : (∫⁻ v : V, quadraticAction (ρ v).toNNReal (S v)) ≤
      ENNReal.ofReal (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) := by
    have hgi : Integrable (fun v : V => stdGaussianPDFReal v * ‖G v‖ ^ 2) volume := by
      simpa only [smul_eq_mul] using integrable_stdGaussian_iff.mp hG_sq_int
    calc
      (∫⁻ v : V, quadraticAction (ρ v).toNNReal (S v))
          ≤ ∫⁻ v : V, ENNReal.ofReal (4 * (stdGaussianPDFReal v * ‖G v‖ ^ 2)) :=
        lintegral_mono hS_act_bd
      _ = ENNReal.ofReal (∫ v : V, 4 * (stdGaussianPDFReal v * ‖G v‖ ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul 4)
          (Eventually.of_forall fun v =>
            mul_nonneg (by norm_num) (mul_nonneg (stdGaussianPDFReal_nonneg v) (sq_nonneg _)))).symm
      _ = ENNReal.ofReal (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) := by
        congr 1
        rw [integral_const_mul]
        congr 1
        simpa only [smul_eq_mul] using (integral_stdGaussian_eq (fun v => ‖G v‖ ^ 2)).symm
  -- Mollify by `stdMollifier d (ε k)` with `ε k = 1 / (k + 1)`
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let mk : ℕ → V → ℝ := fun k => stdMollifier d (ε k)
  have hmk_cd (k : ℕ) : ContDiff ℝ ∞ (mk k) := stdMollifier_contDiff (ε k)
  have hmk_nn (k : ℕ) (y : V) : 0 ≤ mk k y := stdMollifier_nonneg (hε_pos k) y
  have hmk_mass (k : ℕ) : ∫ y : V, mk k y = 1 := integral_stdMollifier_eq_one (hε_pos k)
  have hmk_supp (k : ℕ) : HasCompactSupport (mk k) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (ε k)) ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    rw [not_le] at hlt
    exact hy (stdMollifier_eq_zero_of_norm_ge (hε_pos k) hlt.le)
  have hmk_out (k : ℕ) {y : V} (hy : ε k ≤ ‖y‖) : mk k y = 0 :=
    stdMollifier_eq_zero_of_norm_ge (hε_pos k) hy
  let ρk : ℕ → V → ℝ := fun k => mk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ
  let hk : ℕ → V → ℝ := fun k v => ρk k v / stdGaussianPDFReal v
  have hρk_cd (k : ℕ) : ContDiff ℝ ∞ (ρk k) :=
    (hmk_supp k).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hmk_cd k)
      hρ_int.locallyIntegrable
  have hhk_cd (k : ℕ) : ContDiff ℝ ∞ (hk k) := by
    have heq : hk k = fun v => ρk k v * (stdGaussianPDFReal v)⁻¹ := funext fun v => div_eq_mul_inv _ _
    rw [heq]
    exact (hρk_cd k).mul (contDiff_stdGaussianPDFReal.inv fun v => (stdGaussianPDFReal_pos v).ne')
  have hρk_nn (k : ℕ) (v : V) : 0 ≤ ρk k v :=
    integral_nonneg fun y => mul_nonneg (hmk_nn k y) (hρ_nn (v - y))
  have hhk_nn (k : ℕ) (v : V) : 0 ≤ hk k v :=
    div_nonneg (hρk_nn k v) (stdGaussianPDFReal_nonneg v)
  have hhk_supp (k : ℕ) (v : V) (hv : max R 0 + ε k < ‖v‖) : hk k v = 0 := by
    have hρk0 : ρk k v = 0 := by
      dsimp only [ρk, convolution]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      change ((ContinuousLinearMap.lsmul ℝ ℝ) (mk k y)) (ρ (v - y)) = 0
      rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases hy : ε k ≤ ‖y‖
      · rw [hmk_out k hy, zero_mul]
      · rw [not_le] at hy
        have hvy : R < ‖v - y‖ := by
          have h1 : ‖v‖ - ‖y‖ ≤ ‖v - y‖ := norm_sub_norm_le v y
          have hR : R ≤ max R 0 := le_max_left R 0
          linarith
        rw [hρ_supp (v - y) hvy, mul_zero]
    simp [hk, hρk0]
  have hρk_mass (k : ℕ) : (∫ v : V, ρk k v) = 1 := by
    have hprod_int : Integrable (fun p : V × V => mk k p.2 * ρ (p.1 - p.2))
        ((volume : Measure V).prod (volume : Measure V)) := by
      refine (integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
      · exact ((hmk_cd k).continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
          (hρ_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        exact ((measurePreserving_sub_right (volume : Measure V) y).integrable_comp_emb
          (Homeomorph.subRight y).measurableEmbedding |>.mpr hρ_int).const_mul (mk k y)
      · have hconst : (fun y : V => ∫ v : V, ‖mk k y * ρ (v - y)‖) = fun y => mk k y := by
          funext y
          have hnorm : (fun v : V => ‖mk k y * ρ (v - y)‖) = fun v => mk k y * ρ (v - y) :=
            funext fun v => Real.norm_of_nonneg (mul_nonneg (hmk_nn k y) (hρ_nn (v - y)))
          rw [hnorm, integral_const_mul,
            (measurePreserving_sub_right (volume : Measure V) y).integral_comp
              (Homeomorph.subRight y).measurableEmbedding ρ, hρ_mass, mul_one]
        rw [hconst]
        exact integrable_stdMollifier (hε_pos k)
    change (∫ v : V, ∫ y : V, mk k y * ρ (v - y)) = 1
    rw [integral_integral_swap hprod_int]
    have hin (y : V) : (∫ v : V, mk k y * ρ (v - y)) = mk k y := by
      rw [integral_const_mul,
        (measurePreserving_sub_right (volume : Measure V) y).integral_comp
          (Homeomorph.subRight y).measurableEmbedding ρ, hρ_mass, mul_one]
    simp_rw [hin, hmk_mass k]
  have hhk_mass (k : ℕ) : (∫ v : V, hk k v ∂κ) = 1 := by
    rw [integral_stdGaussian_eq (hk k)]
    have heq : (fun v : V => stdGaussianPDFReal v • hk k v) = ρk k := by
      funext v
      dsimp only [hk]
      rw [smul_eq_mul, mul_div_cancel₀ _ (stdGaussianPDFReal_pos v).ne']
    rw [heq, hρk_mass k]
  -- Gradient identity `stdGaussianPDFReal v • gradient (hk k) v = (mk k ⋆ S) v + Ek k v`
  let Sk : ℕ → V → V := fun k => mk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] S
  let Ek : ℕ → V → V := fun k v => ∫ y : V, (mk k y * ρ (v - y)) • y
  have hconv_S (k : ℕ) := convolution_exists_and_quadraticAction_le
    (hmk_cd k).continuous (hmk_supp k) (hmk_nn k) hρ_int.locallyIntegrable
    (Eventually.of_forall hρ_nn) hS_int.locallyIntegrable
  have hconv_ρx (k : ℕ) :
      ConvolutionExists (mk k) (fun x : V => ρ x • x) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (hmk_supp k).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) (hmk_cd k).continuous
      hρx_int.locallyIntegrable
  have hgrad_hk (k : ℕ) (v : V) :
      stdGaussianPDFReal v • gradient (hk k) v = Sk k v + Ek k v := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_smul_left, conj_trivial, gradient, InnerProductSpace.toDual_symm_apply]
    have hfd_hk : HasFDerivAt (fun x : V => ρk k x * (stdGaussianPDFReal x)⁻¹)
        (ρk k v • ((-(stdGaussianPDFReal v ^ 2)⁻¹) • fderiv ℝ stdGaussianPDFReal v) +
          (stdGaussianPDFReal v)⁻¹ • fderiv ℝ (ρk k) v) v := by
      have h1 := ((hρk_cd k).differentiable (by simp) v).hasFDerivAt
      have h2 := (hasDerivAt_inv (stdGaussianPDFReal_pos v).ne').comp_hasFDerivAt v
        (contDiff_stdGaussianPDFReal.differentiable (by simp) v).hasFDerivAt
      exact h1.mul h2
    have hhk_eq_mul : hk k = fun x : V => ρk k x * (stdGaussianPDFReal x)⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    have hfd_val : fderiv ℝ (hk k) v w =
        (stdGaussianPDFReal v)⁻¹ * (fderiv ℝ (ρk k) v w + ρk k v * ⟪v, w⟫) := by
      rw [hhk_eq_mul, hfd_hk.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, fderiv_stdGaussianPDFReal_apply]
      field_simp [(stdGaussianPDFReal_pos v).ne']
      ring
    have hconv_sub : fderiv ℝ (ρk k) v w =
        ⟪(mk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x : V => S x - ρ x • x)) v, w⟫ :=
      hρ_wg.fderiv_convolution (hmk_cd k) (hmk_supp k) v w
    have hS_at : Integrable (fun y : V => mk k y • S (v - y)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using (hconv_S k).2.1 v
    have hρx_at : Integrable (fun y : V => mk k y • (ρ (v - y) • (v - y))) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hconv_ρx k v
    have hρ_at : Integrable (fun y : V => mk k y * ρ (v - y)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hconv_S k).1 v
    have hconv_split : (mk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x : V => S x - ρ x • x)) v =
        Sk k v - ∫ y : V, mk k y • (ρ (v - y) • (v - y)) := by
      dsimp only [convolution, Sk]
      have hfun : (fun y : V => mk k y • (S (v - y) - ρ (v - y) • (v - y))) =
          fun y => mk k y • S (v - y) - mk k y • (ρ (v - y) • (v - y)) :=
        funext fun y => smul_sub _ _ _
      simpa only [ContinuousLinearMap.lsmul_apply, hfun] using integral_sub hS_at hρx_at
    have hEk_add : Ek k v + ∫ y : V, mk k y • (ρ (v - y) • (v - y)) = ρk k v • v := by
      have hρv_int : Integrable (fun y : V => (mk k y * ρ (v - y)) • v) volume :=
        hρ_at.smul_const v
      have hEk_int : Integrable (fun y : V => (mk k y * ρ (v - y)) • y) volume := by
        refine (hρv_int.sub hρx_at).congr (Eventually.of_forall fun y => ?_)
        dsimp only [Pi.sub_apply]
        rw [smul_smul, ← smul_sub, sub_sub_cancel]
      rw [← integral_add hEk_int hρx_at]
      have hsum_eq : (fun y : V => (mk k y * ρ (v - y)) • y + mk k y • (ρ (v - y) • (v - y))) =
          fun y => (mk k y * ρ (v - y)) • v := by
        funext y
        rw [smul_smul, ← smul_add, add_sub_cancel]
      rw [hsum_eq, integral_smul_const]
      rfl
    have hstep : stdGaussianPDFReal v * fderiv ℝ (hk k) v w =
        fderiv ℝ (ρk k) v w + ρk k v * ⟪v, w⟫ := by
      rw [hfd_val]
      field_simp [(stdGaussianPDFReal_pos v).ne']
    rw [hstep, hconv_sub, hconv_split, inner_sub_left, inner_add_left]
    have hinner_v : ρk k v * ⟪v, w⟫ = ⟪ρk k v • v, w⟫ := by
      rw [inner_smul_left, conj_trivial]
    rw [hinner_v, ← hEk_add, inner_add_left]
    ring
  -- Fisher bound for `hk k`
  let fish_k : ℕ → V → ℝ := fun k v => if hk k v = 0 then 0 else ‖gradient (hk k) v‖ ^ 2 / hk k v
  have hEk_bd (k : ℕ) (v : V) : ‖Ek k v‖ ≤ ε k * ρk k v := by
    have hρ_at : Integrable (fun y : V => mk k y * ρ (v - y)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hconv_S k).1 v
    calc
      ‖Ek k v‖ ≤ ∫ y : V, ‖(mk k y * ρ (v - y)) • y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : V, ε k * (mk k y * ρ (v - y)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hρ_at.const_mul (ε k)) (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hmk_nn k y) (hρ_nn (v - y)))]
        by_cases hy : ε k ≤ ‖y‖
        · rw [hmk_out k hy, zero_mul, zero_mul, mul_zero]
        · rw [not_le] at hy
          rw [mul_comm (ε k)]
          exact mul_le_mul_of_nonneg_left hy.le (mul_nonneg (hmk_nn k y) (hρ_nn (v - y)))
      _ = ε k * ρk k v := by
        rw [integral_const_mul]
        rfl
  have hfish_k_pt (k : ℕ) (v : V) :
      ENNReal.ofReal (stdGaussianPDFReal v * fish_k k v) ≤
        ENNReal.ofReal (1 + ε k) * quadraticAction (ρk k v).toNNReal (Sk k v) +
          ENNReal.ofReal ((ε k + ε k ^ 2) * ρk k v) := by
    dsimp only [fish_k]
    split_ifs with hv
    · simp
    · have hhk_pos : 0 < hk k v := lt_of_le_of_ne (hhk_nn k v) (Ne.symm hv)
      have hρk_eq : ρk k v = stdGaussianPDFReal v * hk k v := by
        dsimp only [hk]; field_simp [(stdGaussianPDFReal_pos v).ne']
      have hρk_pos : 0 < ρk k v := by
        rw [hρk_eq]; exact mul_pos (stdGaussianPDFReal_pos v) hhk_pos
      have hratio : stdGaussianPDFReal v * (‖gradient (hk k) v‖ ^ 2 / hk k v) =
          ‖Sk k v + Ek k v‖ ^ 2 / ρk k v := by
        rw [← hgrad_hk k v, norm_smul, Real.norm_of_nonneg (stdGaussianPDFReal_nonneg v),
          mul_pow, hρk_eq]
        field_simp [(stdGaussianPDFReal_pos v).ne', hhk_pos.ne']
      have hreal_bd : stdGaussianPDFReal v * (‖gradient (hk k) v‖ ^ 2 / hk k v) ≤
          (1 + ε k) * (‖Sk k v‖ ^ 2 / ρk k v) + (ε k + ε k ^ 2) * ρk k v := by
        rw [hratio]
        have htri := norm_add_sq_le_eps (hε_pos k) (Sk k v) (Ek k v)
        have hdiv : ‖Sk k v + Ek k v‖ ^ 2 / ρk k v ≤
            (1 + ε k) * (‖Sk k v‖ ^ 2 / ρk k v) + (1 + (ε k)⁻¹) * (‖Ek k v‖ ^ 2 / ρk k v) := by
          have h1 := div_le_div_of_nonneg_right htri hρk_pos.le
          have h2 : ((1 + ε k) * ‖Sk k v‖ ^ 2 + (1 + (ε k)⁻¹) * ‖Ek k v‖ ^ 2) / ρk k v =
              (1 + ε k) * (‖Sk k v‖ ^ 2 / ρk k v) + (1 + (ε k)⁻¹) * (‖Ek k v‖ ^ 2 / ρk k v) := by
            ring
          exact h1.trans_eq h2
        have hEk_sq : ‖Ek k v‖ ^ 2 / ρk k v ≤ ε k ^ 2 * ρk k v := by
          have h1 : ‖Ek k v‖ ^ 2 ≤ (ε k * ρk k v) ^ 2 := by
            have := hEk_bd k v
            nlinarith [norm_nonneg (Ek k v), hε_pos k, hρk_pos]
          calc
            ‖Ek k v‖ ^ 2 / ρk k v ≤ (ε k * ρk k v) ^ 2 / ρk k v :=
              div_le_div_of_nonneg_right h1 hρk_pos.le
            _ = ε k ^ 2 * ρk k v := by field_simp [hρk_pos.ne']
        have hcoef : (1 + (ε k)⁻¹) * (ε k ^ 2 * ρk k v) = (ε k + ε k ^ 2) * ρk k v := by
          field_simp [(hε_pos k).ne']
          ring
        have h2 := mul_le_mul_of_nonneg_left hEk_sq (by positivity : 0 ≤ 1 + (ε k)⁻¹)
        linarith
      refine (ENNReal.ofReal_le_ofReal hreal_bd).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
      gcongr
      have hnum : ENNReal.ofReal (‖Sk k v‖ ^ 2) = (‖Sk k v‖₊ : ℝ≥0∞) ^ 2 := by
        change ENNReal.ofReal ((‖Sk k v‖₊ : ℝ) ^ 2) = _
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]
      have hden : ((ρk k v).toNNReal : ℝ≥0∞) = ENNReal.ofReal (ρk k v) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hρk_nn k v)]
      change ENNReal.ofReal (‖Sk k v‖ ^ 2 / ρk k v) ≤
        (‖Sk k v‖₊ : ℝ≥0∞) ^ 2 / ((ρk k v).toNNReal : ℝ≥0∞)
      rw [ENNReal.ofReal_div_of_pos hρk_pos, hnum, hden]
  have hfish_k_int_bd (k : ℕ) :
      (∫ v : V, fish_k k v ∂κ) ≤ (1 + ε k) * (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) + (ε k + ε k ^ 2) := by
    have hqmp_sub : QuasiMeasurePreserving (fun p : V × V => p.1 - p.2)
        ((volume : Measure V).prod (volume : Measure V)) (volume : Measure V) := by
      have hm_sub : Measurable (fun p : V × V => p.1 - p.2) := measurable_fst.sub measurable_snd
      refine ⟨hm_sub.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
      intro s hs hμs
      rw [Measure.map_apply hm_sub hs, ← lintegral_indicator_one (hs.preimage hm_sub),
        lintegral_prod_symm _ (measurable_one.indicator (hs.preimage hm_sub)).aemeasurable]
      refine lintegral_eq_zero_iff' ((measurable_one.indicator (hs.preimage hm_sub)).lintegral_prod_left').aemeasurable
        |>.mpr (Eventually.of_forall fun y => ?_)
      have hind : (fun x : V => ((fun p : V × V => p.1 - p.2) ⁻¹' s).indicator (1 : V × V → ℝ≥0∞) (x, y)) =
          fun x : V => s.indicator 1 (x - y) := by
        funext x; by_cases hx : x - y ∈ s <;> simp [hx]
      change (∫⁻ x : V, ((fun p : V × V => p.1 - p.2) ⁻¹' s).indicator (1 : V × V → ℝ≥0∞) (x, y)) = 0
      rw [hind, (measurePreserving_sub_right (volume : Measure V) y).lintegral_comp_emb
        (Homeomorph.subRight y).measurableEmbedding (s.indicator 1), lintegral_indicator_one hs, hμs]
    have hact_aem : AEMeasurable (fun p : V × V => ENNReal.ofReal (mk k p.2) *
        quadraticAction (ρ (p.1 - p.2)).toNNReal (S (p.1 - p.2)))
        ((volume : Measure V).prod (volume : Measure V)) := by
      have hm1 : AEMeasurable (fun p : V × V => ENNReal.ofReal (mk k p.2))
          ((volume : Measure V).prod (volume : Measure V)) :=
        ((hmk_cd k).continuous.measurable.comp measurable_snd).ennreal_ofReal.aemeasurable
      have hm_act : AEMeasurable (fun x : V => quadraticAction (ρ x).toNNReal (S x)) volume := by
        change AEMeasurable (fun x : V => (‖S x‖ₑ ^ 2) / ENNReal.ofReal (ρ x)) volume
        refine AEMeasurable.div (hS_meas.eNorm.pow_const 2)
          hρ_meas.ennreal_ofReal.aemeasurable
      exact hm1.mul (hm_act.comp_quasiMeasurePreserving hqmp_sub)
    have hlint_swap : (∫⁻ v : V, ∫⁻ y : V, ENNReal.ofReal (mk k y) *
          quadraticAction (ρ (v - y)).toNNReal (S (v - y))) ≤
        ENNReal.ofReal (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) := by
      calc
        (∫⁻ v : V, ∫⁻ y : V, ENNReal.ofReal (mk k y) *
              quadraticAction (ρ (v - y)).toNNReal (S (v - y)))
            = ∫⁻ y : V, ∫⁻ v : V, ENNReal.ofReal (mk k y) *
                quadraticAction (ρ (v - y)).toNNReal (S (v - y)) :=
          lintegral_lintegral_swap hact_aem
        _ = ∫⁻ y : V, ENNReal.ofReal (mk k y) *
              (∫⁻ v : V, quadraticAction (ρ (v - y)).toNNReal (S (v - y))) := by
          refine lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ∫⁻ y : V, ENNReal.ofReal (mk k y) *
              (∫⁻ z : V, quadraticAction (ρ z).toNNReal (S z)) := by
          refine lintegral_congr fun y => ?_
          congr 1
          have hm_act : AEMeasurable (fun x : V => quadraticAction (ρ x).toNNReal (S x)) volume := by
            change AEMeasurable (fun x : V => (‖S x‖ₑ ^ 2) / ENNReal.ofReal (ρ x)) volume
            exact AEMeasurable.div (hS_meas.eNorm.pow_const 2)
              hρ_meas.ennreal_ofReal.aemeasurable
          exact (measurePreserving_sub_right (volume : Measure V) y).lintegral_comp_emb
            (Homeomorph.subRight y).measurableEmbedding
            (fun z => quadraticAction (ρ z).toNNReal (S z))
        _ = (∫⁻ y : V, ENNReal.ofReal (mk k y)) *
              (∫⁻ z : V, quadraticAction (ρ z).toNNReal (S z)) := by
          rw [lintegral_mul_const' _ _ ((hS_lint_le.trans_lt ENNReal.ofReal_lt_top).ne)]
        _ = 1 * ∫⁻ z : V, quadraticAction (ρ z).toNNReal (S z) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stdMollifier (hε_pos k))
            (Eventually.of_forall (hmk_nn k)), hmk_mass k, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) := by
          simpa only [one_mul] using hS_lint_le
    have hρk_int : Integrable (ρk k) volume := by
      refine (hρk_cd k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : V) (max R 0 + ε k)) fun v hv => ?_)
      rw [Function.mem_support] at hv
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      rw [not_le] at hlt
      have hk0 := hhk_supp k v hlt
      dsimp only [hk] at hk0
      exact hv ((div_eq_zero_iff.mp hk0).resolve_right (stdGaussianPDFReal_pos v).ne')
    have hlint_ρk : (∫⁻ v : V, ENNReal.ofReal ((ε k + ε k ^ 2) * ρk k v)) =
        ENNReal.ofReal (ε k + ε k ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hρk_int.const_mul _)
          (Eventually.of_forall fun v => mul_nonneg (by positivity) (hρk_nn k v)),
        integral_const_mul, hρk_mass k, mul_one]
    have hfish_k_meas : Measurable (fish_k k) := by
      have hgrad_k : Continuous (gradient (hk k)) :=
        (InnerProductSpace.toDual ℝ V).symm.continuous.comp ((hhk_cd k).continuous_fderiv (by simp))
      exact Measurable.ite ((hhk_cd k).continuous.measurable (measurableSet_singleton 0))
        measurable_const ((hgrad_k.norm.pow 2).measurable.div (hhk_cd k).continuous.measurable)
    have hfish_k_nn : ∀ v : V, 0 ≤ fish_k k v := fun v => by
      dsimp only [fish_k]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (hhk_nn k v)
    have hlint_fish_le : (∫⁻ v : V, ENNReal.ofReal (stdGaussianPDFReal v * fish_k k v)) ≤
        ENNReal.ofReal ((1 + ε k) * (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) + (ε k + ε k ^ 2)) := by
      calc
        (∫⁻ v : V, ENNReal.ofReal (stdGaussianPDFReal v * fish_k k v))
            ≤ ∫⁻ v : V, (ENNReal.ofReal (1 + ε k) * quadraticAction (ρk k v).toNNReal (Sk k v) +
                ENNReal.ofReal ((ε k + ε k ^ 2) * ρk k v)) := lintegral_mono (hfish_k_pt k)
        _ = ENNReal.ofReal (1 + ε k) * (∫⁻ v : V, quadraticAction (ρk k v).toNNReal (Sk k v)) +
              ∫⁻ v : V, ENNReal.ofReal ((ε k + ε k ^ 2) * ρk k v) := by
          rw [lintegral_add_right _ (hρk_cd k |>.continuous.measurable.const_mul _ |>.ennreal_ofReal),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (1 + ε k) * (∫⁻ v : V, ∫⁻ y : V, ENNReal.ofReal (mk k y) *
                quadraticAction (ρ (v - y)).toNNReal (S (v - y))) +
              ENNReal.ofReal (ε k + ε k ^ 2) := by
          rw [hlint_ρk]
          gcongr with v
          exact (hconv_S k).2.2 v
        _ ≤ ENNReal.ofReal (1 + ε k) * ENNReal.ofReal (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) +
              ENNReal.ofReal (ε k + ε k ^ 2) := by
          gcongr
        _ = ENNReal.ofReal ((1 + ε k) * (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) + (ε k + ε k ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hfish_vol_int : Integrable (fun v : V => stdGaussianPDFReal v * fish_k k v) volume :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_stdGaussianPDFReal.mul hfish_k_meas).aestronglyMeasurable)
        (Eventually.of_forall fun v => mul_nonneg (stdGaussianPDFReal_nonneg v) (hfish_k_nn v))).mp
        (lt_of_le_of_lt hlint_fish_le ENNReal.ofReal_lt_top).ne
    have hreal_bd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_fish_le
    rw [← ofReal_integral_eq_lintegral_ofReal hfish_vol_int
        (Eventually.of_forall fun v => mul_nonneg (stdGaussianPDFReal_nonneg v) (hfish_k_nn v)),
      ENNReal.toReal_ofReal (integral_nonneg fun v =>
        mul_nonneg (stdGaussianPDFReal_nonneg v) (hfish_k_nn v)),
      ENNReal.toReal_ofReal (by positivity)] at hreal_bd
    rw [integral_stdGaussian_eq (fish_k k)]
    simpa only [smul_eq_mul] using hreal_bd
  -- Apply Stage 2 to `hk k` and bound `W₂(ηk k, η) ≤ ENNReal.ofReal (ε k)`
  let ηk_meas : ℕ → Measure V := fun k => κ.withDensity (fun v => ENNReal.ofReal (hk k v))
  let ηk : ℕ → ProbabilityMeasure V := fun k =>
    ⟨ηk_meas k, isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall (hhk_nn k)) (hhk_mass k)⟩
  let κm : ℕ → ProbabilityMeasure V := fun k =>
    ⟨volume.withDensity (fun y => ENNReal.ofReal (mk k y)),
      isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall (hmk_nn k)) (hmk_mass k)⟩
  have hηk_conv_eq (k : ℕ) : (ηk k : Measure V) =
      (((η.prod (κm k)).map (fun p : V × V => p.1 + p.2) : ProbabilityMeasure V) : Measure V) := by
    let add_fn : V × V → V := fun p => p.1 + p.2
    have hadd_m : Measurable add_fn := measurable_fst.add measurable_snd
    refine Measure.ext fun s hs => ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hadd_m hs,
      ProbabilityMeasure.toMeasure_prod,
      ← lintegral_indicator_one (hs.preimage hadd_m),
      lintegral_prod_symm _ (measurable_one.indicator (hs.preimage hadd_m)).aemeasurable]
    have hκm_dens : (κm k : Measure V) = volume.withDensity (fun y => ENNReal.ofReal (mk k y)) := rfl
    have hη_dens : (η : Measure V) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
      change κ.withDensity (fun x => ENNReal.ofReal (h x)) = _
      dsimp only [κ]
      rw [stdGaussian_eq_withDensity, ← withDensity_mul _
        measurable_stdGaussianPDFReal.ennreal_ofReal hh_m.ennreal_ofReal]
      refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [ρ]
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg x)]
    rw [hκm_dens, hη_dens, lintegral_withDensity_eq_lintegral_mul₀
      ((hmk_cd k).continuous.measurable.ennreal_ofReal.aemeasurable)
      (Measurable.lintegral_prod_left' (measurable_one.indicator (hs.preimage hadd_m))).aemeasurable]
    dsimp only [add_fn]
    have hstep1 (y : V) :
        (∫⁻ x : V, ((fun p : V × V => p.1 + p.2) ⁻¹' s).indicator (1 : V × V → ℝ≥0∞) (x, y)
            ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
          ∫⁻ z : V, s.indicator 1 z * ENNReal.ofReal (ρ (z - y)) := by
      have hind : (fun x : V => ((fun p : V × V => p.1 + p.2) ⁻¹' s).indicator (1 : V × V → ℝ≥0∞) (x, y)) =
          fun x : V => s.indicator (1 : V → ℝ≥0∞) (x + y) := rfl
      have hwd : (∫⁻ x : V, s.indicator (1 : V → ℝ≥0∞) (x + y)
            ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
          ∫⁻ x : V, ENNReal.ofReal (ρ x) * s.indicator 1 (x + y) :=
        lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.ennreal_ofReal.aemeasurable
          ((measurable_one.indicator hs).comp (measurable_id.add_const y)).aemeasurable
      rw [hind, hwd]
      have hsub := (measurePreserving_sub_right (volume : Measure V) y).lintegral_comp_emb
        (Homeomorph.subRight y).measurableEmbedding
        (fun x : V => ENNReal.ofReal (ρ x) * s.indicator 1 (x + y))
      rw [← hsub]
      refine lintegral_congr fun z => ?_
      rw [sub_add_cancel, mul_comm]
    have hrhs1 : (∫⁻ y : V, ENNReal.ofReal (mk k y) *
          ∫⁻ x : V, ((fun p : V × V => p.1 + p.2) ⁻¹' s).indicator (1 : V × V → ℝ≥0∞) (x, y)
            ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
        ∫⁻ y : V, ENNReal.ofReal (mk k y) * ∫⁻ z : V, s.indicator 1 z * ENNReal.ofReal (ρ (z - y)) :=
      lintegral_congr fun y => congrArg _ (hstep1 y)
    simp_rw [Pi.mul_apply]
    rw [hrhs1]
    have hswap : (∫⁻ y : V, ENNReal.ofReal (mk k y) *
          ∫⁻ z : V, s.indicator 1 z * ENNReal.ofReal (ρ (z - y))) =
        ∫⁻ z : V, ∫⁻ y : V, ENNReal.ofReal (mk k y) *
          (s.indicator 1 z * ENNReal.ofReal (ρ (z - y))) := by
      have hm1 : Measurable (fun y : V => ENNReal.ofReal (mk k y)) :=
        (hmk_cd k).continuous.measurable.ennreal_ofReal
      have hm2 : Measurable (fun p : V × V => s.indicator 1 p.2 * ENNReal.ofReal (ρ (p.2 - p.1))) :=
        ((measurable_one.indicator hs).comp measurable_snd).mul
          ((hρ_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
      calc
        (∫⁻ y : V, ENNReal.ofReal (mk k y) * ∫⁻ z : V, s.indicator 1 z * ENNReal.ofReal (ρ (z - y)))
            = ∫⁻ y : V, ∫⁻ z : V, ENNReal.ofReal (mk k y) * (s.indicator 1 z * ENNReal.ofReal (ρ (z - y))) := by
          refine lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ z : V, ∫⁻ y : V, ENNReal.ofReal (mk k y) * (s.indicator 1 z * ENNReal.ofReal (ρ (z - y))) :=
          lintegral_lintegral_swap ((hm1.comp measurable_fst).mul hm2).aemeasurable
    rw [hswap]
    have hηk_dens : (ηk k : Measure V) = volume.withDensity (fun z => ENNReal.ofReal (ρk k z)) := by
      change κ.withDensity (fun z => ENNReal.ofReal (hk k z)) = _
      dsimp only [κ]
      rw [stdGaussian_eq_withDensity, ← withDensity_mul _
        measurable_stdGaussianPDFReal.ennreal_ofReal (hhk_cd k).continuous.measurable.ennreal_ofReal]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [hk]
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg z),
        mul_div_cancel₀ _ (stdGaussianPDFReal_pos z).ne']
    rw [hηk_dens, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun z => ?_
    have hz_eq : (∫⁻ y : V, ENNReal.ofReal (mk k y) * (s.indicator 1 z * ENNReal.ofReal (ρ (z - y)))) =
        s.indicator 1 z * ENNReal.ofReal (ρk k z) := by
      have hpull : (fun y : V => ENNReal.ofReal (mk k y) * (s.indicator 1 z * ENNReal.ofReal (ρ (z - y)))) =
          fun y => s.indicator 1 z * ENNReal.ofReal (mk k y * ρ (z - y)) := by
        funext y
        rw [ENNReal.ofReal_mul (hmk_nn k y)]
        ring
      have hρ_at : Integrable (fun y : V => mk k y * ρ (z - y)) volume := by
        simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
          (hconv_S k).1 z
      rw [hpull, lintegral_const_mul' _ _ (by by_cases hz : z ∈ s <;> simp [hz]),
        ← ofReal_integral_eq_lintegral_ofReal hρ_at
          (Eventually.of_forall fun y => mul_nonneg (hmk_nn k y) (hρ_nn (z - y)))]
      rfl
    have h_ind : s.indicator (fun a => ENNReal.ofReal (ρk k a)) z =
        ENNReal.ofReal (ρk k z) * s.indicator 1 z := by
      by_cases hz : z ∈ s <;> simp [hz]
    rw [h_ind, hz_eq, mul_comm]
  have hW_k_η_le (k : ℕ) : wasserstein 2 (ηk k) η ≤ ENNReal.ofReal (ε k) := by
    have hsub : ηk k = (η.prod (κm k)).map (fun p : V × V => p.1 + p.2) :=
      Subtype.ext (hηk_conv_eq k)
    rw [hsub]
    refine wasserstein_two_add_convolution_le η (κm k) (hε_pos k).le ?_
    change ∀ᵐ y ∂volume.withDensity (fun y => ENNReal.ofReal (mk k y)), ‖y‖ ≤ ε k
    refine ae_withDensity_iff ((hmk_cd k).continuous.measurable.ennreal_ofReal) |>.mpr ?_
    refine Eventually.of_forall fun y hy => ?_
    by_contra hlt
    rw [not_le] at hlt
    exact hy (by simp [hmk_out k hlt.le])
  have hW_k_η_tend : Tendsto (fun k => wasserstein 2 (ηk k) η) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k => ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hε_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ => zero_le) hW_k_η_le
  have hweak_conv : Tendsto ηk atTop (𝓝 η) :=
    tendsto_of_tendsto_wasserstein (by norm_num) hW_k_η_tend
  have hκ2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ) < ⊤ := lintegral_eNorm_sq_stdGaussian_lt_top
  have hκ_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(κ_pm : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂κ) < ⊤
    convert hκ2 using 3
    rw [edist_zero_left]
    rfl
  have hη_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(η : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂η_meas) < ⊤
    have hsupp_η : ∀ᵐ v ∂η_meas, edist (0 : V) v ^ (2 : ℝ) ≤ ENNReal.ofReal ((max R 0) ^ 2) := by
      change ∀ᵐ v ∂κ.withDensity (fun v => ENNReal.ofReal (h v)), _
      refine (ae_withDensity_iff hh_m.ennreal_ofReal).mpr (Eventually.of_forall fun v hv => ?_)
      have hv_bd : ‖v‖ ≤ max R 0 := by
        by_contra hlt
        rw [not_le] at hlt
        exact hv (by simp [hsupp v (lt_of_le_of_lt (le_max_left R 0) hlt)])
      have heq : edist (0 : V) v ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [edist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
        rfl
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    calc
      (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂η_meas)
          ≤ ∫⁻ _ : V, ENNReal.ofReal ((max R 0) ^ 2) ∂η_meas := lintegral_mono_ae hsupp_η
      _ = ENNReal.ofReal ((max R 0) ^ 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hηk_mom2 (k : ℕ) : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(ηk k : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂ηk_meas k) < ⊤
    have : IsProbabilityMeasure (ηk_meas k) := (ηk k).prop
    have hsupp_k : ∀ᵐ v ∂ηk_meas k,
        edist (0 : V) v ^ (2 : ℝ) ≤ ENNReal.ofReal ((max R 0 + ε k) ^ 2) := by
      change ∀ᵐ v ∂κ.withDensity (fun v => ENNReal.ofReal (hk k v)), _
      refine (ae_withDensity_iff (hhk_cd k).continuous.measurable.ennreal_ofReal).mpr
        (Eventually.of_forall fun v hv => ?_)
      have hv_bd : ‖v‖ ≤ max R 0 + ε k := by
        by_contra hlt
        rw [not_le] at hlt
        exact hv (by simp [hhk_supp k v hlt])
      have heq : edist (0 : V) v ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [edist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
        rfl
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    calc
      (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂ηk_meas k)
          ≤ ∫⁻ _ : V, ENNReal.ofReal ((max R 0 + ε k) ^ 2) ∂ηk_meas k := lintegral_mono_ae hsupp_k
      _ = ENNReal.ofReal ((max R 0 + ε k) ^ 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hW_k_η_lt (k : ℕ) : wasserstein 2 (ηk k) η ≠ ⊤ :=
    (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηk_mom2 k) hη_mom2).ne
  have hW_k_η_toReal : Tendsto (fun k => (wasserstein 2 (ηk k) η).toReal) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞).toReal = 0 := rfl
    rw [← h0]
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hW_k_η_tend
  have hW_κ_tend : Tendsto (fun k => (wasserstein 2 (ηk k) κ_pm).toReal) atTop
      (𝓝 (wasserstein 2 η κ_pm).toReal) := by
    have hη_lt : wasserstein 2 η κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) hη_mom2 hκ_mom2).ne
    have hηk_lt (k : ℕ) : wasserstein 2 (ηk k) κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηk_mom2 k) hκ_mom2).ne
    have hdiff_le (k : ℕ) : |(wasserstein 2 (ηk k) κ_pm).toReal - (wasserstein 2 η κ_pm).toReal| ≤
        (wasserstein 2 (ηk k) η).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_k_η_lt k, hη_lt⟩)
        (wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) (ηk k) η κ_pm)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_k_η_lt k, hηk_lt k⟩)
        (by simpa only [wasserstein_comm 2 η (ηk k)] using
          wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) η (ηk k) κ_pm)
      rw [ENNReal.toReal_add (hW_k_η_lt k) hη_lt] at h1
      rw [ENNReal.toReal_add (hW_k_η_lt k) (hηk_lt k)] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_k_η_toReal
      (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hdiff_le k)
  let I_weak : ℝ := 4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ
  let I_k_bd : ℕ → ℝ := fun k => (1 + ε k) * I_weak + (ε k + ε k ^ 2)
  have hI_k_tend : Tendsto I_k_bd atTop (𝓝 I_weak) := by
    have h1 : Tendsto (fun k => (1 + ε k) * I_weak + (ε k + ε k ^ 2)) atTop
        (𝓝 ((1 + 0) * I_weak + (0 + 0 ^ 2))) :=
      ((tendsto_const_nhds.add hε_tend).mul_const I_weak).add (hε_tend.add (hε_tend.pow 2))
    simpa only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
  have hsmooth (k : ℕ) : klDiv (ηk_meas k) κ ≠ ⊤ ∧
      (klDiv (ηk_meas k) κ).toReal ≤
        (wasserstein 2 (ηk k) κ_pm).toReal * Real.sqrt (I_k_bd k) -
          (1 / 2 : ℝ) * (wasserstein 2 (ηk k) κ_pm).toReal ^ 2 := by
    obtain ⟨hkl, hle⟩ := gaussian_hwi_smooth_compact (hhk_cd k) (hhk_nn k) (hhk_supp k) (hhk_mass k)
    refine ⟨hkl, hle.trans ?_⟩
    have hsqrt_le : Real.sqrt (∫ v : V, fish_k k v ∂κ) ≤ Real.sqrt (I_k_bd k) :=
      Real.sqrt_le_sqrt (hfish_k_int_bd k)
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le
      (ENNReal.toReal_nonneg (a := wasserstein 2 (ηk k) κ_pm))
    linarith
  let B_rhs : ℝ := (wasserstein 2 η κ_pm).toReal * Real.sqrt I_weak -
    (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2
  let Bn : ℕ → ℝ := fun k => (wasserstein 2 (ηk k) κ_pm).toReal * Real.sqrt (I_k_bd k) -
    (1 / 2 : ℝ) * (wasserstein 2 (ηk k) κ_pm).toReal ^ 2
  have hBn_tend : Tendsto Bn atTop (𝓝 B_rhs) :=
    (hW_κ_tend.mul hI_k_tend.sqrt).sub ((hW_κ_tend.pow 2).const_mul (1 / 2 : ℝ))
  have hB_nn : 0 ≤ B_rhs :=
    ge_of_tendsto hBn_tend (Eventually.of_forall fun k => ENNReal.toReal_nonneg.trans (hsmooth k).2)
  let B : ℝ := B_rhs + 1
  have hB_pos : 0 ≤ B := by linarith
  have hkl_ev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal B := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B))] with k hkB
    rw [← ENNReal.ofReal_toReal (hsmooth k).1]
    exact ENNReal.ofReal_le_ofReal ((hsmooth k).2.trans hkB.le)
  obtain ⟨hη_kl_ne_top, hlim_kl⟩ := klDiv_ne_top_and_le_liminf_of_withDensity κ hh_m
    (Eventually.of_forall hh0) hmass ηk η rfl hweak_conv hB_pos
    (liminf_le_of_frequently_le' hkl_ev.frequently)
  refine ⟨hη_kl_ne_top, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hfev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal (B_rhs + δ) := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B_rhs + δ))] with k hkδ
    rw [← ENNReal.ofReal_toReal (hsmooth k).1]
    exact ENNReal.ofReal_le_ofReal ((hsmooth k).2.trans hkδ.le)
  have hkle : klDiv η_meas κ ≤ ENNReal.ofReal (B_rhs + δ) :=
    hlim_kl.trans (liminf_le_of_frequently_le' hfev.frequently)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

end CompactWeakGaussianHWI

section GeneralGaussianHWI

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma gaussian_cutoff_seq_exists
    {h : V → ℝ} (hh_m : Measurable h) (hh0 : ∀ᵐ v ∂stdGaussian V, 0 ≤ h v)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    {G : V → V}
    (hG : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (h v)) G)
    (hG_mem : MemLp G 2 (stdGaussian V)) :
    let κ : Measure V := stdGaussian V
    let r : V → ℝ := fun v => max (h v) 0
    ∃ (hk_n : ℕ → V → ℝ) (Gk_n : ℕ → V → V),
      (∀ k, Measurable (hk_n k) ∧ (∀ v, 0 ≤ hk_n k v) ∧
        (∃ R_k : ℝ, ∀ v : V, R_k < ‖v‖ → hk_n k v = 0) ∧
        (∫ v : V, hk_n k v ∂κ) = 1 ∧
        HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
          (fun v => Real.sqrt (hk_n k v)) (Gk_n k) ∧
        MemLp (Gk_n k) 2 κ) ∧
      (∀ k v, |hk_n k v - r v| ≤ 3 * r v) ∧
      (∀ v, Tendsto (fun k => |hk_n k v - r v|) atTop (𝓝 0)) ∧
      Tendsto (fun k => ∫ v : V, |hk_n k v - r v| ∂κ) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) atTop (𝓝 (∫ v : V, ‖G v‖ ^ 2 ∂κ)) := by
  intro κ r
  have hr_m : Measurable r := hh_m.max measurable_const
  have hr0 : ∀ v : V, 0 ≤ r v := fun v => le_max_right _ _
  have hre : r =ᵐ[κ] h := hh0.mono fun v hv => max_eq_left hv
  have hr_int : Integrable r κ := (integrable_of_integral_eq_one hmass).congr hre.symm
  have hr_mass : (∫ v : V, r v ∂κ) = 1 := by rw [integral_congr_ae hre, hmass]
  have hsqrt_eq (v : V) : Real.sqrt (r v) = Real.sqrt (h v) := by
    dsimp only [r]
    by_cases hv : 0 ≤ h v
    · rw [max_eq_left hv]
    · rw [not_le] at hv
      rw [max_eq_right hv.le, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hv.le]
  have hsqrt_mem : MemLp (fun v : V => Real.sqrt (h v)) 2 κ := by
    refine (memLp_two_iff_integrable_sq hh_m.sqrt.aestronglyMeasurable).mpr ?_
    exact hr_int.congr (Eventually.of_forall fun v => by
      dsimp only
      rw [← hsqrt_eq v, Real.sq_sqrt (hr0 v)])
  let ψ : ContDiffBump (0 : V) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hcut := hG.compact_cutoff_approximation_two hsqrt_mem hG_mem ψ
  have hgn_tend := hG.integral_norm_sq_compact_cutoff_gradient_tendsto hsqrt_mem hG_mem ψ
  let χ : ℕ → V → ℝ := fun n v => ψ ((1 / ((n : ℝ) + 1)) • v)
  let un : ℕ → V → ℝ := fun n v => χ n v * Real.sqrt (h v)
  let Gn : ℕ → V → V := fun n v => χ n v • G v +
    Real.sqrt (h v) • (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ (χ n) v).comp (ContinuousLinearMap.id ℝ V))
  have hun_sq (n : ℕ) (v : V) : un n v ^ 2 = χ n v ^ 2 * r v := by
    dsimp only [un]
    rw [mul_pow, ← hsqrt_eq v, Real.sq_sqrt (hr0 v)]
  have hun_nn (n : ℕ) (v : V) : 0 ≤ un n v :=
    mul_nonneg ((hcut.1 n).2.2.1 v).1 (Real.sqrt_nonneg _)
  let c : ℕ → ℝ := fun n => ∫ v : V, un n v ^ 2 ∂κ
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    rw [← hr_mass]
    refine tendsto_integral_of_dominated_convergence r
      (fun n => (hcut.1 n).2.2.2.2.2.2.1.aestronglyMeasurable.pow 2) hr_int
      (fun n => Eventually.of_forall fun v => ?_) ?_
    · rw [hun_sq n v, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr0 v))]
      have hχ01 := (hcut.1 n).2.2.1 v
      have hsq1 : χ n v ^ 2 ≤ 1 := by nlinarith [hχ01.1, hχ01.2]
      calc
        χ n v ^ 2 * r v ≤ 1 * r v := mul_le_mul_of_nonneg_right hsq1 (hr0 v)
        _ = r v := one_mul _
    · refine Eventually.of_forall fun v => ?_
      have hev := hcut.2.1 v
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      dsimp only
      rw [hun_sq n v]
      change r v = ψ ((1 / ((n : ℝ) + 1)) • v) ^ 2 * r v
      change ψ ((1 / ((n : ℝ) + 1)) • v) = 1 at hn
      rw [hn, one_pow, one_mul]
  obtain ⟨N₀, hN₀⟩ := (hc_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
  have hc_pos (k : ℕ) : 0 < c (N₀ + k) := by linarith [hN₀ (N₀ + k) (Nat.le_add_right N₀ k)]
  let hk_n : ℕ → V → ℝ := fun k v => (c (N₀ + k))⁻¹ * un (N₀ + k) v ^ 2
  let Gk_n : ℕ → V → V := fun k v => (Real.sqrt (c (N₀ + k)))⁻¹ • Gn (N₀ + k) v
  have hbd3_pf : ∀ k v, |hk_n k v - r v| ≤ 3 * r v := fun k v => by
    dsimp only [hk_n]
    rw [hun_sq (N₀ + k) v]
    have hck_ge : 1 / 2 ≤ c (N₀ + k) := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    have hck_inv_le : (c (N₀ + k))⁻¹ ≤ 2 := by
      have h_inv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hck_ge
      linarith
    have hχ01 := (hcut.1 (N₀ + k)).2.2.1 v
    have hsq1 : χ (N₀ + k) v ^ 2 ≤ 1 := by nlinarith [hχ01.1, hχ01.2]
    have h0_le : 0 ≤ (c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) :=
      mul_nonneg (inv_nonneg.mpr (hc_pos k).le) (mul_nonneg (sq_nonneg _) (hr0 v))
    have hle2 : (c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) ≤ 2 * r v := by
      calc
        (c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) ≤ 2 * (1 * r v) :=
          mul_le_mul hck_inv_le (mul_le_mul_of_nonneg_right hsq1 (hr0 v))
            (mul_nonneg (sq_nonneg _) (hr0 v)) (by norm_num)
        _ = 2 * r v := by ring
    exact abs_sub_le_iff.mpr ⟨by linarith [hr0 v], by linarith [hr0 v]⟩
  have hinv_tend : Tendsto (fun k : ℕ => (c (N₀ + k))⁻¹) atTop (𝓝 1) := by
    have hcomp_t : Tendsto (fun k : ℕ => c (k + N₀)) atTop (𝓝 1) :=
      hc_tend.comp (tendsto_add_atTop_nat N₀)
    have hcomp_t' : Tendsto (fun k : ℕ => c (N₀ + k)) atTop (𝓝 1) := by
      simpa only [Nat.add_comm] using hcomp_t
    simpa only [inv_one] using hcomp_t'.inv₀ one_ne_zero
  have hpt_tend : ∀ v : V, Tendsto (fun k => |hk_n k v - r v|) atTop (𝓝 0) := fun v => by
    have hev : ∀ᶠ k in atTop, χ (N₀ + k) v = 1 :=
      ((tendsto_add_atTop_nat N₀).eventually (hcut.2.1 v)).mono fun k hk => by
        simpa only [Nat.add_comm] using hk
    have hlim : Tendsto (fun k => (c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) - r v) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => χ (N₀ + k) v ^ 2 * r v) atTop (𝓝 (r v)) := by
        refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
        change r v = χ (N₀ + k) v ^ 2 * r v
        rw [hk, one_pow, one_mul]
      have h2 : Tendsto (fun k => (c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) - r v) atTop
          (𝓝 (1 * r v - r v)) :=
        (hinv_tend.mul h1).sub (tendsto_const_nhds (x := r v))
      rw [one_mul, sub_self] at h2
      exact h2
    have habs : Tendsto (fun k => |(c (N₀ + k))⁻¹ * (χ (N₀ + k) v ^ 2 * r v) - r v|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hlim.abs
    refine habs.congr fun k => ?_
    dsimp only [hk_n]
    rw [hun_sq (N₀ + k) v]
  refine ⟨hk_n, Gk_n, ?_, hbd3_pf, hpt_tend, ?_, ?_⟩
  · intro k
    have hp := hcut.1 (N₀ + k)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact measurable_const.mul ((hp.1.continuous.measurable.mul hh_m.sqrt).pow_const 2)
    · intro v; exact mul_nonneg (inv_nonneg.mpr (hc_pos k).le) (sq_nonneg _)
    · have hbd : Bornology.IsBounded (tsupport (un (N₀ + k))) := hp.2.2.2.1.isCompact.isBounded
      obtain ⟨R_k, hR_k⟩ := hbd.subset_closedBall (0 : V)
      refine ⟨max R_k 0, fun v hv => ?_⟩
      have hv_not : v ∉ Function.support (un (N₀ + k)) := fun hmem =>
        (not_le_of_gt (lt_of_le_of_lt (le_max_left R_k 0) hv))
          (mem_closedBall_zero_iff.mp (hR_k (subset_tsupport _ hmem)))
      have hu0 : un (N₀ + k) v = 0 := by
        simpa only [Function.mem_support, not_not] using hv_not
      simp [hk_n, hu0]
    · have hi : Integrable (fun v : V => un (N₀ + k) v ^ 2) κ :=
        hp.2.2.2.2.2.2.1.integrable_sq
      change (∫ v : V, (c (N₀ + k))⁻¹ * un (N₀ + k) v ^ 2 ∂κ) = 1
      rw [integral_const_mul]
      exact inv_mul_cancel₀ (hc_pos k).ne'
    · have hsqrt_hk : (fun v : V => Real.sqrt (hk_n k v)) =
          fun v : V => (Real.sqrt (c (N₀ + k)))⁻¹ * un (N₀ + k) v := by
        funext v
        dsimp only [hk_n]
        rw [Real.sqrt_mul (inv_nonneg.mpr (hc_pos k).le),
          Real.sqrt_sq (hun_nn (N₀ + k) v), Real.sqrt_inv]
      rw [hsqrt_hk]
      have hmul := hp.2.2.2.2.2.1.mul_smooth (contDiff_const (c := (Real.sqrt (c (N₀ + k)))⁻¹))
      refine hmul.congr_ae (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun v => ?_)
      dsimp only [Gk_n]
      rw [fderiv_const_apply, ContinuousLinearMap.zero_comp, map_zero, smul_zero, add_zero]
    · convert hp.2.2.2.2.2.2.2.const_smul (Real.sqrt (c (N₀ + k)))⁻¹ using 1
  · have ht_0 := tendsto_integral_of_dominated_convergence
      (F := fun k v => |hk_n k v - r v|) (f := fun _ : V => (0 : ℝ))
      (fun v => 3 * r v) (fun k => ?_)
      (hr_int.const_mul 3) (fun k => Eventually.of_forall fun v => ?_) (Eventually.of_forall hpt_tend)
    · simpa only [integral_zero] using ht_0
    · exact ((measurable_const.mul
        ((hcut.1 (N₀ + k)).1.continuous.measurable.mul hh_m.sqrt |>.pow_const 2)).sub
        hr_m).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hbd3_pf k v
  · have hgn_shift : Tendsto (fun k : ℕ => ∫ v : V, ‖Gn (N₀ + k) v‖ ^ 2 ∂κ) atTop
        (𝓝 (∫ v : V, ‖G v‖ ^ 2 ∂κ)) := by
      simpa only [Function.comp_def, Nat.add_comm] using hgn_tend.comp (tendsto_add_atTop_nat N₀)
    have hc_shift : Tendsto (fun k : ℕ => (c (N₀ + k))⁻¹) atTop (𝓝 1) := by
      have hc' : Tendsto (fun k : ℕ => c (N₀ + k)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Nat.add_comm] using hc_tend.comp (tendsto_add_atTop_nat N₀)
      simpa only [inv_one] using hc'.inv₀ one_ne_zero
    have heq (k : ℕ) : (∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) =
        (c (N₀ + k))⁻¹ * ∫ v : V, ‖Gn (N₀ + k) v‖ ^ 2 ∂κ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [Gk_n]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (hc_pos k).le]
    simp_rw [heq]
    simpa only [one_mul] using hc_shift.mul hgn_shift

/-- **Stage 4a (`gaussian_lsi`)**: Gaussian logarithmic Sobolev inequality under a
weak velocity gradient `G ∈ L²(stdGaussian V)` of `√h`, with no extra smoothness or
second-moment assumptions. -/
theorem gaussian_lsi
    {h : V → ℝ} (hh_m : Measurable h) (hh0 : ∀ᵐ v ∂stdGaussian V, 0 ≤ h v)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    {G : V → V}
    (hG : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (h v)) G)
    (hG_mem : MemLp G 2 (stdGaussian V)) :
    let κ : Measure V := stdGaussian V
    let η_meas : Measure V := κ.withDensity (fun v => ENNReal.ofReal (h v))
    klDiv η_meas κ ≠ ⊤ ∧
      (klDiv η_meas κ).toReal ≤ 2 * ∫ v : V, ‖G v‖ ^ 2 ∂κ := by
  intro κ η_meas
  let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
  let η : ProbabilityMeasure V := ⟨η_meas, isProbabilityMeasure_withDensity_ofReal hh0 hmass⟩
  obtain ⟨hk_n, Gk_n, hprops, _hbd3, _hpt_tend, hl1_tend, hG_tend⟩ :=
    gaussian_cutoff_seq_exists hh_m hh0 hmass hG hG_mem
  let ηk_meas : ℕ → Measure V := fun k => κ.withDensity (fun v => ENNReal.ofReal (hk_n k v))
  let ηk : ℕ → ProbabilityMeasure V := fun k =>
    ⟨ηk_meas k, isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall (hprops k).2.1) (hprops k).2.2.2.1⟩
  have hcomp (k : ℕ) : klDiv (ηk_meas k) κ ≠ ⊤ ∧
      (klDiv (ηk_meas k) κ).toReal ≤ 2 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ := by
    obtain ⟨R_k, hR_k⟩ := (hprops k).2.2.1
    obtain ⟨hkl, hle⟩ := gaussian_hwi_compact_weak (hprops k).1 (hprops k).2.1 hR_k
      (hprops k).2.2.2.1 (hprops k).2.2.2.2.1 (hprops k).2.2.2.2.2
    refine ⟨hkl, hle.trans ?_⟩
    have hq : (wasserstein 2 (ηk k) κ_pm).toReal * Real.sqrt (4 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) -
        (1 / 2 : ℝ) * (wasserstein 2 (ηk k) κ_pm).toReal ^ 2 ≤
        2 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ := by
      have hsq := sq_nonneg
        ((wasserstein 2 (ηk k) κ_pm).toReal - Real.sqrt (4 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ))
      rw [sub_sq, Real.sq_sqrt (by positivity)] at hsq
      linarith
    linarith
  have hweak_conv : Tendsto ηk atTop (𝓝 η) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hη_r : (η : Measure V) = κ.withDensity (fun v => ENNReal.ofReal (max (h v) 0)) := by
      refine withDensity_congr_ae (hh0.mono fun v hv => ?_)
      dsimp only
      rw [max_eq_left hv]
    have hint_η (g : V → ℝ) (hg_m : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hg_mass : ∫ v, g v ∂κ = 1) :
        (∫ v : V, f v ∂(κ.withDensity (fun v => ENNReal.ofReal (g v)))) =
          ∫ v : V, g v * f v ∂κ := by
      have hi : Integrable g κ := integrable_of_integral_eq_one hg_mass
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg0 v), smul_eq_mul]
    have h_diff_le (k : ℕ) :
        |∫ v : V, f v ∂(ηk k : Measure V) - ∫ v : V, f v ∂(η : Measure V)| ≤
          ‖f‖ * ∫ v : V, |hk_n k v - max (h v) 0| ∂κ := by
      have hf_int_k : Integrable (fun v : V => hk_n k v * f v) κ :=
        ((integrable_of_integral_eq_one (hprops k).2.2.2.1).bdd_mul
          f.continuous.measurable.aestronglyMeasurable
          (Eventually.of_forall fun v => f.norm_coe_le_norm v)).congr
          (Eventually.of_forall fun v => mul_comm _ _)
      have hr_int : Integrable (fun v : V => max (h v) 0 * f v) κ :=
        (((integrable_of_integral_eq_one hmass).congr (hh0.mono fun v hv => (max_eq_left hv).symm)).bdd_mul
          f.continuous.measurable.aestronglyMeasurable
          (Eventually.of_forall fun v => f.norm_coe_le_norm v)).congr
          (Eventually.of_forall fun v => mul_comm _ _)
      have heq_k : (∫ v : V, f v ∂(ηk k : Measure V)) = ∫ v : V, hk_n k v * f v ∂κ :=
        hint_η (hk_n k) (hprops k).1 (hprops k).2.1 (hprops k).2.2.2.1
      have heq_η : (∫ v : V, f v ∂(η : Measure V)) = ∫ v : V, max (h v) 0 * f v ∂κ := by
        rw [hη_r]
        exact hint_η (fun v => max (h v) 0) (hh_m.max measurable_const)
          (fun _ => le_max_right _ _) (by rw [integral_congr_ae (hh0.mono fun v hv => max_eq_left hv), hmass])
      rw [heq_k, heq_η, ← integral_sub hf_int_k hr_int]
      calc
        |∫ v : V, hk_n k v * f v - max (h v) 0 * f v ∂κ|
            ≤ ∫ v : V, ‖hk_n k v * f v - max (h v) 0 * f v‖ ∂κ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun v : V => hk_n k v * f v - max (h v) 0 * f v)
        _ ≤ ∫ v : V, ‖f‖ * |hk_n k v - max (h v) 0| ∂κ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((((integrable_of_integral_eq_one (hprops k).2.2.2.1).sub
              ((integrable_of_integral_eq_one hmass).congr (hh0.mono fun v hv => (max_eq_left hv).symm))).abs).const_mul
              ‖f‖)
            (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm v)
            (abs_nonneg _)
        _ = ‖f‖ * ∫ v : V, |hk_n k v - max (h v) 0| ∂κ := integral_const_mul _ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrhs_t : Tendsto (fun k : ℕ => ‖f‖ * ∫ v : V, |hk_n k v - max (h v) 0| ∂κ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hl1_tend.const_mul ‖f‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_t
      (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact h_diff_le k)
  let I_lim : ℝ := 2 * ∫ v : V, ‖G v‖ ^ 2 ∂κ
  have hItend : Tendsto (fun k : ℕ => 2 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) atTop (𝓝 I_lim) :=
    hG_tend.const_mul 2
  have hInn : 0 ≤ I_lim := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  let B : ℝ := I_lim + 1
  have hB : 0 ≤ B := by linarith
  have hkl_ev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal B := by
    filter_upwards [hItend.eventually (gt_mem_nhds (by linarith : I_lim < B))] with k hkB
    rw [← ENNReal.ofReal_toReal (hcomp k).1]
    exact ENNReal.ofReal_le_ofReal ((hcomp k).2.trans hkB.le)
  obtain ⟨hη_kl_ne_top, hlim_kl⟩ := klDiv_ne_top_and_le_liminf_of_withDensity κ hh_m hh0 hmass
    ηk η rfl hweak_conv hB (liminf_le_of_frequently_le' hkl_ev.frequently)
  refine ⟨hη_kl_ne_top, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hfev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal (I_lim + δ) := by
    filter_upwards [hItend.eventually (gt_mem_nhds (by linarith : I_lim < I_lim + δ))] with k hkδ
    rw [← ENNReal.ofReal_toReal (hcomp k).1]
    exact ENNReal.ofReal_le_ofReal ((hcomp k).2.trans hkδ.le)
  have hkle : klDiv η_meas κ ≤ ENNReal.ofReal (I_lim + δ) :=
    hlim_kl.trans (liminf_le_of_frequently_le' hfev.frequently)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

/-- Finite relative entropy with respect to `stdGaussian V` implies finite second moment
of the weighted density, via the exponential-moment inequality in `EntropyMoment`. -/
theorem integrable_norm_sq_mul_of_klDiv_stdGaussian_ne_top
    {h : V → ℝ} (hh_m : AEMeasurable h (stdGaussian V))
    (hh0 : ∀ᵐ v ∂stdGaussian V, 0 ≤ h v)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    (hkl : klDiv ((stdGaussian V).withDensity (fun v => ENNReal.ofReal (h v))) (stdGaussian V) ≠ ⊤) :
    Integrable (fun v : V => ‖v‖ ^ 2 * h v) (stdGaussian V) := by
  let κ : Measure V := stdGaussian V
  let φ : V → ℝ := fun v => (1 / 4 : ℝ) * ‖v‖ ^ 2
  have hφ_m : AEMeasurable φ κ := ((continuous_norm.pow 2).const_mul (1 / 4 : ℝ)).measurable.aemeasurable
  have hφ_nn : ∀ᵐ v ∂κ, 0 ≤ φ v := Eventually.of_forall fun v => by dsimp [φ]; positivity
  have hφ_exp : Integrable (fun v : V => Real.exp (φ v)) κ := by
    rw [integrable_stdGaussian_iff]
    let c : ℝ := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹
    refine (integrable_exp_neg_quarter_norm_sq.const_mul c).congr (Eventually.of_forall fun v => ?_)
    have hpdf : stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    dsimp only [φ]
    rw [smul_eq_mul, hpdf, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint := integrable_mul_of_klDiv_ne_top_of_integrable_exp hh_m hh0 hmass hkl hφ_m hφ_nn hφ_exp
  refine (hint.const_mul 4).congr (Eventually.of_forall fun v => ?_)
  dsimp only [φ]
  ring

/-- **Stage 4b (`gaussian_hwi`)**: Full Gaussian HWI inequality under a weak velocity
gradient `G ∈ L²(stdGaussian V)` of `√h`, with no smoothness, compact-support, or
a-priori second-moment assumptions. -/
theorem gaussian_hwi
    {h : V → ℝ} (hh_m : Measurable h) (hh0 : ∀ᵐ v ∂stdGaussian V, 0 ≤ h v)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    {G : V → V}
    (hG : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (h v)) G)
    (hG_mem : MemLp G 2 (stdGaussian V)) :
    let κ : Measure V := stdGaussian V
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    let η_meas : Measure V := κ.withDensity (fun v => ENNReal.ofReal (h v))
    let η : ProbabilityMeasure V := ⟨η_meas, isProbabilityMeasure_withDensity_ofReal hh0 hmass⟩
    klDiv η_meas κ ≠ ⊤ ∧
      (klDiv η_meas κ).toReal ≤
        (wasserstein 2 η κ_pm).toReal * Real.sqrt (4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ) -
          (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2 := by
  intro κ κ_pm η_meas η
  have : IsProbabilityMeasure η_meas := η.prop
  obtain ⟨hη_kl_ne_top, _⟩ := gaussian_lsi hh_m hh0 hmass hG hG_mem
  have hv2_h : Integrable (fun v : V => ‖v‖ ^ 2 * h v) κ :=
    integrable_norm_sq_mul_of_klDiv_stdGaussian_ne_top hh_m.aemeasurable hh0 hmass hη_kl_ne_top
  let r : V → ℝ := fun v => max (h v) 0
  have hr_m : Measurable r := hh_m.max measurable_const
  have hr0 : ∀ v : V, 0 ≤ r v := fun v => le_max_right _ _
  have hre : r =ᵐ[κ] h := hh0.mono fun v hv => max_eq_left hv
  have hv2_r : Integrable (fun v : V => ‖v‖ ^ 2 * r v) κ :=
    hv2_h.congr (hre.mono fun v hv => by dsimp only; rw [hv])
  obtain ⟨hk_n, Gk_n, hprops, hbd3, hpt_tend, _hl1_tend, hG_tend⟩ :=
    gaussian_cutoff_seq_exists hh_m hh0 hmass hG hG_mem
  let ηk_meas : ℕ → Measure V := fun k => κ.withDensity (fun v => ENNReal.ofReal (hk_n k v))
  let ηk : ℕ → ProbabilityMeasure V := fun k =>
    ⟨ηk_meas k, isProbabilityMeasure_withDensity_ofReal
      (Eventually.of_forall (hprops k).2.1) (hprops k).2.2.2.1⟩
  have hη_r : (η : Measure V) = κ.withDensity (fun v => ENNReal.ofReal (r v)) :=
    withDensity_congr_ae (hre.mono fun v hv => by dsimp only; rw [hv])
  have hκ2 : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) ∂κ) < ⊤ := lintegral_eNorm_sq_stdGaussian_lt_top
  have hκ_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(κ_pm : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂κ) < ⊤
    convert hκ2 using 3
    rw [edist_zero_left]
    rfl
  have hη_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(η : Measure V)) < ⊤ := by
    have hf_ed : Measurable (fun v : V => edist (0 : V) v ^ (2 : ℝ)) :=
      ((continuous_const (y := (0 : V))).edist continuous_id).measurable.pow_const (2 : ℝ)
    rw [hη_r, lintegral_withDensity_eq_lintegral_mul₀ hr_m.ennreal_ofReal.aemeasurable hf_ed.aemeasurable]
    have heq : (fun v : V => ENNReal.ofReal (r v) * edist (0 : V) v ^ (2 : ℝ)) =
        fun v => ENNReal.ofReal (‖v‖ ^ 2 * r v) := by
      funext v
      have hed : edist (0 : V) v ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [edist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
        rfl
      rw [hed, ← ENNReal.ofReal_mul (hr0 v), mul_comm]
    have hmul_eq : (∫⁻ a : V, ((fun x => ENNReal.ofReal (r x)) * fun v => edist (0 : V) v ^ (2 : ℝ)) a ∂κ) =
        ∫⁻ v : V, ENNReal.ofReal (‖v‖ ^ 2 * r v) ∂κ :=
      lintegral_congr fun v => by dsimp only [Pi.mul_apply]; exact congrFun heq v
    rw [hmul_eq, ← ofReal_integral_eq_lintegral_ofReal hv2_r
      (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hr0 v))]
    exact ENNReal.ofReal_lt_top
  have hηk_mom2 (k : ℕ) : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(ηk k : Measure V)) < ⊤ := by
    change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂ηk_meas k) < ⊤
    have : IsProbabilityMeasure (ηk_meas k) := (ηk k).prop
    obtain ⟨R_k, hR_k⟩ := (hprops k).2.2.1
    have hsupp_k : ∀ᵐ v ∂ηk_meas k, edist (0 : V) v ^ (2 : ℝ) ≤ ENNReal.ofReal ((max R_k 0) ^ 2) := by
      change ∀ᵐ v ∂κ.withDensity (fun v => ENNReal.ofReal (hk_n k v)), _
      refine (ae_withDensity_iff (hprops k).1.ennreal_ofReal).mpr (Eventually.of_forall fun v hv => ?_)
      have hv_bd : ‖v‖ ≤ max R_k 0 := by
        by_contra hlt
        rw [not_le] at hlt
        exact hv (by simp [hR_k v (lt_of_le_of_lt (le_max_left R_k 0) hlt)])
      have hed : edist (0 : V) v ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [edist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
        rfl
      rw [hed]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    calc
      (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂ηk_meas k)
          ≤ ∫⁻ _ : V, ENNReal.ofReal ((max R_k 0) ^ 2) ∂ηk_meas k := lintegral_mono_ae hsupp_k
      _ = ENNReal.ofReal ((max R_k 0) ^ 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hW_k_η_lt (k : ℕ) : wasserstein 2 (ηk k) η ≠ ⊤ :=
    (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηk_mom2 k) hη_mom2).ne
  have hv2_diff_tend : Tendsto (fun k : ℕ => ∫ v : V, ‖v‖ ^ 2 * |hk_n k v - r v| ∂κ) atTop (𝓝 0) := by
    have h_tend := tendsto_integral_of_dominated_convergence
      (F := fun k v => ‖v‖ ^ 2 * |hk_n k v - r v|) (f := fun _ : V => (0 : ℝ))
      (fun v => 3 * (‖v‖ ^ 2 * r v))
      (fun k => ((continuous_norm.measurable.pow_const 2).mul
        (continuous_abs.measurable.comp ((hprops k).1.sub hr_m))).aestronglyMeasurable)
      (hv2_r.const_mul 3) (fun k => Eventually.of_forall fun v => ?_) ?_
    · simpa only [integral_zero] using h_tend
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      have h3 := hbd3 k v
      have hmul := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖v‖)
      linarith
    · exact Eventually.of_forall fun v => by
        simpa only [mul_zero] using (tendsto_const_nhds.mul (hpt_tend v) :
          Tendsto (fun k => ‖v‖ ^ 2 * |hk_n k v - r v|) atTop (𝓝 (‖v‖ ^ 2 * 0)))
  have hW_k_η_toReal : Tendsto (fun k => (wasserstein 2 (ηk k) η).toReal) atTop (𝓝 0) := by
    have hsq_le (k : ℕ) : (wasserstein 2 (ηk k) η).toReal ^ 2 ≤
        2 * ∫ v : V, ‖v‖ ^ 2 * |hk_n k v - r v| ∂κ := by
      have hcost := wasserstein_two_sq_le_two_lintegral_norm_sq_sub κ (ηk k) η
        (hprops k).1 hr_m (Eventually.of_forall (hprops k).2.1) (Eventually.of_forall hr0)
        rfl hη_r
      have hint_d : Integrable (fun v : V => ‖v‖ ^ 2 * |hk_n k v - r v|) κ :=
        (hv2_r.const_mul 3).mono'
          (((continuous_norm.pow 2).measurable.mul
            (continuous_abs.measurable.comp ((hprops k).1.sub hr_m))).aestronglyMeasurable)
          (Eventually.of_forall fun v => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
            have := mul_le_mul_of_nonneg_left (hbd3 k v) (sq_nonneg ‖v‖)
            linarith)
      have hl_eq : (∫⁻ v : V, ‖v‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |hk_n k v - r v| ∂κ) =
          ENNReal.ofReal (∫ v : V, ‖v‖ ^ 2 * |hk_n k v - r v| ∂κ) := by
        have heq : (fun v : V => ‖v‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |hk_n k v - r v|) =
            fun v => ENNReal.ofReal (‖v‖ ^ 2 * |hk_n k v - r v|) := by
          funext v
          rw [ENNReal.rpow_two]
          change (‖v‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal |hk_n k v - r v| = _
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          rfl
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_d
          (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      have h2m : (2 : ℝ≥0∞) * ENNReal.ofReal (∫ v : V, ‖v‖ ^ 2 * |hk_n k v - r v| ∂κ) =
          ENNReal.ofReal (2 * ∫ v : V, ‖v‖ ^ 2 * |hk_n k v - r v| ∂κ) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      have hfin := hcost.trans_eq (by rw [hl_eq, h2m])
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
      rw [← ENNReal.toReal_rpow, Real.rpow_two, ENNReal.toReal_ofReal (by
        exact mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)))] at hreal
      exact hreal
    have hsq_tend : Tendsto (fun k => (wasserstein 2 (ηk k) η).toReal ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hv2_diff_tend.const_mul 2)
        (fun _ => sq_nonneg _) hsq_le
    simpa only [Real.sqrt_zero, Real.sqrt_sq ENNReal.toReal_nonneg] using hsq_tend.sqrt
  have hW_k_η_tend : Tendsto (fun k => wasserstein 2 (ηk k) η) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hW_k_η_toReal
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr (fun k => ENNReal.ofReal_toReal (hW_k_η_lt k))
  have hweak_conv : Tendsto ηk atTop (𝓝 η) :=
    tendsto_of_tendsto_wasserstein (by norm_num) hW_k_η_tend
  have hW_κ_tend : Tendsto (fun k => (wasserstein 2 (ηk k) κ_pm).toReal) atTop
      (𝓝 (wasserstein 2 η κ_pm).toReal) := by
    have hη_lt : wasserstein 2 η κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) hη_mom2 hκ_mom2).ne
    have hηk_lt (k : ℕ) : wasserstein 2 (ηk k) κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) (hηk_mom2 k) hκ_mom2).ne
    have hdiff_le (k : ℕ) : |(wasserstein 2 (ηk k) κ_pm).toReal - (wasserstein 2 η κ_pm).toReal| ≤
        (wasserstein 2 (ηk k) η).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_k_η_lt k, hη_lt⟩)
        (wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) (ηk k) η κ_pm)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_k_η_lt k, hηk_lt k⟩)
        (by simpa only [wasserstein_comm 2 η (ηk k)] using
          wasserstein_triangle (X := V) (by norm_num : (1 : ℝ) ≤ 2) η (ηk k) κ_pm)
      rw [ENNReal.toReal_add (hW_k_η_lt k) hη_lt] at h1
      rw [ENNReal.toReal_add (hW_k_η_lt k) (hηk_lt k)] at h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_k_η_toReal
      (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hdiff_le k)
  have hcomp (k : ℕ) : klDiv (ηk_meas k) κ ≠ ⊤ ∧
      (klDiv (ηk_meas k) κ).toReal ≤
        (wasserstein 2 (ηk k) κ_pm).toReal * Real.sqrt (4 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) -
          (1 / 2 : ℝ) * (wasserstein 2 (ηk k) κ_pm).toReal ^ 2 := by
    obtain ⟨R_k, hR_k⟩ := (hprops k).2.2.1
    exact gaussian_hwi_compact_weak (hprops k).1 (hprops k).2.1 hR_k
      (hprops k).2.2.2.1 (hprops k).2.2.2.2.1 (hprops k).2.2.2.2.2
  let I_lim : ℝ := 4 * ∫ v : V, ‖G v‖ ^ 2 ∂κ
  let Bn : ℕ → ℝ := fun k =>
    (wasserstein 2 (ηk k) κ_pm).toReal * Real.sqrt (4 * ∫ v : V, ‖Gk_n k v‖ ^ 2 ∂κ) -
      (1 / 2 : ℝ) * (wasserstein 2 (ηk k) κ_pm).toReal ^ 2
  let B_rhs : ℝ := (wasserstein 2 η κ_pm).toReal * Real.sqrt I_lim -
    (1 / 2 : ℝ) * (wasserstein 2 η κ_pm).toReal ^ 2
  have hBn_tend : Tendsto Bn atTop (𝓝 B_rhs) :=
    (hW_κ_tend.mul (hG_tend.const_mul 4).sqrt).sub ((hW_κ_tend.pow 2).const_mul (1 / 2 : ℝ))
  let B : ℝ := B_rhs + 1
  have hB_nn : 0 ≤ B_rhs :=
    ge_of_tendsto hBn_tend (Eventually.of_forall fun k => ENNReal.toReal_nonneg.trans (hcomp k).2)
  have hB : 0 ≤ B := by linarith
  have hkl_ev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal B := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B))] with k hkB
    rw [← ENNReal.ofReal_toReal (hcomp k).1]
    exact ENNReal.ofReal_le_ofReal ((hcomp k).2.trans hkB.le)
  obtain ⟨_, hlim_kl⟩ := klDiv_ne_top_and_le_liminf_of_withDensity κ hh_m hh0 hmass
    ηk η rfl hweak_conv hB (liminf_le_of_frequently_le' hkl_ev.frequently)
  refine ⟨hη_kl_ne_top, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hfev : ∀ᶠ k in atTop, klDiv (ηk_meas k) κ ≤ ENNReal.ofReal (B_rhs + δ) := by
    filter_upwards [hBn_tend.eventually (gt_mem_nhds (by linarith : B_rhs < B_rhs + δ))] with k hkδ
    rw [← ENNReal.ofReal_toReal (hcomp k).1]
    exact ENNReal.ofReal_le_ofReal ((hcomp k).2.trans hkδ.le)
  have hkle : klDiv η_meas κ ≤ ENNReal.ofReal (B_rhs + δ) :=
    hlim_kl.trans (liminf_le_of_frequently_le' hfev.frequently)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq
    (ENNReal.toReal_ofReal (by linarith [hB_nn, hδ]))

/-- **Stage 4c (`gaussian_score_mean`)**: Gaussian integration by parts / score-mean
identity `(∫ (2 √h) • G dκ) = ∫ h • v dκ` under `G ∈ L²(κ)`. -/
theorem gaussian_score_mean
    {h : V → ℝ} (hh_m : Measurable h) (hh0 : ∀ᵐ v ∂stdGaussian V, 0 ≤ h v)
    (hmass : (∫ v : V, h v ∂stdGaussian V) = 1)
    {G : V → V}
    (hG : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (h v)) G)
    (hG_mem : MemLp G 2 (stdGaussian V)) :
    let κ : Measure V := stdGaussian V
    Integrable (fun v : V => (2 * Real.sqrt (h v)) • G v) κ ∧
      Integrable (fun v : V => h v • v) κ ∧
      (∫ v : V, (2 * Real.sqrt (h v)) • G v ∂κ) = ∫ v : V, h v • v ∂κ := by
  intro κ
  let r : V → ℝ := fun v => max (h v) 0
  have hr_m : Measurable r := hh_m.max measurable_const
  have hr0 : ∀ v : V, 0 ≤ r v := fun v => le_max_right _ _
  have hre : r =ᵐ[κ] h := hh0.mono fun v hv => max_eq_left hv
  have hr_int : Integrable r κ := (integrable_of_integral_eq_one hmass).congr hre.symm
  have hsqrt_eq (v : V) : Real.sqrt (r v) = Real.sqrt (h v) := by
    dsimp only [r]
    by_cases hv : 0 ≤ h v
    · rw [max_eq_left hv]
    · rw [not_le] at hv
      rw [max_eq_right hv.le, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hv.le]
  have hG_sq : Integrable (fun v : V => ‖G v‖ ^ 2) κ := hG_mem.norm.integrable_sq
  have hscore_int : Integrable (fun v : V => (2 * Real.sqrt (h v)) • G v) κ := by
    refine (hr_int.add hG_sq).mono'
      ((measurable_const.mul hh_m.sqrt).aestronglyMeasurable.smul hG_mem.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hsqrt_eq v]
    dsimp only [Pi.add_apply]
    have hsq := sq_nonneg (Real.sqrt (r v) - ‖G v‖)
    nlinarith [Real.sq_sqrt (hr0 v)]
  obtain ⟨hη_kl_ne_top, _⟩ := gaussian_lsi hh_m hh0 hmass hG hG_mem
  have hv2_h : Integrable (fun v : V => ‖v‖ ^ 2 * h v) κ :=
    integrable_norm_sq_mul_of_klDiv_stdGaussian_ne_top hh_m.aemeasurable hh0 hmass hη_kl_ne_top
  have hv2_r : Integrable (fun v : V => ‖v‖ ^ 2 * r v) κ :=
    hv2_h.congr (hre.mono fun v hv => by dsimp only; rw [hv])
  have hmean_int : Integrable (fun v : V => h v • v) κ := by
    refine (hr_int.add hv2_r).mono'
      (hh_m.aestronglyMeasurable.smul measurable_id.aestronglyMeasurable)
      (hh0.mono fun v hv => ?_)
    rw [norm_smul, Real.norm_of_nonneg hv]
    change h v * ‖v‖ ≤ r v + ‖v‖ ^ 2 * r v
    have hrv : r v = h v := max_eq_left hv
    rw [← hrv]
    have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
    calc
      r v * ‖v‖ ≤ r v * (1 + ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (hr0 v)
      _ = r v + ‖v‖ ^ 2 * r v := by ring
  have hmean_r_int : Integrable (fun v : V => r v • v) κ :=
    hmean_int.congr (hre.mono fun v hv => by dsimp only; rw [hv])
  have hr_wg : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      r (fun v => (2 * Real.sqrt (r v)) • G v) := by
    have hsqrt_mem : MemLp (fun v : V => Real.sqrt (r v)) 2 κ := by
      refine (memLp_two_iff_integrable_sq hr_m.sqrt.aestronglyMeasurable).mpr ?_
      exact hr_int.congr (Eventually.of_forall fun v => (Real.sq_sqrt (hr0 v)).symm)
    have hG_r : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
        (fun v => Real.sqrt (r v)) G :=
      hG.congr_ae (Eventually.of_forall fun v => (hsqrt_eq v).symm) (Eventually.of_forall fun _ => rfl)
    have hw := hG_r.square_of_memLp_withDensity_pos contDiff_stdGaussianPDFReal.continuous
      stdGaussianPDFReal_pos (by rwa [← stdGaussian_eq_withDensity])
      (by rwa [← stdGaussian_eq_withDensity])
    exact hw.congr_ae (Eventually.of_forall fun v => Real.sq_sqrt (hr0 v))
      (Eventually.of_forall fun _ => rfl)
  refine ⟨hscore_int, hmean_int, ?_⟩
  apply ext_inner_right ℝ
  intro w
  have hl_inner : ⟪∫ v : V, (2 * Real.sqrt (h v)) • G v ∂κ, w⟫ =
      ∫ v : V, ⟪w, (2 * Real.sqrt (h v)) • G v⟫ ∂κ := by
    have hcomp := ((InnerProductSpace.toDual ℝ V) w).integral_comp_comm hscore_int
    rw [real_inner_comm]
    simpa only [InnerProductSpace.toDual_apply_apply] using hcomp.symm
  have hr_inner : ⟪∫ v : V, h v • v ∂κ, w⟫ = ∫ v : V, ⟪w, h v • v⟫ ∂κ := by
    have hcomp := ((InnerProductSpace.toDual ℝ V) w).integral_comp_comm hmean_int
    rw [real_inner_comm]
    simpa only [InnerProductSpace.toDual_apply_apply] using hcomp.symm
  rw [hl_inner, hr_inner]
  have hr_score_eq : (∫ v : V, ⟪w, (2 * Real.sqrt (h v)) • G v⟫ ∂κ) =
      ∫ v : V, ⟪(2 * Real.sqrt (r v)) • G v, w⟫ ∂κ :=
    integral_congr_ae (Eventually.of_forall fun v => by dsimp only; rw [real_inner_comm, hsqrt_eq v])
  have hr_mean_eq : (∫ v : V, ⟪w, h v • v⟫ ∂κ) = ∫ v : V, ⟪r v • v, w⟫ ∂κ :=
    integral_congr_ae (hre.mono fun v hv => by dsimp only; rw [real_inner_comm, hv])
  rw [hr_score_eq, hr_mean_eq]
  let ψ : ContDiffBump (0 : V) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → V → ℝ := fun n v => ψ ((1 / ((n : ℝ) + 1)) • v)
  have hχ_cd (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
    ψ.contDiff.comp (contDiff_id.const_smul (1 / ((n : ℝ) + 1)))
  have hχ_supp (n : ℕ) : HasCompactSupport (χ n) := by
    have heq : χ n = fun v => ψ (((1 / ((n : ℝ) + 1)) : ℝ) • v) := rfl
    have hsm : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    exact ψ.hasCompactSupport.comp_smul hsm
  have hχ_01 (n : ℕ) (v : V) : 0 ≤ χ n v ∧ χ n v ≤ 1 := ⟨ψ.nonneg' _, ψ.le_one⟩
  have hχ_pt (v : V) : ∀ᶠ n in atTop, χ n v = 1 := by
    have hs : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 (0 : V)) := by
      simpa only [zero_smul] using hs.smul_const v
    filter_upwards [hx.eventually (Metric.ball_mem_nhds (0 : V) ψ.rIn_pos)] with n hn
    exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hn)
  obtain ⟨Cψ, hCψ_pos, hCψ⟩ : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ y : V, ‖fderiv ℝ ψ y‖ ≤ Cψ := by
    obtain ⟨M₀, hM₀⟩ := ψ.hasCompactSupport.isCompact.bddAbove_image
      (((ψ.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp)).norm.continuousOn)
    refine ⟨max M₀ 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ tsupport ψ
    · exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · have h0 : fderiv ℝ ψ y = 0 := by
        have hloc : (ψ : V → ℝ) =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (ψ : V → ℝ))ᶜ, (isClosed_tsupport (ψ : V → ℝ)).isOpen_compl.mem_nhds hy,
            fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        simpa using hloc.fderiv_eq
      rw [h0, norm_zero]
      exact le_max_right _ _
  have hχ_fd (n : ℕ) (v : V) : ‖fderiv ℝ (χ n) v‖ ≤ Cψ * (1 / ((n : ℝ) + 1)) := by
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hfd_c : fderiv ℝ (χ n) v =
        (fderiv ℝ ψ (c • v)).comp (c • ContinuousLinearMap.id ℝ V) := by
      have h1 := ((ψ.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (c • v)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : V => c • x) (c • ContinuousLinearMap.id ℝ V) v :=
        (hasFDerivAt_id v).const_smul c
      exact (h1.comp v h2).fderiv
    rw [hfd_c]
    calc
      ‖(fderiv ℝ ψ (c • v)).comp (c • ContinuousLinearMap.id ℝ V)‖
          ≤ ‖fderiv ℝ ψ (c • v)‖ * ‖c • ContinuousLinearMap.id ℝ V‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cψ * (|c| * ‖ContinuousLinearMap.id ℝ V‖) := by
        gcongr
        · exact hCψ (c • v)
        · exact (norm_smul c (ContinuousLinearMap.id ℝ V)).le
      _ ≤ Cψ * (c * 1) := by
        rw [abs_of_pos (by dsimp [c]; positivity)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by dsimp [c]; positivity))
          hCψ_pos
      _ = Cψ * (1 / ((n : ℝ) + 1)) := by ring
  let φ : ℕ → 𝓓((⊤ : Opens V), ℝ) := fun n => ⟨χ n, hχ_cd n, hχ_supp n, subset_univ _⟩
  have htest (n : ℕ) :
      (∫ v : V, χ n v * ⟪(2 * Real.sqrt (r v)) • G v, w⟫ ∂κ) =
        -(∫ v : V, r v * fderiv ℝ (χ n) v w ∂κ) +
          ∫ v : V, r v * χ n v * ⟪v, w⟫ ∂κ := by
    have ht := hr_wg.gaussian_test (φ n) w
    have ht2 := ht.2.2.2
    simp only [Opens.coe_top, Measure.restrict_univ, ContinuousLinearMap.id_apply] at ht2
    exact ht2
  have hlhs_tend : Tendsto (fun n => ∫ v : V, χ n v * ⟪(2 * Real.sqrt (r v)) • G v, w⟫ ∂κ)
      atTop (𝓝 (∫ v : V, ⟪(2 * Real.sqrt (r v)) • G v, w⟫ ∂κ)) := by
    have hint_w : Integrable (fun v : V => ⟪(2 * Real.sqrt (r v)) • G v, w⟫) κ :=
      (hscore_int.congr (Eventually.of_forall fun v => by rw [hsqrt_eq v])).inner_const w
    refine tendsto_integral_of_dominated_convergence
      (fun v => ‖⟪(2 * Real.sqrt (r v)) • G v, w⟫‖)
      (fun n => ((hχ_cd n).continuous.measurable.aestronglyMeasurable).mul hint_w.aestronglyMeasurable)
      hint_w.norm (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hχ_01 n v).1]
      calc
        χ n v * ‖⟪(2 * Real.sqrt (r v)) • G v, w⟫‖ ≤ 1 * ‖⟪(2 * Real.sqrt (r v)) • G v, w⟫‖ :=
          mul_le_mul_of_nonneg_right (hχ_01 n v).2 (norm_nonneg _)
        _ = ‖⟪(2 * Real.sqrt (r v)) • G v, w⟫‖ := one_mul _
    · refine tendsto_const_nhds.congr' ((hχ_pt v).mono fun n hn => ?_)
      dsimp only
      rw [hn, one_mul]
  have hrhs1_tend : Tendsto (fun n => -(∫ v : V, r v * fderiv ℝ (χ n) v w ∂κ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∫ v : V, r v * fderiv ℝ (χ n) v w ∂κ) atTop (𝓝 0) := by
      have hmeas_n (n : ℕ) : AEStronglyMeasurable (fun v : V => r v * fderiv ℝ (χ n) v w) κ :=
        hr_m.aestronglyMeasurable.mul
          ((((hχ_cd n).continuous_fderiv (by simp)).clm_apply
            (continuous_const (y := w))).measurable.aestronglyMeasurable)
      have ht_0 := tendsto_integral_of_dominated_convergence
        (F := fun n v => r v * fderiv ℝ (χ n) v w) (f := fun _ : V => (0 : ℝ))
        (fun v => (Cψ * ‖w‖) * r v) hmeas_n
        (hr_int.const_mul (Cψ * ‖w‖)) (fun n => Eventually.of_forall fun v => ?_)
        (Eventually.of_forall fun v => ?_)
      · simpa only [integral_zero] using ht_0
      · rw [norm_mul, Real.norm_of_nonneg (hr0 v)]
        have hfd : ‖fderiv ℝ (χ n) v w‖ ≤ Cψ * (1 / ((n : ℝ) + 1)) * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hχ_fd n v) (norm_nonneg _))
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hfd' : ‖fderiv ℝ (χ n) v w‖ ≤ Cψ * ‖w‖ := by
          calc
            ‖fderiv ℝ (χ n) v w‖ ≤ Cψ * (1 / ((n : ℝ) + 1)) * ‖w‖ := hfd
            _ ≤ Cψ * 1 * ‖w‖ := by gcongr
            _ = Cψ * ‖w‖ := by ring
        calc
          r v * ‖fderiv ℝ (χ n) v w‖ ≤ r v * (Cψ * ‖w‖) := mul_le_mul_of_nonneg_left hfd' (hr0 v)
          _ = (Cψ * ‖w‖) * r v := by ring
      · have hs : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hnorm_t : Tendsto (fun n : ℕ => ‖fderiv ℝ (χ n) v w‖) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [mul_zero, zero_mul] using ((hs.const_mul Cψ).mul_const ‖w‖))
            (fun _ => norm_nonneg _) (fun n => (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hχ_fd n v) (norm_nonneg _)))
        have hfd_t : Tendsto (fun n : ℕ => fderiv ℝ (χ n) v w) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_t
        simpa only [mul_zero] using hfd_t.const_mul (r v)
    simpa only [neg_zero] using h0.neg
  have hrhs2_tend : Tendsto (fun n => ∫ v : V, r v * χ n v * ⟪v, w⟫ ∂κ)
      atTop (𝓝 (∫ v : V, ⟪r v • v, w⟫ ∂κ)) := by
    have hint_w : Integrable (fun v : V => ⟪r v • v, w⟫) κ := hmean_r_int.inner_const w
    refine tendsto_integral_of_dominated_convergence (fun v => ‖⟪r v • v, w⟫‖)
      (fun n => ((hr_m.mul (hχ_cd n).continuous.measurable).mul
        ((continuous_id.inner continuous_const).measurable)).aestronglyMeasurable)
      hint_w.norm (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · have hid : r v * χ n v * ⟪v, w⟫ = χ n v * ⟪r v • v, w⟫ := by
        rw [inner_smul_left, conj_trivial]; ring
      rw [hid, norm_mul, Real.norm_of_nonneg (hχ_01 n v).1]
      calc
        χ n v * ‖⟪r v • v, w⟫‖ ≤ 1 * ‖⟪r v • v, w⟫‖ :=
          mul_le_mul_of_nonneg_right (hχ_01 n v).2 (norm_nonneg _)
        _ = ‖⟪r v • v, w⟫‖ := one_mul _
    · have hid : ∀ n, r v * χ n v * ⟪v, w⟫ = χ n v * ⟪r v • v, w⟫ := fun n => by
        rw [inner_smul_left, conj_trivial]; ring
      simp_rw [hid]
      refine tendsto_const_nhds.congr' ((hχ_pt v).mono fun n hn => ?_)
      dsimp only
      rw [hn, one_mul]
  have hrhs_tend := hrhs1_tend.add hrhs2_tend
  rw [zero_add] at hrhs_tend
  exact tendsto_nhds_unique (hlhs_tend.congr fun n => htest n) hrhs_tend

end GeneralGaussianHWI
