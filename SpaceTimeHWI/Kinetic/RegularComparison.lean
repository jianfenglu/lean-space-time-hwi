/-
Comparison inequality for smooth compact perturbations (Li--Lu, arXiv:2611.04831v2, Lemma 4.2).
-/
module

public import SpaceTimeHWI.Kinetic.SmoothMomentEquations
public import SpaceTimeHWI.Transport.WassersteinAcceleration
import SpaceTimeHWI.Probability.ConditionalEntropy
import SpaceTimeHWI.Probability.ConditionalGaussianBound
import SpaceTimeHWI.Transport.TotalVariationWasserstein
import SpaceTimeHWI.Transport.TransportJacobian
import MathlibExt.MeasureTheory.OptimalTransport.Brenier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for smooth compact perturbations (`lem:regular-comparison`)

Assuming `‖∇²U‖_∞ ≤ M_U`, `∇²U ⪰ K Id`, and a smooth normalized perturbation
`g = δ + f` (`δ > 0`, `f ≥ 0`, `(f, W)` uniformly compactly supported in phase space)
satisfying the controlled kinetic continuity equation, we assemble:
1. Total, spatial-marginal, and conditional velocity entropy identities;
2. Static pointwise-in-time comparison bound via Brenier's map, `convex_displacement_stress_ibp_le`,
   `transport_entropy_identity`, `quadratic_lower_bound_of_hessian_lower_bound`, and
   `norm_sq_add_trace_sub_trace_mul_add_log_det_le_two_klDiv_of_posSemidef`;
3. Continuity in time of entropies and the Wasserstein control pairing (`transport_stability.1`);
4. Both second-order and first-order distributional forms of `lem:regular-comparison`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Matrix Interval

namespace SpaceTimeHWI.Kinetic

section Helpers

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private lemma gibbsMeasure_product_prob
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    IsProbabilityMeasure ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have : IsProbabilityMeasure (gibbsMeasure volume U hZ) := isProbabilityMeasure_gibbsMeasure hZ
  infer_instance

private lemma posSemidef_smul_nonneg {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hA.isHermitian.smul (IsSelfAdjoint.all c), fun x => by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)⟩

private lemma integrable_sq_of_lintegral_lt_top
    {μ : Measure V} [IsFiniteMeasure μ]
    (hμ2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μ) < ⊤) :
    Integrable (fun x : V => ‖x‖ ^ 2) μ ∧ Integrable (fun x : V => ‖x‖) μ := by
  have hsq : Integrable (fun x : V => ‖x‖ ^ 2) μ := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ x : V, ‖‖x‖ ^ 2‖ₑ ∂μ) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hμ2
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two]
  have h1 : Integrable (fun x : V => ‖x‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' continuous_norm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  exact ⟨hsq, h1⟩

private lemma integrable_pushforward_sq
    {μ : Measure V} [IsFiniteMeasure μ] {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {T_t : V → V} (hT_meas : Measurable T_t) (hT_push : μ.map T_t = (σ : Measure V)) :
    Integrable (fun x : V => ‖T_t x‖ ^ 2) μ ∧ Integrable (fun x : V => ‖T_t x‖) μ := by
  obtain ⟨hσ_sq, hσ_1⟩ := integrable_sq_of_lintegral_lt_top hσ2
  have h1 : Integrable (fun x : V => ‖T_t x‖ ^ 2) μ :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hT_push])
  have h2 : Integrable (fun x : V => ‖T_t x‖) μ :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hT_push])
  exact ⟨h1, h2⟩

/-- Total, marginal, and conditional velocity entropy bounds and splitting at fixed `t ∈ Icc 0 T`. -/
private lemma regular_comparison_entropy_props {T : ℝ} (hT : 0 ≤ T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (t : Icc 0 T) :
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let ν_t : Measure P := μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))
    let q_t : V → ℝ := smoothPerturbMarginal δ f t.1
    klDiv ν_t μ ≠ ⊤ ∧
    (klDiv ν_t μ).toReal = ∫ z : P, (δ + f (t.1, z)) * Real.log (δ + f (t.1, z)) ∂μ ∧
    klDiv (μ_spatial t : Measure V) μX ≠ ⊤ ∧
    (klDiv (μ_spatial t : Measure V) μX).toReal = ∫ x : V, q_t x * Real.log (q_t x) ∂μX ∧
    (klDiv (μ_spatial t : Measure V) μX).toReal = ∫ x : V, Real.log (q_t x) ∂(μ_spatial t : Measure V) ∧
    Integrable (fun x : V => (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal)
      (μ_spatial t : Measure V) ∧
    ∫ x : V, (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal
        ∂(μ_spatial t : Measure V) =
      (klDiv ν_t μ).toReal - (klDiv (μ_spatial t : Measure V) μX).toReal := by
  intro μX μ ν_t q_t
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure μ := gibbsMeasure_product_prob hZ
  have hW0 : ContDiff ℝ ∞ (fun _ : Z => (0 : V)) := contDiff_const
  have hcd_q : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbMarginal δ f p.1 p.2) :=
    (smoothPerturb_contDiff hU hδ hf hf0 hW0 (fun p hp => ⟨(hsupp p hp).1, rfl⟩)).1
  obtain ⟨hq_ge, ⟨M_f, hM_nn, hf_le, hq_le⟩, _⟩ :=
    smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
  let g_t : P → ℝ := fun z => δ + f (t.1, z)
  have hg_cont : Continuous g_t :=
    continuous_const.add (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have hg_pos : ∀ z : P, g_t z ≠ 0 := fun z => (lt_of_lt_of_le hδ (le_add_of_nonneg_right (hf0 _))).ne'
  have hg_meas : Measurable g_t := hg_cont.measurable
  have hg_nn : ∀ z : P, 0 ≤ g_t z := fun z => add_nonneg hδ.le (hf0 _)
  have hg_ae_nn : ∀ᵐ z ∂μ, 0 ≤ g_t z := Eventually.of_forall hg_nn
  have hg_mass : ∫ z : P, g_t z ∂μ = 1 := hmass t.1 t.2
  have hg_bd : ∀ z : P, |g_t z * Real.log (g_t z)| ≤
      (δ + M_f) * max |Real.log δ| |Real.log (δ + M_f)| := by
    intro z
    have hlow : δ ≤ g_t z := le_add_of_nonneg_right (hf0 _)
    have hhigh : g_t z ≤ δ + M_f := by linarith [hf_le t.1 t.2 z]
    have hpos : 0 < g_t z := lt_of_lt_of_le hδ hlow
    have hlog1 : Real.log δ ≤ Real.log (g_t z) := Real.log_le_log hδ hlow
    have hlog2 : Real.log (g_t z) ≤ Real.log (δ + M_f) := Real.log_le_log hpos hhigh
    have hlog_abs : |Real.log (g_t z)| ≤ max |Real.log δ| |Real.log (δ + M_f)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
        hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul hhigh hlog_abs (abs_nonneg _) (by positivity)
  have hg_log_int : Integrable (fun z : P => g_t z * Real.log (g_t z)) μ :=
    (integrable_const _).mono'
      ((hg_cont.mul (hg_cont.log hg_pos)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hg_bd z)
  have hkl_tot_ne : klDiv ν_t μ ≠ ⊤ :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hg_meas.aemeasurable hg_ae_nn hg_mass).mpr hg_log_int
  have hkl_tot_eq : (klDiv ν_t μ).toReal = ∫ z : P, g_t z * Real.log (g_t z) ∂μ :=
    toReal_klDiv_withDensity_ofReal hg_meas.aemeasurable hg_ae_nn hg_mass hkl_tot_ne
  have hq_cont : Continuous q_t := hcd_q.continuous.comp (continuous_const.prodMk continuous_id)
  have hq_pos : ∀ x : V, q_t x ≠ 0 := fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).ne'
  have hq_meas : Measurable q_t := hq_cont.measurable
  have hq_nn : ∀ x : V, 0 ≤ q_t x := fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).le
  have hq_eq_fib : q_t = fun x => ∫ v : V, g_t (x, v) ∂(stdGaussian V) := by
    funext x
    have hf_x_int : Integrable (fun v : V => f (t.1, (x, v))) (stdGaussian V) :=
      (integrable_const M_f).mono'
        (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
          exact hf_le t.1 t.2 (x, v))
    dsimp [q_t, smoothPerturbMarginal, g_t]
    rw [integral_add (integrable_const δ) hf_x_int]
    simp
  have hq_mass : ∫ x : V, q_t x ∂μX = 1 := by
    have hm := density_marginal_properties hg_meas hg_nn hg_mass
    simpa only [← hq_eq_fib] using hm.2.2.1
  have hq_bd : ∀ x : V, |q_t x * Real.log (q_t x)| ≤
      (δ + M_f) * max |Real.log δ| |Real.log (δ + M_f)| := by
    intro x
    have hlow : δ ≤ q_t x := hq_ge t.1 x
    have hhigh : q_t x ≤ δ + M_f := hq_le t.1 t.2 x
    have hpos : 0 < q_t x := lt_of_lt_of_le hδ hlow
    have hlog1 : Real.log δ ≤ Real.log (q_t x) := Real.log_le_log hδ hlow
    have hlog2 : Real.log (q_t x) ≤ Real.log (δ + M_f) := Real.log_le_log hpos hhigh
    have hlog_abs : |Real.log (q_t x)| ≤ max |Real.log δ| |Real.log (δ + M_f)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
        hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul hhigh hlog_abs (abs_nonneg _) (by positivity)
  have hq_log_int : Integrable (fun x : V => q_t x * Real.log (q_t x)) μX :=
    (integrable_const _).mono' ((hq_cont.mul (hq_cont.log hq_pos)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hq_bd x)
  have hkl_x_ne : klDiv (μ_spatial t : Measure V) μX ≠ ⊤ := by
    rw [hμ_gibbs t]
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable
      hq_meas.aemeasurable (Eventually.of_forall hq_nn) hq_mass).mpr hq_log_int
  have hkl_x_eq1 : (klDiv (μ_spatial t : Measure V) μX).toReal =
      ∫ x : V, q_t x * Real.log (q_t x) ∂μX := by
    have hne := hkl_x_ne
    rw [hμ_gibbs t] at hne ⊢
    exact toReal_klDiv_withDensity_ofReal
      hq_meas.aemeasurable (Eventually.of_forall hq_nn) hq_mass hne
  have hkl_x_eq2 : (klDiv (μ_spatial t : Measure V) μX).toReal =
      ∫ x : V, Real.log (q_t x) ∂(μ_spatial t : Measure V) := by
    rw [hkl_x_eq1, hμ_gibbs t, integral_withDensity_eq_integral_toReal_smul₀
      hq_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  let h_fib : V → V → ℝ := fun x v => g_t (x, v) / q_t x
  let C_fib : ℝ := ((δ + M_f) / δ) *
      max |Real.log (δ / (δ + M_f))| |Real.log ((δ + M_f) / δ)|
  have hfib_pt_bd : ∀ x v : V, |h_fib x v * Real.log (h_fib x v)| ≤ C_fib := by
    intro x v
    have hlow : δ / (δ + M_f) ≤ h_fib x v := by
      have hq_pos_x : 0 < q_t x := lt_of_lt_of_le hδ (hq_ge t.1 x)
      rw [div_le_div_iff₀ (by positivity) hq_pos_x]
      have h1 : δ * q_t x ≤ δ * (δ + M_f) :=
        mul_le_mul_of_nonneg_left (hq_le t.1 t.2 x) hδ.le
      have h2 : δ * (δ + M_f) ≤ g_t (x, v) * (δ + M_f) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hf0 _)) (add_nonneg hδ.le hM_nn)
      linarith
    have hhigh : h_fib x v ≤ (δ + M_f) / δ :=
      div_le_div₀ (by positivity) (by linarith [hf_le t.1 t.2 (x, v)]) hδ (hq_ge t.1 x)
    have hlow_pos : 0 < δ / (δ + M_f) := div_pos hδ (by linarith)
    have hpos : 0 < h_fib x v := lt_of_lt_of_le hlow_pos hlow
    have hlog1 : Real.log (δ / (δ + M_f)) ≤ Real.log (h_fib x v) := Real.log_le_log hlow_pos hlow
    have hlog2 : Real.log (h_fib x v) ≤ Real.log ((δ + M_f) / δ) := Real.log_le_log hpos hhigh
    have hlog_abs : |Real.log (h_fib x v)| ≤
        max |Real.log (δ / (δ + M_f))| |Real.log ((δ + M_f) / δ)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (δ / (δ + M_f))),
          le_max_left |Real.log (δ / (δ + M_f))| |Real.log ((δ + M_f) / δ)|],
        hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul hhigh hlog_abs (abs_nonneg _) (by positivity)
  have hfib_prop : ∀ x : V,
      klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ≠ ⊤ ∧
      (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal =
        ∫ v : V, h_fib x v * Real.log (h_fib x v) ∂(stdGaussian V) := by
    intro x
    have hcont_v : Continuous (h_fib x) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).div_const _
    have hnn_v : ∀ v, 0 ≤ h_fib x v := fun v =>
      div_nonneg (hg_nn (x, v)) (lt_of_lt_of_le hδ (hq_ge t.1 x)).le
    have hmass_v : ∫ v : V, h_fib x v ∂(stdGaussian V) = 1 := by
      dsimp [h_fib]
      rw [integral_div]
      have hq_eqx : ∫ v : V, g_t (x, v) ∂(stdGaussian V) = q_t x := (congrFun hq_eq_fib x).symm
      rw [hq_eqx]
      exact div_self (hq_pos x)
    have hkl_v_ne : klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ≠ ⊤ :=
      (smoothPerturb_condVelLaw_props hδ hf hf0 hsupp t.2 x).2.2.1
    have hkl_v_eq : (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal =
        ∫ v : V, h_fib x v * Real.log (h_fib x v) ∂(stdGaussian V) := by
      change (klDiv ((stdGaussian V).withDensity (fun v => ENNReal.ofReal (h_fib x v)))
        (stdGaussian V)).toReal = _
      exact toReal_klDiv_withDensity_ofReal hcont_v.measurable.aemeasurable
        (Eventually.of_forall hnn_v) hmass_v hkl_v_ne
    exact ⟨hkl_v_ne, hkl_v_eq⟩
  have hfib_cont : Continuous (fun x : V =>
      ∫ v : V, h_fib x v * Real.log (h_fib x v) ∂(stdGaussian V)) := by
    have hh2 : Continuous (fun q : V × V => h_fib q.1 q.2) :=
      hg_cont.div (hq_cont.comp continuous_fst) (fun q => hq_pos q.1)
    have hh2_ne : ∀ q : V × V, h_fib q.1 q.2 ≠ 0 := fun q =>
      div_ne_zero (hg_pos q) (hq_pos q.1)
    have hcont2 : Continuous (fun q : V × V => h_fib q.1 q.2 * Real.log (h_fib q.1 q.2)) :=
      hh2.mul (hh2.log hh2_ne)
    refine continuous_of_dominated (F := fun x v => h_fib x v * Real.log (h_fib x v))
      (fun x => (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hfib_pt_bd x v)
      (integrable_const C_fib)
      (Eventually.of_forall fun v => hcont2.comp (continuous_id.prodMk continuous_const))
  have hfib_cont_kl : Continuous (fun x : V =>
      (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal) := by
    have heq : (fun x : V => (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal) =
        fun x => ∫ v : V, h_fib x v * Real.log (h_fib x v) ∂(stdGaussian V) :=
      funext fun x => (hfib_prop x).2
    rw [heq]
    exact hfib_cont
  have hfib_bd : ∀ x : V, ‖(klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal‖ ≤ C_fib := by
    intro x
    rw [(hfib_prop x).2, Real.norm_eq_abs]
    have hc_v : Continuous (h_fib x) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).div_const _
    have hne_v : ∀ v, h_fib x v ≠ 0 := fun v => div_ne_zero (hg_pos (x, v)) (hq_pos x)
    have h_meas_v : Continuous (fun v : V => h_fib x v * Real.log (h_fib x v)) :=
      hc_v.mul (hc_v.log hne_v)
    have h_int_abs : Integrable (fun v : V => |h_fib x v * Real.log (h_fib x v)|) (stdGaussian V) :=
      (integrable_const C_fib).mono' h_meas_v.norm.aestronglyMeasurable
        (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hfib_pt_bd x v)
    refine abs_integral_le_integral_abs.trans
      ((integral_mono h_int_abs (integrable_const C_fib) (hfib_pt_bd x)).trans_eq (by simp))
  have hfib_int : Integrable (fun x : V =>
      (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal)
      (μ_spatial t : Measure V) :=
    (integrable_const C_fib).mono' hfib_cont_kl.aestronglyMeasurable
      (Eventually.of_forall hfib_bd)
  have hsplit := klDiv_density_eq_marginal_add_lintegral_fiber hg_meas hg_nn hg_mass
  dsimp only at hsplit
  have hsplit_eq : klDiv ν_t μ = klDiv (μ_spatial t : Measure V) μX +
      ∫⁻ x : V, ENNReal.ofReal (q_t x) *
        klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ∂μX := by
    have hA_eq : μX.withDensity (fun x => ENNReal.ofReal (∫ y : V, g_t (x, y) ∂(stdGaussian V))) =
        (μ_spatial t : Measure V) := by
      have hq_eqx : ∀ x : V, (∫ y : V, g_t (x, y) ∂(stdGaussian V)) = q_t x :=
        fun x => (congrFun hq_eq_fib x).symm
      simp_rw [hq_eqx]
      rw [hμ_gibbs t]
    have hB_eq : (∫⁻ x : V, ENNReal.ofReal (∫ y : V, g_t (x, y) ∂(stdGaussian V)) *
          klDiv ((stdGaussian V).withDensity fun y =>
            ENNReal.ofReal (if (∫ y : V, g_t (x, y) ∂(stdGaussian V)) = 0 then 1
              else g_t (x, y) / (∫ y : V, g_t (x, y) ∂(stdGaussian V)))) (stdGaussian V) ∂μX) =
        ∫⁻ x : V, ENNReal.ofReal (q_t x) *
          klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ∂μX := by
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      have hq_eqx : (∫ y : V, g_t (x, y) ∂(stdGaussian V)) = q_t x := (congrFun hq_eq_fib x).symm
      have hne0 : q_t x ≠ 0 := hq_pos x
      simp only [hq_eqx, hne0, ↓reduceIte]
      rfl
    calc
      klDiv ν_t μ = klDiv ((μX.prod (stdGaussian V)).withDensity fun p => ENNReal.ofReal (g_t p))
          (μX.prod (stdGaussian V)) := rfl
      _ = klDiv (μX.withDensity fun x => ENNReal.ofReal (∫ y : V, g_t (x, y) ∂(stdGaussian V))) μX +
          ∫⁻ x : V, ENNReal.ofReal (∫ y : V, g_t (x, y) ∂(stdGaussian V)) *
            klDiv ((stdGaussian V).withDensity fun y =>
              ENNReal.ofReal (if (∫ y : V, g_t (x, y) ∂(stdGaussian V)) = 0 then 1
                else g_t (x, y) / (∫ y : V, g_t (x, y) ∂(stdGaussian V))))
              (stdGaussian V) ∂μX := hsplit
      _ = klDiv (μ_spatial t : Measure V) μX +
          ∫⁻ x : V, ENNReal.ofReal (q_t x) *
            klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ∂μX := by
          rw [hA_eq, hB_eq]
  have hlint_eq : (∫⁻ x : V, ENNReal.ofReal (q_t x) *
        klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ∂μX) =
      ∫⁻ x : V, ENNReal.ofReal
        ((klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal)
        ∂(μ_spatial t : Measure V) := by
    rw [hμ_gibbs t, lintegral_withDensity_eq_lintegral_mul₀ hq_meas.ennreal_ofReal.aemeasurable
      hfib_cont_kl.measurable.ennreal_ofReal.aemeasurable]
    refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [ENNReal.ofReal_toReal (hfib_prop x).1]
  have hlint_real : (∫⁻ x : V, ENNReal.ofReal
        ((klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal)
        ∂(μ_spatial t : Measure V)).toReal =
      ∫ x : V, (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal
        ∂(μ_spatial t : Measure V) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfib_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)
  have hlint_ne : (∫⁻ x : V, ENNReal.ofReal (q_t x) *
        klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V) ∂μX) ≠ ⊤ := by
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hfib_int
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hsplit_real : (klDiv ν_t μ).toReal = (klDiv (μ_spatial t : Measure V) μX).toReal +
      ∫ x : V, (klDiv (smoothPerturbCondVelLaw δ f t.1 x) (stdGaussian V)).toReal
        ∂(μ_spatial t : Measure V) := by
    have htr := congrArg ENNReal.toReal hsplit_eq
    rw [ENNReal.toReal_add hkl_x_ne hlint_ne, hlint_eq, hlint_real] at htr
    exact htr
  refine ⟨hkl_tot_ne, hkl_tot_eq, hkl_x_ne, hkl_x_eq1, hkl_x_eq2, hfib_int, by linarith⟩

/-- Control pairing identity between spatial average `smoothPerturbAvgControl` and full phase space `W`. -/
private lemma regular_comparison_ctrl_eq {T : ℝ} (hT : 0 ≤ T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (t : Icc 0 T) (T_t : V → V) (hT_meas : Measurable T_t)
    (hT_int : Integrable (fun x : V => ‖x - T_t x‖) (μ_spatial t : Measure V)) :
    (∫ x : V, ⟪smoothPerturbAvgControl δ f W (t.1, x), x - T_t x⟫
        ∂(μ_spatial t : Measure V)) =
      ∫ z : P, ⟪W (t.1, z), z.1 - T_t z.1⟫ ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μX : Measure V := gibbsMeasure volume U hZ
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μX.prod (stdGaussian V)) := gibbsMeasure_product_prob hZ
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, _, _⟩ := smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
  let q_t : V → ℝ := smoothPerturbMarginal δ f t.1
  have hq_meas : Measurable q_t :=
    (hcd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hq_nn : ∀ x : V, 0 ≤ q_t x := fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).le
  have hnorm_μX : Integrable (fun x : V => ‖x - T_t x‖) μX := by
    have hmul_int : Integrable (fun x : V => q_t x * ‖x - T_t x‖) μX := by
      have h0 : Integrable (fun x : V => ‖x - T_t x‖)
          (μX.withDensity (fun x => ENNReal.ofReal (q_t x))) := by
        simpa only [μX, q_t, ← hμ_gibbs t] using hT_int
      rw [integrable_withDensity_iff_integrable_smul₀' hq_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      refine h0.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
    refine (hmul_int.div_const δ).mono'
      ((measurable_id.sub hT_meas).norm.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have hnorm_nn : 0 ≤ ‖x - T_t x‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm_nn, le_div_iff₀ hδ, mul_comm (q_t x)]
    exact mul_le_mul_of_nonneg_left (hq_ge t.1 x) hnorm_nn
  obtain ⟨M_W, hM_W⟩ : ∃ C : ℝ, ∀ z : P, ‖W (t.1, z)‖ ≤ C := by
    have hcomp : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : P) R)
    obtain ⟨C₀, hC₀⟩ := hcomp.bddAbove_image hW.continuous.norm.continuousOn
    refine ⟨max C₀ 0, fun z => ?_⟩
    by_cases hz : z ∈ closedBall (0 : P) R
    · exact (hC₀ ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩).trans (le_max_left _ _)
    · rw [(hsupp (t.1, z) hz).2, norm_zero]
      exact le_max_right _ _
  have hint_prod : Integrable (fun z : P => ⟪W (t.1, z), z.1 - T_t z.1⟫) (μX.prod (stdGaussian V)) := by
    have hmeas : AEStronglyMeasurable (fun z : P => ⟪W (t.1, z), z.1 - T_t z.1⟫)
        (μX.prod (stdGaussian V)) := by
      have hWc : Continuous (fun z : P => W (t.1, z)) :=
        hW.continuous.comp (continuous_const.prodMk continuous_id)
      have hdiff : Measurable (fun z : P => z.1 - T_t z.1) :=
        measurable_fst.sub (hT_meas.comp measurable_fst)
      exact (continuous_inner.measurable.comp (hWc.measurable.prodMk hdiff)).aestronglyMeasurable
    have hdom : Integrable (fun z : P => M_W * ‖z.1 - T_t z.1‖) (μX.prod (stdGaussian V)) :=
      (hnorm_μX.comp_fst (stdGaussian V)).const_mul M_W
    refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM_W z) (norm_nonneg _))
  have hLHS_rew : (∫ x : V, ⟪smoothPerturbAvgControl δ f W (t.1, x), x - T_t x⟫
      ∂(μ_spatial t : Measure V)) =
      ∫ x : V, ∫ v : V, ⟪W (t.1, (x, v)), x - T_t x⟫ ∂(stdGaussian V) ∂μX := by
    rw [hμ_gibbs t, integral_withDensity_eq_integral_toReal_smul₀ hq_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul, ← real_inner_smul_left]
    have hq_pos : 0 < q_t x := lt_of_lt_of_le hδ (hq_ge t.1 x)
    have hsm : q_t x • smoothPerturbAvgControl δ f W (t.1, x) =
        ∫ v : V, W (t.1, (x, v)) ∂(stdGaussian V) := by
      dsimp [smoothPerturbAvgControl]
      rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
    rw [hsm]
    have hW_x_int : Integrable (fun v : V => W (t.1, (x, v))) (stdGaussian V) :=
      (integrable_const M_W).mono'
        ((hW.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun v => hM_W (x, v))
    rw [real_inner_comm, ← integral_inner hW_x_int (x - T_t x)]
    exact integral_congr_ae (Eventually.of_forall fun v => real_inner_comm _ _)
  rw [hLHS_rew, integral_prod _ hint_prod]

/-- Static comparison inequality for smooth compact perturbations at any `t ∈ Ioo 0 T` (Lemma 4.2). -/
private lemma regular_comparison_static_bound {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {M_U K : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U)
    (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
        let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
        let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
        (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F))))
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (hμ_vol : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x))))
    (hμ2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤)
    (hac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (T_t : V → V)
    (hT_meas : Measurable T_t)
    (hT_push : (μ_spatial ⟨t, Ioo_subset_Icc_self ht⟩ : Measure V).map T_t = (σ : Measure V))
    (hT_opt : (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ)
        ∂(μ_spatial ⟨t, Ioo_subset_Icc_self ht⟩ : Measure V)) =
      transportCost 2 (μ_spatial ⟨t, Ioo_subset_Icc_self ht⟩) σ) :
    let t_sub : Icc 0 T := ⟨t, Ioo_subset_Icc_self ht⟩
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let m : ℝ × V → V := smoothPerturbVel δ f
    let H_tot : ℝ := (klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t, z)))) μ).toReal
    let H_x : ℝ := (klDiv (μ_spatial t_sub : Measure V) μX).toReal
    let H_v : ℝ := H_tot - H_x
    let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
    let D_t : ℝ := (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t_sub) σ).toReal
    (∫ x : V, (‖m (t, x)‖ ^ 2 + ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫)
        ∂(μ_spatial t_sub : Measure V)) +
      (H_tot - H_σ + K * D_t) ≤
      3 * H_v + ∫ z : P, ⟪W (t, z), z.1 - T_t z.1⟫ ∂μ := by
  intro t_sub μX μ m H_tot H_x H_v H_σ D_t
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure μ := gibbsMeasure_product_prob hZ
  let μ_t : Measure V := (μ_spatial t_sub : Measure V)
  have : IsProbabilityMeasure μ_t := (μ_spatial t_sub).prop
  -- 1. Brenier potential on `univ` and identification `T_t =ᵐ[volume] gradient ψ`
  obtain ⟨T_b, hTb_meas, πT, hπ_eq, hπ_cpl, hπ_cost, _, U_dom, ψ, hU_open, hU_conv, hU_null,
      hψ_conv, hψ_grad⟩ :=
    MathlibExt.MeasureTheory.BrenierWanted.brenier (μ_spatial t_sub) σ (hμ2 t_sub) hσ2 (hac t_sub).1
  have hTb_pair : Measurable (fun x : V => (x, T_b x)) := measurable_id.prodMk hTb_meas
  have hTb_push : μ_t.map T_b = (σ : Measure V) := by
    have hh := hπ_cpl.2.symm
    change ((πT : Measure (V × V)).map Prod.snd) = (σ : Measure V) at hh
    rw [hπ_eq, Measure.map_map measurable_snd hTb_pair] at hh
    exact hh
  have hTb_opt : (∫⁻ x : V, edist x (T_b x) ^ (2 : ℝ) ∂μ_t) = transportCost 2 (μ_spatial t_sub) σ := by
    have hmc : Measurable (fun z : V × V => edist z.1 z.2 ^ (2 : ℝ)) :=
      measurable_edist.pow_const (2 : ℝ)
    simpa only [hπ_eq, lintegral_map hmc hTb_pair] using hπ_cost
  obtain ⟨_, _, _, _, huniq_u⟩ :=
    exists_optimal_map_ae_unique (μ_spatial t_sub) σ (hμ2 t_sub) hσ2 (hac t_sub).1
  have hTt_ae_Tb : T_t =ᵐ[μ_t] T_b :=
    (huniq_u T_t hT_meas hT_push hT_opt).trans (huniq_u T_b hTb_meas hTb_push hTb_opt).symm
  have hU_dom_univ : U_dom = univ :=
    convex_open_eq_univ_of_volume_compl_eq_zero hU_open hU_conv ((hac t_sub).2 hU_null)
  have hψ_univ : ConvexOn ℝ univ ψ := by rwa [← hU_dom_univ]
  have hTt_ae_grad_μ : T_t =ᵐ[μ_t] gradient ψ := by
    filter_upwards [hTt_ae_Tb, hψ_grad] with x hx1 hx2
    rw [hx1, hx2.gradient]
  have hTt_ae_grad_vol : T_t =ᵐ[volume] gradient ψ := (hac t_sub).2.ae_eq hTt_ae_grad_μ
  -- 2. Moment and potential integrability
  obtain ⟨hx_sq_int, hx_1_int⟩ := integrable_sq_of_lintegral_lt_top (hμ2 t_sub)
  obtain ⟨hT_sq_int, hT_1_int⟩ := integrable_pushforward_sq hσ2 hT_meas hT_push
  have hx_norm_meas : AEStronglyMeasurable (fun x : V => ‖x‖) μ_t := continuous_norm.aestronglyMeasurable
  have hT_norm_meas : AEStronglyMeasurable (fun x : V => ‖T_t x‖) μ_t :=
    hT_meas.norm.aestronglyMeasurable
  have hxT_prod_int : Integrable (fun x : V => ‖x‖ * ‖T_t x‖) μ_t := by
    refine ((hx_sq_int.add hT_sq_int).div_const 2).mono' (hx_norm_meas.mul hT_norm_meas)
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖x‖ - ‖T_t x‖)]
  have hdiff_sq_int : Integrable (fun x : V => ‖x - T_t x‖ ^ 2) μ_t := by
    refine ((hx_sq_int.add hT_sq_int).const_mul 2).mono'
      ((continuous_id.measurable.sub hT_meas).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖x - T_t x‖ ≤ ‖x‖ + ‖T_t x‖ := norm_sub_le x (T_t x)
    calc
      ‖x - T_t x‖ ^ 2 ≤ (‖x‖ + ‖T_t x‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - T_t x), norm_nonneg x, norm_nonneg (T_t x)]) htri
      _ ≤ 2 * (‖x‖ ^ 2 + ‖T_t x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - ‖T_t x‖)]
  have hdiff_1_int : Integrable (fun x : V => ‖x - T_t x‖) μ_t := by
    refine (hx_1_int.add hT_1_int).mono' (continuous_id.measurable.sub hT_meas).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_sub_le x (T_t x)
  have hD_eq : D_t = (1 / 2 : ℝ) * ∫ x : V, ‖x - T_t x‖ ^ 2 ∂μ_t := by
    have hcost_real : (transportCost 2 (μ_spatial t_sub) σ).toReal = ∫ x : V, ‖x - T_t x‖ ^ 2 ∂μ_t := by
      rw [← hT_opt]
      have hcongr : (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂μ_t) =
          ∫⁻ x : V, ENNReal.ofReal (‖x - T_t x‖ ^ 2) ∂μ_t := by
        refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdiff_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)
    dsimp [D_t]
    rw [hcost_real]
  obtain ⟨_, hgradU_le⟩ := norm_gradient_le_of_hessian_bdd hU hM_U
  obtain ⟨C_U, _, hU_le⟩ := abs_potential_le_of_hessian_bdd hU hM_U
  have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (contDiff_infty_iff_fderiv.mp hU).2
  have hU_int : Integrable U μ_t := by
    refine (((integrable_const (1 : ℝ)).add hx_sq_int).const_mul C_U).mono'
      hU.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact hU_le x
  have hUT_int : Integrable (fun x : V => U (T_t x)) μ_t := by
    refine (((integrable_const (1 : ℝ)).add hT_sq_int).const_mul C_U).mono'
      (hU.continuous.measurable.comp hT_meas).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact hU_le (T_t x)
  have hgradU_pair_int : Integrable (fun x : V => ⟪gradient U x, x - T_t x⟫) μ_t := by
    let B : V → ℝ := fun x =>
      ‖gradient U 0‖ * (‖x‖ + ‖T_t x‖) + M_U * (‖x‖ ^ 2 + ‖x‖ * ‖T_t x‖)
    have hB_int : Integrable B μ_t :=
      ((hx_1_int.add hT_1_int).const_mul _).add ((hx_sq_int.add hxT_prod_int).const_mul _)
    refine hB_int.mono'
      ((continuous_inner.measurable.comp
        (hgradU_cd.continuous.measurable.prodMk (measurable_id.sub hT_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪gradient U x, x - T_t x⟫| ≤ ‖gradient U x‖ * ‖x - T_t x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖gradient U 0‖ + M_U * ‖x‖) * (‖x‖ + ‖T_t x‖) :=
        mul_le_mul (hgradU_le x) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ = B x := by dsimp [B]; ring
  -- 3. Smooth perturbation properties & convex stress IBP
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, ⟨M_f, _, _, hq_le⟩, h_out⟩ :=
    smoothPerturb_support_and_bounds hT.le hδ hf hf0 hsupp
  obtain ⟨⟨C_tr, hCtr_nn, htr_bd⟩, ⟨C_div, hCdiv_nn, hdiv_bd⟩⟩ :=
    smoothPerturb_trace_and_divMat_bounds hU hZ hM_U hδ hf hf0 hW hsupp (Ioo_subset_Icc_self ht)
  let tilde_ρ : ℝ × V → ℝ := smoothPerturbSpatialDensity U δ f
  let M : V → Matrix (Fin d) (Fin d) ℝ := fun y => smoothPerturbStress U δ f (t, y)
  have htrho_meas : Measurable (fun x : V => tilde_ρ (t, x)) :=
    (hcd.2.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have htrho_nn : ∀ x : V, 0 ≤ tilde_ρ (t, x) := fun x =>
    mul_nonneg (lt_of_lt_of_le hδ (hq_ge t x)).le (gibbs_density_pos hZ x).le
  have hvol_t : μ_t = volume.withDensity (fun x : V => ENNReal.ofReal (tilde_ρ (t, x))) := hμ_vol t_sub
  have hvol_of_μ : ∀ {φ : V → ℝ}, Integrable φ μ_t →
      Integrable (fun x : V => tilde_ρ (t, x) * φ x) volume ∧
      ∫ x : V, tilde_ρ (t, x) * φ x ∂volume = ∫ x : V, φ x ∂μ_t := by
    intro φ hφ
    have hφ' : Integrable φ (volume.withDensity (fun x : V => ENNReal.ofReal (tilde_ρ (t, x)))) := by
      simpa only [← hvol_t] using hφ
    rw [integrable_withDensity_iff_integrable_smul₀' htrho_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hφ'
    have hi : Integrable (fun x : V => tilde_ρ (t, x) * φ x) volume := by
      refine hφ'.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (htrho_nn x), smul_eq_mul]
    have heq : ∫ x : V, φ x ∂μ_t = ∫ x : V, tilde_ρ (t, x) * φ x ∂volume := by
      rw [hvol_t, integral_withDensity_eq_integral_toReal_smul₀ htrho_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (htrho_nn x), smul_eq_mul]
    exact ⟨hi, heq.symm⟩
  have hμ_of_vol : ∀ {φ : V → ℝ}, Integrable (fun x : V => tilde_ρ (t, x) * φ x) volume →
      Integrable φ μ_t ∧
      ∫ x : V, φ x ∂μ_t = ∫ x : V, tilde_ρ (t, x) * φ x ∂volume := by
    intro φ hφ
    have hsm : Integrable (fun x : V => (ENNReal.ofReal (tilde_ρ (t, x))).toReal • φ x) volume := by
      refine hφ.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (htrho_nn x), smul_eq_mul]
    have hi : Integrable φ μ_t := by
      rw [hvol_t, integrable_withDensity_iff_integrable_smul₀' htrho_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hsm
    exact ⟨hi, (hvol_of_μ hi).2.symm⟩
  have hM_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j) := fun i j =>
    ((hcd.2.2.2.2.2.1 i j).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hM_psd : ∀ x : V, (M x).PosSemidef := fun x =>
    posSemidef_smul_nonneg (smoothPerturb_condVelLaw_props hδ hf hf0 hsupp (Ioo_subset_Icc_self ht) x).2.2.2.2.2
      (htrho_nn x)
  have hdiv_cont : Continuous (divMat M) := by
    change Continuous (divMat fun y => smoothPerturbStress U δ f (t, y))
    have : divMat M = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i =>
        ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ)) := rfl
    rw [this]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    exact continuous_finsetSum Finset.univ fun j _ =>
      ((hM_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hM_tr_cont : Continuous (fun x : V => (M x).trace) :=
    continuous_finsetSum Finset.univ fun i _ => (hM_cd i i).continuous
  have hM_tr_eq : ∀ x : V, (M x).trace = tilde_ρ (t, x) * (smoothPerturbCov δ f (t, x)).trace := fun x => by
    change (tilde_ρ (t, x) • smoothPerturbCov δ f (t, x)).trace = _
    rw [Matrix.trace_smul, smul_eq_mul]
  have hT_div : Integrable (fun x : V => ⟪gradient ψ x, divMat M x⟫) volume := by
    have hdom := (hvol_of_μ (hT_1_int.add hxT_prod_int)).1.const_mul C_div
    have hm_vol : AEStronglyMeasurable (fun x : V => ⟪T_t x, divMat M x⟫) volume :=
      (continuous_inner.measurable.comp (hT_meas.prodMk hdiv_cont.measurable)).aestronglyMeasurable
    refine hdom.mono' (hm_vol.congr (hTt_ae_grad_vol.mono fun x hx => by dsimp only; rw [hx])) ?_
    refine hTt_ae_grad_vol.mono fun x hx => ?_
    rw [← hx, Real.norm_eq_abs]
    calc
      |⟪T_t x, divMat M x⟫| ≤ ‖T_t x‖ * ‖divMat M x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T_t x‖ * (C_div * tilde_ρ (t, x) * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left (hdiv_bd x) (norm_nonneg _)
      _ = C_div * (tilde_ρ (t, x) * (‖T_t x‖ + ‖x‖ * ‖T_t x‖)) := by ring
  have hT_trace : Integrable (fun x : V => (M x).trace * ‖gradient ψ x‖) volume := by
    have hdom := (hvol_of_μ hT_1_int).1.const_mul C_tr
    have hm_vol : AEStronglyMeasurable (fun x : V => (M x).trace * ‖T_t x‖) volume :=
      (hM_tr_cont.measurable.mul hT_meas.norm).aestronglyMeasurable
    refine hdom.mono' (hm_vol.congr (hTt_ae_grad_vol.mono fun x hx => by dsimp only; rw [hx])) ?_
    refine hTt_ae_grad_vol.mono fun x hx => ?_
    rw [← hx, Real.norm_eq_abs, abs_mul, hM_tr_eq x,
      abs_of_nonneg (mul_nonneg (htrho_nn x) (htr_bd x).1), abs_of_nonneg (norm_nonneg _)]
    calc
      tilde_ρ (t, x) * (smoothPerturbCov δ f (t, x)).trace * ‖T_t x‖
        ≤ tilde_ρ (t, x) * C_tr * ‖T_t x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (htr_bd x).2 (htrho_nn x)) (norm_nonneg _)
      _ = C_tr * (tilde_ρ (t, x) * ‖T_t x‖) := by ring
  have hid_div : Integrable (fun x : V => ⟪x, divMat M x⟫) volume := by
    have hdom := (hvol_of_μ (hx_1_int.add hx_sq_int)).1.const_mul C_div
    refine hdom.mono' (continuous_inner.comp (continuous_id.prodMk hdiv_cont)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪x, divMat M x⟫| ≤ ‖x‖ * ‖divMat M x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (C_div * tilde_ρ (t, x) * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left (hdiv_bd x) (norm_nonneg _)
      _ = C_div * (tilde_ρ (t, x) * (‖x‖ + ‖x‖ ^ 2)) := by ring
  have hM_tr_int : Integrable (fun x : V => (M x).trace) volume := by
    have hdom := (hvol_of_μ (integrable_const (1 : ℝ) : Integrable (fun _ : V => (1 : ℝ)) μ_t)).1.const_mul C_tr
    refine hdom.mono' hM_tr_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, hM_tr_eq x, abs_of_nonneg (mul_nonneg (htrho_nn x) (htr_bd x).1)]
    calc
      tilde_ρ (t, x) * (smoothPerturbCov δ f (t, x)).trace ≤ tilde_ρ (t, x) * C_tr :=
        mul_le_mul_of_nonneg_left (htr_bd x).2 (htrho_nn x)
      _ = C_tr * (tilde_ρ (t, x) * 1) := by ring
  have hM_tr_norm : Integrable (fun x : V => (M x).trace * ‖x‖) volume := by
    have hdom := (hvol_of_μ hx_1_int).1.const_mul C_tr
    refine hdom.mono' (hM_tr_cont.mul continuous_norm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, hM_tr_eq x,
      abs_of_nonneg (mul_nonneg (htrho_nn x) (htr_bd x).1), abs_of_nonneg (norm_nonneg _)]
    calc
      tilde_ρ (t, x) * (smoothPerturbCov δ f (t, x)).trace * ‖x‖ ≤ tilde_ρ (t, x) * C_tr * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (htr_bd x).2 (htrho_nn x)) (norm_nonneg _)
      _ = C_tr * (tilde_ρ (t, x) * ‖x‖) := by ring
  let G : V → Matrix (Fin d) (Fin d) ℝ := fun x => SpaceTimeHWI.Analysis.alexandrovMatrix ψ x
  obtain ⟨hMG_int, hibp_le⟩ :=
    convex_displacement_stress_ibp_le hψ_univ hM_cd hM_psd hT_div hT_trace hid_div hM_tr_int hM_tr_norm
  have hMG_vol_eq : (fun x : V => (M x * G x).trace) =
      fun x => tilde_ρ (t, x) * (smoothPerturbCov δ f (t, x) * G x).trace := by
    funext x
    change (tilde_ρ (t, x) • smoothPerturbCov δ f (t, x) * G x).trace = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hSG_int_pair := hμ_of_vol (by rwa [← hMG_vol_eq])
  have hSG_int : Integrable (fun x : V => (smoothPerturbCov δ f (t, x) * G x).trace) μ_t :=
    hSG_int_pair.1
  have hS_tr_int : Integrable (fun x : V => (smoothPerturbCov δ f (t, x)).trace) μ_t := by
    refine (integrable_const C_tr).mono'
      (continuous_finsetSum Finset.univ fun i _ =>
        ((hcd.2.2.2.2.1 i i).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (htr_bd x).1]
    exact (htr_bd x).2
  have hibp_μ : ∫ x : V, ⟪-divMat M x, x - T_t x⟫ ∂volume ≤
      ∫ x : V, ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace) ∂μ_t := by
    have hlhs : ∫ x : V, ⟪x - gradient ψ x, -divMat M x⟫ ∂volume =
        ∫ x : V, ⟪-divMat M x, x - T_t x⟫ ∂volume := by
      refine integral_congr_ae (hTt_ae_grad_vol.mono fun x hx => ?_)
      dsimp only
      rw [← hx, real_inner_comm]
    have hrhs1 : ∫ x : V, ((M x).trace - (M x * G x).trace) ∂volume =
        (∫ x : V, (M x).trace ∂volume) - ∫ x : V, (M x * G x).trace ∂volume :=
      integral_sub hM_tr_int hMG_int
    have hm_eq : ∫ x : V, (M x).trace ∂volume = ∫ x : V, (smoothPerturbCov δ f (t, x)).trace ∂μ_t := by
      simpa only [hM_tr_eq] using (hvol_of_μ hS_tr_int).2
    have hrhs : ∫ x : V, ((M x).trace - (M x * G x).trace) ∂volume =
        ∫ x : V, ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace) ∂μ_t := by
      rw [hrhs1, hm_eq, hMG_vol_eq, ← hSG_int_pair.2, integral_sub hS_tr_int hSG_int]
    linarith [hibp_le]
  -- 4. Momentum substitution in the acceleration integral
  have hdiv_pair_vol : Integrable (fun x : V => ⟪-divMat M x, x - T_t x⟫) volume := by
    have hx_diff_int : Integrable (fun x : V => ‖x‖ * ‖x - T_t x‖) μ_t := by
      refine (hx_sq_int.add hxT_prod_int).mono'
        (hx_norm_meas.mul (continuous_id.measurable.sub hT_meas).norm.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans_eq (by ring)
    have hdom := (hvol_of_μ (hdiff_1_int.add hx_diff_int)).1.const_mul C_div
    refine hdom.mono'
      ((continuous_inner.measurable.comp (hdiv_cont.neg.measurable.prodMk (measurable_id.sub hT_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪-divMat M x, x - T_t x⟫| ≤ ‖-divMat M x‖ * ‖x - T_t x‖ := abs_real_inner_le_norm _ _
      _ ≤ (C_div * tilde_ρ (t, x) * (1 + ‖x‖)) * ‖x - T_t x‖ := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hdiv_bd x) (norm_nonneg _)
      _ = C_div * (tilde_ρ (t, x) * (‖x - T_t x‖ + ‖x‖ * ‖x - T_t x‖)) := by ring
  let avgW : ℝ × V → V := smoothPerturbAvgControl δ f W
  obtain ⟨M_avgW, hM_avgW⟩ : ∃ C : ℝ, ∀ x : V, ‖avgW (t, x)‖ ≤ C := by
    have hcomp : IsCompact (Icc 0 T ×ˢ closedBall (0 : V) R) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : V) R)
    obtain ⟨C₀, hC₀⟩ := hcomp.bddAbove_image hcd.2.2.2.2.2.2.continuous.norm.continuousOn
    refine ⟨max C₀ 0, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact (hC₀ ⟨(t, x), ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩).trans
        (le_max_left _ _)
    · rw [not_le] at hx
      dsimp only [avgW]
      rw [(h_out t x hx).2.2.2.2, norm_zero]
      exact le_max_right _ _
  have havgW_pair_int : Integrable (fun x : V => ⟪avgW (t, x), x - T_t x⟫) μ_t := by
    refine (hdiff_1_int.const_mul M_avgW).mono'
      ((continuous_inner.measurable.comp
        ((hcd.2.2.2.2.2.2.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
          (measurable_id.sub hT_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM_avgW x) (norm_nonneg _))
  have hm_norm_sq_int : Integrable (fun x : V => ‖m (t, x)‖ ^ 2) μ_t := by
    obtain ⟨M_m, hM_m⟩ : ∃ C : ℝ, ∀ x : V, ‖m (t, x)‖ ≤ C := by
      have hcomp : IsCompact (Icc 0 T ×ˢ closedBall (0 : V) R) :=
        isCompact_Icc.prod (isCompact_closedBall (0 : V) R)
      obtain ⟨C₀, hC₀⟩ := hcomp.bddAbove_image hcd.2.2.1.continuous.norm.continuousOn
      refine ⟨max C₀ 0, fun x => ?_⟩
      by_cases hx : ‖x‖ ≤ R
      · exact (hC₀ ⟨(t, x), ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩).trans
          (le_max_left _ _)
      · rw [not_le] at hx
        dsimp only [m]
        rw [(h_out t x hx).2.2.1, norm_zero]
        exact le_max_right _ _
    refine (integrable_const (M_m ^ 2)).mono'
      ((hcd.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (m (t, x)), le_trans (norm_nonneg _) (hM_m 0)]) (hM_m x)
  have hm_acc_vol_eq : (fun x : V => tilde_ρ (t, x) * ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫) =
      fun x => ⟪-divMat M x, x - T_t x⟫ - tilde_ρ (t, x) * ⟪gradient U x, x - T_t x⟫ +
        tilde_ρ (t, x) * ⟪avgW (t, x), x - T_t x⟫ := by
    funext x
    have hmom := (smoothPerturb_pointwise_continuity_and_momentum hU hZ hδ hf hf0 hW hsupp hdiv t ht x).2
    dsimp only [tilde_ρ, m, M, avgW] at hmom ⊢
    rw [← real_inner_smul_left, hmom]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have h1_vol : Integrable (fun x : V => ⟪-divMat M x, x - T_t x⟫) volume := hdiv_pair_vol
  have h2_vol : Integrable (fun x : V => tilde_ρ (t, x) * ⟪gradient U x, x - T_t x⟫) volume :=
    (hvol_of_μ hgradU_pair_int).1
  have h3_vol : Integrable (fun x : V => tilde_ρ (t, x) * ⟪avgW (t, x), x - T_t x⟫) volume :=
    (hvol_of_μ havgW_pair_int).1
  have hm_acc_vol_int : Integrable (fun x : V => tilde_ρ (t, x) * ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫)
      volume := by
    rw [hm_acc_vol_eq]
    exact (h1_vol.sub h2_vol).add h3_vol
  have hm_acc_int : Integrable (fun x : V => ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫) μ_t :=
    (hμ_of_vol hm_acc_vol_int).1
  have hm_acc_eq : ∫ x : V, ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫ ∂μ_t =
      (∫ x : V, ⟪-divMat M x, x - T_t x⟫ ∂volume) -
        (∫ x : V, ⟪gradient U x, x - T_t x⟫ ∂μ_t) +
        ∫ x : V, ⟪avgW (t, x), x - T_t x⟫ ∂μ_t := by
    rw [← (hvol_of_μ hm_acc_int).2, hm_acc_vol_eq,
      integral_add (f := fun x => ⟪-divMat M x, x - T_t x⟫ - tilde_ρ (t, x) * ⟪gradient U x, x - T_t x⟫)
        (g := fun x => tilde_ρ (t, x) * ⟪avgW (t, x), x - T_t x⟫) (h1_vol.sub h2_vol) h3_vol,
      integral_sub (f := fun x => ⟪-divMat M x, x - T_t x⟫)
        (g := fun x => tilde_ρ (t, x) * ⟪gradient U x, x - T_t x⟫) h1_vol h2_vol,
      (hvol_of_μ hgradU_pair_int).2, (hvol_of_μ havgW_pair_int).2]
  -- 5. Transport Jacobian & spatial entropy identity
  have hσ_kl_unfold := klDiv_ne_top_iff.mp hσ_ent
  have hσ_ac : (σ : Measure V) ≪ μX := hσ_kl_unfold.1
  have hσ_llr : Integrable (llr (σ : Measure V) μX) (σ : Measure V) := hσ_kl_unfold.2
  let s : V → ℝ := fun y => ((σ : Measure V).rnDeriv μX y).toReal
  let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
  have hu_meas : Measurable u := ((Real.continuous_exp.comp hU.continuous.neg).div_const _).measurable
  have hs_meas : Measurable s := (Measure.measurable_rnDeriv (σ : Measure V) μX).ennreal_toReal
  have hs_nn : ∀ y : V, 0 ≤ s y := fun y => ENNReal.toReal_nonneg
  have hσ_eq_μX : (σ : Measure V) = μX.withDensity (fun y => ENNReal.ofReal (s y)) := by
    have hμX_fin : IsFiniteMeasure μX :=
      ⟨by rw [(isProbabilityMeasure_gibbsMeasure hZ).measure_univ]; exact ENNReal.one_lt_top⟩
    have hμX_sf : SigmaFinite μX := @IsFiniteMeasure.toSigmaFinite V _ μX hμX_fin
    have h_dec : (σ : Measure V).HaveLebesgueDecomposition μX :=
      @Measure.haveLebesgueDecomposition_of_sigmaFinite V _ (σ : Measure V) μX inferInstance hμX_sf
    have h1 := (@Measure.withDensity_rnDeriv_eq V _ (σ : Measure V) μX h_dec hσ_ac).symm
    have h2 : μX.withDensity ((σ : Measure V).rnDeriv μX) =
        μX.withDensity (fun y => ENNReal.ofReal (s y)) := by
      refine withDensity_congr_ae ((Measure.rnDeriv_lt_top (σ : Measure V) μX).mono fun y hy => ?_)
      exact (ENNReal.ofReal_toReal hy.ne).symm
    exact h1.trans h2
  have hσ_eq_vol : (σ : Measure V) =
      volume.withDensity (fun y => ENNReal.ofReal (s y * u y)) := by
    rw [hσ_eq_μX]
    dsimp only [μX]
    rw [gibbsMeasure, ← withDensity_mul _ hu_meas.ennreal_ofReal hs_meas.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Pi.mul_apply, u]
    rw [← ENNReal.ofReal_mul (gibbs_density_pos hZ y).le, mul_comm]
  have hs_log_int : Integrable (fun y : V => Real.log (s y)) (μ_t.map T_t) := by
    rw [hT_push]
    exact hσ_llr
  have hH_σ_eq : H_σ = ∫ y : V, Real.log (s y) ∂(μ_t.map T_t) := by
    dsimp [H_σ]
    rw [hT_push]
    change (klDiv (σ : Measure V) μX).toReal = ∫ y : V, llr (σ : Measure V) μX y ∂(σ : Measure V)
    simpa only [probReal_univ, add_sub_cancel_right] using toReal_klDiv hσ_ac hσ_llr
  let q_t : V → ℝ := smoothPerturbMarginal δ f t
  have hq_cont_t : Continuous q_t := hcd.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hq_pos_t : ∀ x : V, q_t x ≠ 0 := fun x => (lt_of_lt_of_le hδ (hq_ge t x)).ne'
  have hq_meas : Measurable q_t := hq_cont_t.measurable
  have hq_nn : ∀ x : V, 0 ≤ q_t x := fun x => (lt_of_lt_of_le hδ (hq_ge t x)).le
  have hq_log_bd : ∀ x : V, |Real.log (q_t x)| ≤ max |Real.log δ| |Real.log (δ + M_f)| := by
    intro x
    have hlow : δ ≤ q_t x := hq_ge t x
    have hhigh : q_t x ≤ δ + M_f := hq_le t (Ioo_subset_Icc_self ht) x
    have hpos : 0 < q_t x := lt_of_lt_of_le hδ hlow
    have hlog1 : Real.log δ ≤ Real.log (q_t x) := Real.log_le_log hδ hlow
    have hlog2 : Real.log (q_t x) ≤ Real.log (δ + M_f) := Real.log_le_log hpos hhigh
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
      hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hq_log_int : Integrable (fun x : V => Real.log (q_t x)) μ_t :=
    (integrable_const _).mono' ((hq_cont_t.log hq_pos_t).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hq_log_bd x)
  have hμt_eq_q : μ_t = volume.withDensity
      (fun x : V => ENNReal.ofReal (q_t x * (Real.exp (-U x) / ∫ z : V, Real.exp (-U z)))) := hvol_t
  have hpush_vol : μ_t.map T_t = volume.withDensity
      (fun y : V => ENNReal.ofReal (s y * (Real.exp (-U y) / ∫ z : V, Real.exp (-U z)))) := by
    rw [hT_push]; exact hσ_eq_vol
  obtain ⟨hlogG_int, h_ent_id⟩ := transport_entropy_identity hψ_univ hT_meas hTt_ae_grad_vol
    (gibbs_partition_pos hZ) hU.continuous.measurable hq_meas (Eventually.of_forall hq_nn)
    hs_meas (Eventually.of_forall hs_nn) hμt_eq_q hpush_vol hq_log_int hs_log_int hU_int hUT_int
  have hG_det_pos : ∀ᵐ x ∂μ_t, 0 < (G x).det := by
    have href_pos : ∀ x : V, 0 < u x := fun x => gibbs_density_pos hZ x
    have hjac := ae_transport_jacobian hψ_univ hT_meas hTt_ae_grad_vol
      (hq_meas.mul hu_meas) (Eventually.of_forall fun x => mul_nonneg (hq_nn x) (href_pos x).le)
      (hs_meas.mul hu_meas) (Eventually.of_forall fun y => mul_nonneg (hs_nn y) (href_pos y).le)
      hμt_eq_q hpush_vol
    exact hjac.mono fun _ h => h.1
  -- 6. Semiconvexity remainder & pointwise Gaussian entropy bound
  have hsemi_le : (∫ x : V, (U x - U (T_t x) - ⟪gradient U x, x - T_t x⟫) ∂μ_t) ≤ -(K * D_t) := by
    have hpt : ∀ x : V, U x - U (T_t x) - ⟪gradient U x, x - T_t x⟫ ≤ -(K / 2) * ‖x - T_t x‖ ^ 2 := by
      intro x
      have hq := quadratic_lower_bound_of_hessian_lower_bound (hU.of_le (by simp)) hK x (T_t x)
      have hgr : ⟪gradient U x, T_t x - x⟫ = fderiv ℝ U x (T_t x - x) := inner_gradient_left
      have hneg : ⟪gradient U x, T_t x - x⟫ = -⟪gradient U x, x - T_t x⟫ := by
        rw [show T_t x - x = -(x - T_t x) by abel, inner_neg_right]
      have hnorm_sym : ‖T_t x - x‖ ^ 2 = ‖x - T_t x‖ ^ 2 := by rw [norm_sub_rev]
      rw [← hgr, hneg, hnorm_sym] at hq
      linarith [hq]
    have hint_lhs : Integrable (fun x : V => U x - U (T_t x) - ⟪gradient U x, x - T_t x⟫) μ_t :=
      (hU_int.sub hUT_int).sub hgradU_pair_int
    refine (integral_mono hint_lhs (hdiff_sq_int.const_mul (-(K / 2))) hpt).trans_eq ?_
    rw [integral_const_mul, hD_eq]
    ring
  have hent_props := regular_comparison_entropy_props hT.le hU hZ hδ hf hf0 hsupp hmass μ_spatial
    hμ_gibbs t_sub
  have hH_x_minus_σ : H_x - H_σ = ∫ x : V, (Real.log (G x).det + U x - U (T_t x)) ∂μ_t := by
    dsimp only [H_x, H_σ]
    dsimp only [H_σ] at hH_σ_eq
    have h_hx_eq := hent_props.2.2.2.2.1
    dsimp only [t_sub] at h_hx_eq
    rw [h_hx_eq, hH_σ_eq]
    exact h_ent_id
  have hpt_gauss : (∫ x : V, (‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
      (smoothPerturbCov δ f (t, x) * G x).trace + Real.log (G x).det) ∂μ_t) ≤ 2 * H_v := by
    have hpt_ae : ∀ᵐ x ∂μ_t, ‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
        (smoothPerturbCov δ f (t, x) * G x).trace + Real.log (G x).det ≤
        2 * (klDiv (smoothPerturbCondVelLaw δ f t x) (stdGaussian V)).toReal := by
      refine hG_det_pos.mono fun x hx_det => ?_
      have hcp := smoothPerturb_condVelLaw_props hδ hf hf0 hsupp (Ioo_subset_Icc_self ht) x
      have : IsProbabilityMeasure (smoothPerturbCondVelLaw δ f t x) := hcp.1
      have hgb := norm_sq_add_trace_sub_trace_mul_add_log_det_le_two_klDiv_of_posSemidef
        (smoothPerturbCondVelLaw δ f t x) hcp.2.1 hcp.2.2.1
        (SpaceTimeHWI.Analysis.alexandrovMatrix_posSemidef hψ_univ x) hx_det
      dsimp only at hgb
      simpa only [hcp.2.2.2.1, hcp.2.2.2.2.1] using hgb
    have hint_lhs : Integrable (fun x : V => ‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
        (smoothPerturbCov δ f (t, x) * G x).trace + Real.log (G x).det) μ_t :=
      ((hm_norm_sq_int.add hS_tr_int).sub hSG_int).add hlogG_int
    have hfib_int := hent_props.2.2.2.2.2.1
    refine (integral_mono_ae hint_lhs (hfib_int.const_mul 2) hpt_ae).trans_eq ?_
    rw [integral_const_mul]
    exact congrArg (2 * ·) hent_props.2.2.2.2.2.2
  -- 7. Assemble all inequalities
  have hlogG_split : ∫ x : V, (Real.log (G x).det + U x - U (T_t x)) ∂μ_t =
      (∫ x : V, Real.log (G x).det ∂μ_t) + ∫ x : V, (U x - U (T_t x)) ∂μ_t := by
    have hfun : (fun x : V => Real.log (G x).det + U x - U (T_t x)) =
        fun x => Real.log (G x).det + (U x - U (T_t x)) := by
      funext x; ring
    have hUsub : Integrable (fun x : V => U x - U (T_t x)) μ_t := hU_int.sub hUT_int
    rw [hfun, integral_add (f := fun x => Real.log (G x).det) (g := fun x => U x - U (T_t x)) hlogG_int hUsub]
  have hsemi_split : ∫ x : V, (U x - U (T_t x) - ⟪gradient U x, x - T_t x⟫) ∂μ_t =
      (∫ x : V, (U x - U (T_t x)) ∂μ_t) - ∫ x : V, ⟪gradient U x, x - T_t x⟫ ∂μ_t :=
    integral_sub (hU_int.sub hUT_int) hgradU_pair_int
  have hgauss_split : ∫ x : V, (‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
        (smoothPerturbCov δ f (t, x) * G x).trace + Real.log (G x).det) ∂μ_t =
      (∫ x : V, ‖m (t, x)‖ ^ 2 ∂μ_t) +
        (∫ x : V, ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace) ∂μ_t) +
        ∫ x : V, Real.log (G x).det ∂μ_t := by
    have hSdiff : Integrable (fun x : V => (smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace) μ_t :=
      hS_tr_int.sub hSG_int
    have hmS : Integrable (fun x : V => ‖m (t, x)‖ ^ 2 +
        ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace)) μ_t :=
      hm_norm_sq_int.add hSdiff
    have hfun : (fun x : V => ‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
          (smoothPerturbCov δ f (t, x) * G x).trace) =
        fun x => ‖m (t, x)‖ ^ 2 +
          ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace) := by
      funext x; ring
    have hfun_all : (fun x : V => ‖m (t, x)‖ ^ 2 + (smoothPerturbCov δ f (t, x)).trace -
          (smoothPerturbCov δ f (t, x) * G x).trace + Real.log (G x).det) =
        fun x => (‖m (t, x)‖ ^ 2 +
          ((smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace)) + Real.log (G x).det := by
      funext x; ring
    rw [hfun_all, integral_add hmS hlogG_int,
      integral_add (f := fun x => ‖m (t, x)‖ ^ 2)
        (g := fun x => (smoothPerturbCov δ f (t, x)).trace - (smoothPerturbCov δ f (t, x) * G x).trace)
        hm_norm_sq_int hSdiff]
  have hacc_sum : ∫ x : V, (‖m (t, x)‖ ^ 2 + ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫) ∂μ_t =
      (∫ x : V, ‖m (t, x)‖ ^ 2 ∂μ_t) + ∫ x : V, ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_t x⟫ ∂μ_t :=
    integral_add hm_norm_sq_int hm_acc_int
  have hctrl_eq := regular_comparison_ctrl_eq hT.le hU hZ hδ hf hf0 hW hsupp μ_spatial hμ_gibbs
    t_sub T_t hT_meas hdiff_1_int
  linarith [hacc_sum, hm_acc_eq, hibp_μ, hH_x_minus_σ, hlogG_split, hsemi_le, hsemi_split,
    hpt_gauss, hgauss_split, hctrl_eq]

/-- Continuity in time of `H_tot`, `H_x`, and `H_v` on `Icc 0 T`. -/
private lemma regular_comparison_entropy_continuous {T : ℝ} (hT : 0 ≤ T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) :
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let H_tot : Icc 0 T → ℝ := fun t =>
      (klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ).toReal
    let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
    let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
    Continuous H_tot ∧ Continuous H_x ∧ Continuous H_v := by
  intro μX μ H_tot H_x H_v
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure μ := gibbsMeasure_product_prob hZ
  have hW0 : ContDiff ℝ ∞ (fun _ : Z => (0 : V)) := contDiff_const
  have hcd_q : ContDiff ℝ ∞ (fun p : ℝ × V => smoothPerturbMarginal δ f p.1 p.2) :=
    (smoothPerturb_contDiff hU hδ hf hf0 hW0 (fun p hp => ⟨(hsupp p hp).1, rfl⟩)).1
  obtain ⟨hq_ge, ⟨M_f, hM_nn, hf_le, hq_le⟩, _⟩ :=
    smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
  let C_log : ℝ := (δ + M_f) * max |Real.log δ| |Real.log (δ + M_f)|
  have hH_tot_eq : H_tot = fun t : Icc 0 T =>
      ∫ z : P, (δ + f (t.1, z)) * Real.log (δ + f (t.1, z)) ∂μ := by
    funext t
    exact (regular_comparison_entropy_props hT hU hZ hδ hf hf0 hsupp hmass μ_spatial hμ_gibbs t).2.1
  have hH_x_eq : H_x = fun t : Icc 0 T =>
      ∫ x : V, smoothPerturbMarginal δ f t.1 x * Real.log (smoothPerturbMarginal δ f t.1 x) ∂μX := by
    funext t
    exact (regular_comparison_entropy_props hT hU hZ hδ hf hf0 hsupp hmass μ_spatial hμ_gibbs t).2.2.2.1
  have hH_tot_cont : Continuous H_tot := by
    rw [hH_tot_eq]
    refine continuous_of_dominated
      (F := fun (t : Icc 0 T) (z : P) => (δ + f (t.1, z)) * Real.log (δ + f (t.1, z)))
      (fun t => ?_) (fun t => Eventually.of_forall fun z => ?_) (integrable_const C_log)
      (Eventually.of_forall fun z => ?_)
    · have h1 : Continuous (fun z : P => δ + f (t.1, z)) :=
        continuous_const.add (hf.continuous.comp (continuous_const.prodMk continuous_id))
      exact (h1.mul (h1.log fun z => (lt_of_lt_of_le hδ (le_add_of_nonneg_right (hf0 _))).ne')).aestronglyMeasurable
    · have hlow : δ ≤ δ + f (t.1, z) := le_add_of_nonneg_right (hf0 _)
      have hhigh : δ + f (t.1, z) ≤ δ + M_f := by linarith [hf_le t.1 t.2 z]
      have hpos : 0 < δ + f (t.1, z) := lt_of_lt_of_le hδ hlow
      have hlog1 : Real.log δ ≤ Real.log (δ + f (t.1, z)) := Real.log_le_log hδ hlow
      have hlog2 : Real.log (δ + f (t.1, z)) ≤ Real.log (δ + M_f) := Real.log_le_log hpos hhigh
      have hlog_abs : |Real.log (δ + f (t.1, z))| ≤ max |Real.log δ| |Real.log (δ + M_f)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
          hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos.le]
      exact mul_le_mul hhigh hlog_abs (abs_nonneg _) (by positivity)
    · have h1 : Continuous (fun t : Icc 0 T => δ + f (t.1, z)) :=
        continuous_const.add (hf.continuous.comp (continuous_subtype_val.prodMk continuous_const))
      exact h1.mul (h1.log fun t => (lt_of_lt_of_le hδ (le_add_of_nonneg_right (hf0 _))).ne')
  have hH_x_cont : Continuous H_x := by
    rw [hH_x_eq]
    refine continuous_of_dominated
      (F := fun (t : Icc 0 T) (x : V) =>
        smoothPerturbMarginal δ f t.1 x * Real.log (smoothPerturbMarginal δ f t.1 x))
      (fun t => ?_) (fun t => Eventually.of_forall fun x => ?_) (integrable_const C_log)
      (Eventually.of_forall fun x => ?_)
    · have h1 : Continuous (fun x : V => smoothPerturbMarginal δ f t.1 x) :=
        hcd_q.continuous.comp (continuous_const.prodMk continuous_id)
      exact (h1.mul (h1.log fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).ne')).aestronglyMeasurable
    · have hlow : δ ≤ smoothPerturbMarginal δ f t.1 x := hq_ge t.1 x
      have hhigh : smoothPerturbMarginal δ f t.1 x ≤ δ + M_f := hq_le t.1 t.2 x
      have hpos : 0 < smoothPerturbMarginal δ f t.1 x := lt_of_lt_of_le hδ hlow
      have hlog1 : Real.log δ ≤ Real.log (smoothPerturbMarginal δ f t.1 x) := Real.log_le_log hδ hlow
      have hlog2 : Real.log (smoothPerturbMarginal δ f t.1 x) ≤ Real.log (δ + M_f) :=
        Real.log_le_log hpos hhigh
      have hlog_abs : |Real.log (smoothPerturbMarginal δ f t.1 x)| ≤
          max |Real.log δ| |Real.log (δ + M_f)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (δ + M_f)|],
          hlog2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos.le]
      exact mul_le_mul hhigh hlog_abs (abs_nonneg _) (by positivity)
    · have h1 : Continuous (fun t : Icc 0 T => smoothPerturbMarginal δ f t.1 x) :=
        hcd_q.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      exact h1.mul (h1.log fun t => (lt_of_lt_of_le hδ (hq_ge t.1 x)).ne')
  exact ⟨hH_tot_cont, hH_x_cont, hH_tot_cont.sub hH_x_cont⟩

/-- Continuity of the Wasserstein control pairing `t ↦ ∫ ⟪W_t, x - T_opt t x⟫ dμ` on `Icc 0 T`. -/
private lemma regular_comparison_ctrl_continuous {T : ℝ} (hT : 0 ≤ T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (hμ2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤)
    (hac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V))
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ) :
    Continuous (fun t : Icc 0 T =>
      ∫ z : P, ⟪W (t.1, z), z.1 - T_opt t z.1⟫
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) := by
  let μX : Measure V := gibbsMeasure volume U hZ
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨hq_ge, ⟨_, _, _, _⟩, h_out⟩ :=
    smoothPerturb_support_and_bounds hT hδ hf hf0 hsupp
  let avgW : ℝ × V → V := smoothPerturbAvgControl δ f W
  let q : ℝ × V → ℝ := fun p => smoothPerturbMarginal δ f p.1 p.2
  have hq_cd : ContDiff ℝ ∞ q := hcd.1
  have havgW_cd : ContDiff ℝ ∞ avgW := hcd.2.2.2.2.2.2
  -- Rewrite as spatial pairing `∫ ⟪avgW (t, x), x - T_opt t x⟫ d(μ_spatial t)`
  have heq_spatial : (fun t : Icc 0 T =>
      ∫ z : P, ⟪W (t.1, z), z.1 - T_opt t z.1⟫ ∂(μX.prod (stdGaussian V))) =
      fun t : Icc 0 T => ∫ x : V, ⟪avgW (t.1, x), x - T_opt t x⟫ ∂(μ_spatial t : Measure V) := by
    funext t
    have : IsProbabilityMeasure (μ_spatial t : Measure V) := (μ_spatial t).prop
    obtain ⟨_, hx_1⟩ := integrable_sq_of_lintegral_lt_top (hμ2 t)
    obtain ⟨_, hT_1⟩ := integrable_pushforward_sq hσ2 (hT_meas t) (hT_push t)
    have hdiff_1 : Integrable (fun x : V => ‖x - T_opt t x‖) (μ_spatial t : Measure V) := by
      refine (hx_1.add hT_1).mono'
        (continuous_id.measurable.sub (hT_meas t)).norm.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
    exact (regular_comparison_ctrl_eq hT hU hZ hδ hf hf0 hW hsupp μ_spatial hμ_gibbs
      t (T_opt t) (hT_meas t) hdiff_1).symm
  rw [heq_spatial]
  -- 1. Uniform Lipschitz constant for `q` and `avgW` on `Icc 0 T ×ˢ univ`
  have hcomp_R : IsCompact (Icc 0 T ×ˢ closedBall (0 : V) (max R 0 + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : V) (max R 0 + 1))
  obtain ⟨Lq0, hLq0⟩ := hcomp_R.bddAbove_image
    ((hq_cd.continuous_fderiv (by simp)).norm.continuousOn)
  let L_q : ℝ := max Lq0 0
  have hLq_nn : 0 ≤ L_q := le_max_right _ _
  have hq_lip_t : ∀ (s t : Icc 0 T) (x : V), |q (s.1, x) - q (t.1, x)| ≤ L_q * |s.1 - t.1| := by
    intro s t x
    by_cases hx : ‖x‖ ≤ max R 0 + 1
    · let γ : ℝ → ℝ × V := fun θ => (t.1 + θ * (s.1 - t.1), x)
      let φ : ℝ → ℝ := fun θ => q (γ θ)
      let φ' : ℝ → ℝ := fun θ => fderiv ℝ q (γ θ) (s.1 - t.1, 0)
      have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' θ) (Icc (0 : ℝ) 1) θ := by
        intro θ _
        have hγ : HasDerivAt γ (s.1 - t.1, (0 : V)) θ := by
          have ht1 : HasDerivAt (fun θ : ℝ => t.1 + θ * (s.1 - t.1)) (s.1 - t.1) θ := by
            convert ((hasDerivAt_id θ).mul_const (s.1 - t.1)).const_add t.1 using 1
            · rfl
            · rw [one_mul]
          exact ht1.prodMk (hasDerivAt_const θ x)
        exact ((hq_cd.differentiable (by simp) (γ θ)).hasFDerivAt.comp_hasDerivAt θ hγ).hasDerivWithinAt
      have hbound : ∀ θ ∈ Ico (0 : ℝ) 1, ‖φ' θ‖ ≤ L_q * |s.1 - t.1| := by
        intro θ hθ
        have hseg_t : t.1 + θ * (s.1 - t.1) ∈ Icc 0 T := by
          have h0 : 0 ≤ t.1 := t.2.1; have h1 : t.1 ≤ T := t.2.2
          have h2 : 0 ≤ s.1 := s.2.1; have h3 : s.1 ≤ T := s.2.2
          exact ⟨by nlinarith [hθ.1, hθ.2.le], by nlinarith [hθ.1, hθ.2.le]⟩
        have hmem : γ θ ∈ Icc 0 T ×ˢ closedBall (0 : V) (max R 0 + 1) :=
          ⟨hseg_t, mem_closedBall_zero_iff.mpr hx⟩
        have hfd : ‖fderiv ℝ q (γ θ)‖ ≤ L_q := (hLq0 ⟨γ θ, hmem, rfl⟩).trans (le_max_left _ _)
        have hdir : ‖((s.1 - t.1, (0 : V)) : ℝ × V)‖ = |s.1 - t.1| := by
          rw [Prod.norm_def]; simp [Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hdir]; exact mul_le_mul_of_nonneg_right hfd (abs_nonneg _))
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 ⟨zero_le_one, le_rfl⟩
      simpa only [φ, γ, zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, mul_one,
        Real.norm_eq_abs] using hmvt
    · rw [not_le] at hx
      have hRx : R < ‖x‖ := by linarith [le_max_left R 0]
      rw [show q (s.1, x) = δ from (h_out s.1 x hRx).1,
        show q (t.1, x) = δ from (h_out t.1 x hRx).1, sub_self, abs_zero]
      exact mul_nonneg hLq_nn (abs_nonneg _)
  obtain ⟨LW0, hLW0⟩ := hcomp_R.bddAbove_image
    ((havgW_cd.continuous_fderiv (by simp)).norm.continuousOn)
  let L_W : ℝ := max LW0 0
  have hLW_nn : 0 ≤ L_W := le_max_right _ _
  have hW_fderiv_bd : ∀ p ∈ Icc 0 T ×ˢ (univ : Set V), ‖fderiv ℝ avgW p‖ ≤ L_W := by
    intro p hp
    by_cases hx : ‖p.2‖ ≤ max R 0 + 1
    · exact (hLW0 ⟨p, ⟨hp.1, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩).trans (le_max_left _ _)
    · rw [not_le] at hx
      have hball_mem : ∀ z ∈ ball p (‖p.2‖ - (max R 0 + 1)), avgW z = 0 := by
        intro z hz
        have hz_lt : dist z p < ‖p.2‖ - (max R 0 + 1) := mem_ball.mp hz
        have hd2 : ‖p.2 - z.2‖ ≤ dist z p := by
          rw [dist_comm, dist_eq_norm, Prod.norm_def]
          exact le_max_right _ _
        have hnz : R < ‖z.2‖ := by
          have : ‖p.2‖ - ‖z.2‖ ≤ ‖p.2 - z.2‖ := norm_sub_norm_le p.2 z.2
          linarith [le_max_left R 0]
        exact (h_out z.1 z.2 hnz).2.2.2.2
      have hnh : avgW =ᶠ[𝓝 p] 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds p (sub_pos.mpr hx)) hball_mem
      rw [hnh.fderiv_eq, show (0 : ℝ × V → V) = Function.const (ℝ × V) (0 : V) from rfl,
        fderiv_const, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  have havgW_lip : ∀ s t : Icc 0 T, ∀ x y : V,
      ‖avgW (s.1, x) - avgW (t.1, y)‖ ≤ L_W * max |s.1 - t.1| ‖x - y‖ := by
    intro s t x y
    let γ : ℝ → ℝ × V := fun θ => (t.1 + θ * (s.1 - t.1), y + θ • (x - y))
    let φ : ℝ → V := fun θ => avgW (γ θ)
    let φ' : ℝ → V := fun θ => fderiv ℝ avgW (γ θ) (s.1 - t.1, x - y)
    have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' θ) (Icc (0 : ℝ) 1) θ := by
      intro θ _
      have hγ : HasDerivAt γ (s.1 - t.1, x - y) θ := by
        have ht1 : HasDerivAt (fun θ : ℝ => t.1 + θ * (s.1 - t.1)) (s.1 - t.1) θ := by
          convert ((hasDerivAt_id θ).mul_const (s.1 - t.1)).const_add t.1 using 1
          · rfl
          · rw [one_mul]
        have hx1 : HasDerivAt (fun θ : ℝ => y + θ • (x - y)) (x - y) θ := by
          convert ((hasDerivAt_id θ).smul_const (x - y)).const_add y using 1
          · rfl
          · rw [one_smul]
        exact ht1.prodMk hx1
      exact ((havgW_cd.differentiable (by simp) (γ θ)).hasFDerivAt.comp_hasDerivAt θ hγ).hasDerivWithinAt
    have hbound : ∀ θ ∈ Ico (0 : ℝ) 1, ‖φ' θ‖ ≤ L_W * max |s.1 - t.1| ‖x - y‖ := by
      intro θ hθ
      have hseg_t : t.1 + θ * (s.1 - t.1) ∈ Icc 0 T := by
        have h0 : 0 ≤ t.1 := t.2.1; have h1 : t.1 ≤ T := t.2.2
        have h2 : 0 ≤ s.1 := s.2.1; have h3 : s.1 ≤ T := s.2.2
        exact ⟨by nlinarith [hθ.1, hθ.2.le], by nlinarith [hθ.1, hθ.2.le]⟩
      have hfd : ‖fderiv ℝ avgW (γ θ)‖ ≤ L_W := hW_fderiv_bd (γ θ) ⟨hseg_t, mem_univ _⟩
      have hdir : ‖((s.1 - t.1, x - y) : ℝ × V)‖ = max |s.1 - t.1| ‖x - y‖ := by
        rw [Prod.norm_def]; simp [Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [hdir]; exact mul_le_mul_of_nonneg_right hfd (le_trans (abs_nonneg _) (le_max_left _ _)))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 ⟨zero_le_one, le_rfl⟩
    simpa only [φ, γ, zero_mul, zero_smul, add_zero, one_mul, one_smul, add_sub_cancel,
      sub_zero, mul_one] using hmvt
  -- 2. Spatial `W₂` continuity of `μ_spatial`
  have hμ_w2_tend : ∀ t : Icc 0 T,
      Tendsto (fun s : Icc 0 T => wasserstein 2 (μ_spatial s) (μ_spatial t)) (𝓝 t) (𝓝 0) := by
    intro t
    have hq_meas : ∀ s : Icc 0 T, Measurable (fun x : V => q (s.1, x)) := fun s =>
      (hq_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hq_nn : ∀ (s : Icc 0 T), ∀ᵐ x ∂μX, 0 ≤ q (s.1, x) := fun s =>
      Eventually.of_forall fun x => (lt_of_lt_of_le hδ (hq_ge s.1 x)).le
    have hw_bd : ∀ s : Icc 0 T, wasserstein 2 (μ_spatial s) (μ_spatial t) ≤
        ((2 : ℝ≥0∞) * ENNReal.ofReal (L_q * |s.1 - t.1|) *
          ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := by
      intro s
      have hsq := wasserstein_two_sq_le_two_lintegral_norm_sq_sub μX (μ_spatial s) (μ_spatial t)
        (hq_meas s) (hq_meas t) (hq_nn s) (hq_nn t) (hμ_gibbs s) (hμ_gibbs t)
      have hlint : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |q (s.1, x) - q (t.1, x)| ∂μX) ≤
          ENNReal.ofReal (L_q * |s.1 - t.1|) * ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX := by
        rw [← lintegral_const_mul _ (measurable_eNorm.pow_const _)]
        refine lintegral_mono fun x => ?_
        rw [mul_comm (ENNReal.ofReal (L_q * |s.1 - t.1|))]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hq_lip_t s t x)) bot_le
      have hsq2 : wasserstein 2 (μ_spatial s) (μ_spatial t) ^ (2 : ℝ) ≤
          2 * ENNReal.ofReal (L_q * |s.1 - t.1|) * ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX := by
        simpa [mul_assoc] using hsq.trans (mul_le_mul_of_nonneg_left hlint bot_le)
      calc
        wasserstein 2 (μ_spatial s) (μ_spatial t) =
            (wasserstein 2 (μ_spatial s) (μ_spatial t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ _ := ENNReal.rpow_le_rpow hsq2 (by positivity)
    have hzero : Tendsto (fun s : Icc 0 T =>
        ((2 : ℝ≥0∞) * ENNReal.ofReal (L_q * |s.1 - t.1|) *
          ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ)) (𝓝 t) (𝓝 0) := by
      have hlin : Tendsto (fun s : Icc 0 T => L_q * |s.1 - t.1|) (𝓝 t) (𝓝 0) := by
        have hc : Continuous (fun s : Icc 0 T => L_q * |s.1 - t.1|) :=
          continuous_const.mul (continuous_subtype_val.sub continuous_const).abs
        simpa using hc.tendsto t
      have h1 : Tendsto (fun s : Icc 0 T =>
          (2 : ℝ≥0∞) * ENNReal.ofReal (L_q * |s.1 - t.1|) *
            ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μX) (𝓝 t) (𝓝 0) := by
        have hof : Tendsto (fun s : Icc 0 T => ENNReal.ofReal (L_q * |s.1 - t.1|)) (𝓝 t) (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp hlin
        have h0 : Tendsto (fun s : Icc 0 T => (2 : ℝ≥0∞) * ENNReal.ofReal (L_q * |s.1 - t.1|))
            (𝓝 t) (𝓝 0) := by
          simpa only [mul_zero] using ENNReal.Tendsto.const_mul hof (a := (2 : ℝ≥0∞))
            (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hμX2.ne)
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => bot_le) hw_bd
  -- 3. Graph lifts in `WithLp 2 (V × V)` and `transport_stability.1`
  let P2 := WithLp 2 (V × V)
  let ν : Icc 0 T → ProbabilityMeasure P2 := fun t =>
    (μ_spatial t).map (fun x => WithLp.toLp 2 (x, avgW (t.1, x)))
  have hν_map_fst : ∀ t : Icc 0 T, ((ν t).map (fun z : P2 => z.fst) : Measure V) =
      (μ_spatial t : Measure V) := by
    intro t
    have hm1 : Measurable (fun x : V => WithLp.toLp 2 (x, avgW (t.1, x))) :=
      (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    have hm2 : Measurable (fun z : P2 => z.fst) := by fun_prop
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hm2 hm1]
    simp [Function.comp_def]
  have hν_map_fst_pm : ∀ t : Icc 0 T, (ν t).map (fun z : P2 => z.fst) = μ_spatial t :=
    fun t => Subtype.ext (hν_map_fst t)
  have hν2 : ∀ t : Icc 0 T, (∫⁻ z : P2, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P2)) < ⊤ := by
    intro t
    have hm1 : Measurable (fun x : V => WithLp.toLp 2 (x, avgW (t.1, x))) :=
      (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_eNorm.pow_const _) hm1]
    obtain ⟨M_W0, hM_W0⟩ : ∃ C : ℝ, ∀ x : V, ‖avgW (t.1, x)‖ ≤ C := by
      have hcomp : IsCompact (Icc 0 T ×ˢ closedBall (0 : V) R) :=
        isCompact_Icc.prod (isCompact_closedBall (0 : V) R)
      obtain ⟨C₀, hC₀⟩ := hcomp.bddAbove_image havgW_cd.continuous.norm.continuousOn
      refine ⟨max C₀ 0, fun x => ?_⟩
      by_cases hx : ‖x‖ ≤ R
      · exact (hC₀ ⟨(t.1, x), ⟨t.2, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩).trans (le_max_left _ _)
      · rw [not_le] at hx
        dsimp only [avgW]
        rw [(h_out t.1 x hx).2.2.2.2, norm_zero]
        exact le_max_right _ _
    have hbd : (∫⁻ x : V, ‖WithLp.toLp 2 (x, avgW (t.1, x))‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) ≤
        (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) + ENNReal.ofReal (M_W0 ^ 2) := by
      have hpt : ∀ x : V, ‖WithLp.toLp 2 (x, avgW (t.1, x))‖ₑ ^ (2 : ℝ) ≤
          ‖x‖ₑ ^ (2 : ℝ) + ENNReal.ofReal (M_W0 ^ 2) := by
        intro x
        rw [eNorm_two_withLp_prod]
        refine add_le_add le_rfl ?_
        change ‖avgW (t.1, x)‖ₑ ^ (2 : ℝ) ≤ _
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        have hMW0_nn : 0 ≤ M_W0 := le_trans (norm_nonneg _) (hM_W0 0)
        exact ENNReal.ofReal_le_ofReal
          (sq_le_sq' (by linarith [norm_nonneg (avgW (t.1, x)), hMW0_nn]) (hM_W0 x))
      have : IsProbabilityMeasure (μ_spatial t : Measure V) := (μ_spatial t).prop
      calc
        ∫⁻ x : V, ‖WithLp.toLp 2 (x, avgW (t.1, x))‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)
          ≤ ∫⁻ x : V, (‖x‖ₑ ^ (2 : ℝ) + ENNReal.ofReal (M_W0 ^ 2)) ∂(μ_spatial t : Measure V) :=
            lintegral_mono hpt
        _ = (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) + ENNReal.ofReal (M_W0 ^ 2) := by
            rw [lintegral_add_right _ measurable_const]
            simp [measure_univ]
    exact hbd.trans_lt (ENNReal.add_lt_top.mpr ⟨hμ2 t, ENNReal.ofReal_lt_top⟩)
  have hν_tend : ∀ t : Icc 0 T, Tendsto (fun s : Icc 0 T => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0) := by
    intro t
    have hbd : ∀ s : Icc 0 T, wasserstein 2 (ν s) (ν t) ≤
        (ENNReal.ofReal (1 + L_W ^ 2) * transportCost 2 (μ_spatial s) (μ_spatial t) +
          ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2)) ^ (1 / 2 : ℝ) := by
      intro s
      obtain ⟨S_st, hS_meas, π_st, hπ_eq, hπ_cpl, hπ_cost, _⟩ :=
        MathlibExt.MeasureTheory.BrenierWanted.brenier (μ_spatial s) (μ_spatial t)
          (hμ2 s) (hμ2 t) (hac s).1
      have hS_pair : Measurable (fun x : V => (x, S_st x)) := measurable_id.prodMk hS_meas
      have hS_push : (μ_spatial s : Measure V).map S_st = (μ_spatial t : Measure V) := by
        have hh := hπ_cpl.2.symm
        change ((π_st : Measure (V × V)).map Prod.snd) = (μ_spatial t : Measure V) at hh
        rw [hπ_eq, Measure.map_map measurable_snd hS_pair] at hh
        exact hh
      have hS_cost : (∫⁻ x : V, edist x (S_st x) ^ (2 : ℝ) ∂(μ_spatial s : Measure V)) =
          transportCost 2 (μ_spatial s) (μ_spatial t) := by
        have hmc : Measurable (fun z : V × V => edist z.1 z.2 ^ (2 : ℝ)) :=
          measurable_edist.pow_const (2 : ℝ)
        simpa only [hπ_eq, lintegral_map hmc hS_pair] using hπ_cost
      let f1 : V → P2 := fun x => WithLp.toLp 2 (x, avgW (s.1, x))
      let f2 : V → P2 := fun x => WithLp.toLp 2 (S_st x, avgW (t.1, S_st x))
      have hf1 : Measurable f1 := (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      have hf2 : Measurable f2 := (WithLp.measurable_toLp 2 (V × V)).comp
        (hS_meas.prodMk ((havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp hS_meas))
      let π_ν : ProbabilityMeasure (P2 × P2) := (μ_spatial s).map (fun x => (f1 x, f2 x))
      have hg2_meas : Measurable (fun y : V => WithLp.toLp 2 (y, avgW (t.1, y))) :=
        (WithLp.measurable_toLp 2 (V × V)).comp
          (measurable_id.prodMk (havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      have hπ_ν_cpl : IsCoupling (ν s) (ν t) π_ν := by
        constructor
        · ext A _
          dsimp only [ν, π_ν]
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
            Measure.map_map measurable_fst (hf1.prodMk hf2)]
          rfl
        · ext B _
          dsimp only [ν, π_ν]
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
            Measure.map_map measurable_snd (hf1.prodMk hf2)]
          have hf2c : (Prod.snd ∘ fun x => (f1 x, f2 x)) =
              (fun y => WithLp.toLp 2 (y, avgW (t.1, y))) ∘ S_st := rfl
          rw [hf2c, ← Measure.map_map hg2_meas hS_meas, hS_push]
      have hpoint : ∀ x : V, edist (f1 x) (f2 x) ^ (2 : ℝ) ≤
          ENNReal.ofReal (1 + L_W ^ 2) * edist x (S_st x) ^ (2 : ℝ) +
            ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2) := by
        intro x
        have hdist_sq : dist (f1 x) (f2 x) ^ 2 =
            ‖x - S_st x‖ ^ 2 + ‖avgW (s.1, x) - avgW (t.1, S_st x)‖ ^ 2 := by
          rw [dist_eq_norm]
          convert WithLp.prod_norm_sq_eq_of_L2 (f1 x - f2 x) using 2 <;> rfl
        have hW_lip_x : ‖avgW (s.1, x) - avgW (t.1, S_st x)‖ ^ 2 ≤
            L_W ^ 2 * (|s.1 - t.1| ^ 2 + ‖x - S_st x‖ ^ 2) := by
          have hl := havgW_lip s t x (S_st x)
          have hmax_sq : (max |s.1 - t.1| ‖x - S_st x‖) ^ 2 ≤ |s.1 - t.1| ^ 2 + ‖x - S_st x‖ ^ 2 := by
            rcases le_total |s.1 - t.1| ‖x - S_st x‖ with hle | hle
            · rw [max_eq_right hle]; exact le_add_of_nonneg_left (sq_nonneg _)
            · rw [max_eq_left hle]; exact le_add_of_nonneg_right (sq_nonneg _)
          have hnn_W : 0 ≤ L_W * max |s.1 - t.1| ‖x - S_st x‖ :=
            mul_nonneg hLW_nn (le_trans (abs_nonneg _) (le_max_left _ _))
          have hsq_l : ‖avgW (s.1, x) - avgW (t.1, S_st x)‖ ^ 2 ≤
              (L_W * max |s.1 - t.1| ‖x - S_st x‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (avgW (s.1, x) - avgW (t.1, S_st x)), hnn_W]) hl
          calc
            ‖avgW (s.1, x) - avgW (t.1, S_st x)‖ ^ 2
              ≤ L_W ^ 2 * (max |s.1 - t.1| ‖x - S_st x‖) ^ 2 := by
                simpa [mul_pow] using hsq_l
            _ ≤ L_W ^ 2 * (|s.1 - t.1| ^ 2 + ‖x - S_st x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg _)
        have htot_real : dist (f1 x) (f2 x) ^ 2 ≤
            (1 + L_W ^ 2) * dist x (S_st x) ^ 2 + L_W ^ 2 * |s.1 - t.1| ^ 2 := by
          rw [hdist_sq, dist_eq_norm]
          linarith
        have hed1 : edist (f1 x) (f2 x) ^ (2 : ℝ) = ENNReal.ofReal (dist (f1 x) (f2 x) ^ 2) := by
          rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
        have hed2 : edist x (S_st x) ^ (2 : ℝ) = ENNReal.ofReal (dist x (S_st x) ^ 2) := by
          rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
        rw [hed1, hed2]
        refine (ENNReal.ofReal_le_ofReal htot_real).trans ?_
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (by positivity)]
      have hw_le := wasserstein_le_of_isCoupling (by positivity : (0 : ℝ) ≤ 2) hπ_ν_cpl
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_edist.pow_const (2 : ℝ)) (hf1.prodMk hf2)] at hw_le
      have hlint_bd : (∫⁻ x : V, edist (f1 x) (f2 x) ^ (2 : ℝ) ∂(μ_spatial s : Measure V)) ≤
          ENNReal.ofReal (1 + L_W ^ 2) * transportCost 2 (μ_spatial s) (μ_spatial t) +
            ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2) := by
        have : IsProbabilityMeasure (μ_spatial s : Measure V) := (μ_spatial s).prop
        calc
          (∫⁻ x : V, edist (f1 x) (f2 x) ^ (2 : ℝ) ∂(μ_spatial s : Measure V))
            ≤ ∫⁻ x : V, (ENNReal.ofReal (1 + L_W ^ 2) * edist x (S_st x) ^ (2 : ℝ) +
                ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2)) ∂(μ_spatial s : Measure V) :=
              lintegral_mono hpoint
          _ = (∫⁻ x : V, ENNReal.ofReal (1 + L_W ^ 2) * edist x (S_st x) ^ (2 : ℝ)
                ∂(μ_spatial s : Measure V)) +
                ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2) := by
              rw [lintegral_add_right _ measurable_const]
              simp [measure_univ]
          _ = ENNReal.ofReal (1 + L_W ^ 2) * transportCost 2 (μ_spatial s) (μ_spatial t) +
                ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2) := by
              have hm_ed : Measurable (fun x : V => edist x (S_st x) ^ (2 : ℝ)) :=
                (measurable_id.edist hS_meas).pow_const (2 : ℝ)
              rw [lintegral_const_mul _ hm_ed, hS_cost]
      calc
        wasserstein 2 (ν s) (ν t)
          ≤ (∫⁻ x : V, edist (f1 x) (f2 x) ^ (2 : ℝ) ∂(μ_spatial s : Measure V)) ^ (1 / 2 : ℝ) := hw_le
        _ ≤ _ := ENNReal.rpow_le_rpow hlint_bd (by positivity)
    have hzero : Tendsto (fun s : Icc 0 T =>
        (ENNReal.ofReal (1 + L_W ^ 2) * transportCost 2 (μ_spatial s) (μ_spatial t) +
          ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2)) ^ (1 / 2 : ℝ)) (𝓝 t) (𝓝 0) := by
      have htc_tend : Tendsto (fun s : Icc 0 T => transportCost 2 (μ_spatial s) (μ_spatial t)) (𝓝 t) (𝓝 0) := by
        have heq : (fun s : Icc 0 T => transportCost 2 (μ_spatial s) (μ_spatial t)) =
            fun s => wasserstein 2 (μ_spatial s) (μ_spatial t) ^ (2 : ℝ) := by
          funext s
          rw [wasserstein, ← ENNReal.rpow_mul]; norm_num
        rw [heq]
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2)] using
          (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp (hμ_w2_tend t)
      have h1 : Tendsto (fun s : Icc 0 T =>
          ENNReal.ofReal (1 + L_W ^ 2) * transportCost 2 (μ_spatial s) (μ_spatial t)) (𝓝 t) (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul htc_tend
          (a := ENNReal.ofReal (1 + L_W ^ 2)) (Or.inr ENNReal.ofReal_lt_top.ne)
      have h2 : Tendsto (fun s : Icc 0 T => ENNReal.ofReal (L_W ^ 2 * |s.1 - t.1| ^ 2)) (𝓝 t) (𝓝 0) := by
        have hc : Continuous (fun s : Icc 0 T => L_W ^ 2 * |s.1 - t.1| ^ 2) :=
          continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs.pow 2)
        have hct : Tendsto (fun s : Icc 0 T => L_W ^ 2 * |s.1 - t.1| ^ 2) (𝓝 t) (𝓝 0) := by
          simpa only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero] using hc.tendsto t
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hct
      have hadd := h1.add h2
      rw [zero_add] at hadd
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => bot_le) hbd
  rw [continuous_iff_seqContinuous]
  intro t_n t ht_lim
  obtain ⟨_, _, _, _, _, _, hstab⟩ := (SpaceTimeHWI.Paper.transport_stability σ hσ2).1
    (fun n => ν (t_n n)) (ν t) (fun n => hν2 (t_n n)) (hν2 t)
    (fun n => by rw [hν_map_fst]; exact (hac (t_n n)).1) (by rw [hν_map_fst]; exact (hac t).1)
    ((hν_tend t).comp ht_lim)
  obtain ⟨_, _, _, hfin⟩ := hstab (fun n => T_opt (t_n n)) (T_opt t)
    (fun n => hT_meas (t_n n)) (hT_meas t)
    (fun n => by rw [hν_map_fst_pm]; exact ⟨hT_push (t_n n), hT_opt (t_n n)⟩)
    (by rw [hν_map_fst_pm]; exact ⟨hT_push t, hT_opt t⟩)
  have hint_rew : ∀ r : Icc 0 T,
      (∫ z : P2, ⟪z.snd, z.fst - T_opt r z.fst⟫ ∂(ν r : Measure P2)) =
        ∫ x : V, ⟪avgW (r.1, x), x - T_opt r x⟫ ∂(μ_spatial r : Measure V) := by
    intro r
    have hm_pair : Measurable (fun x : V => WithLp.toLp 2 (x, avgW (r.1, x))) :=
      (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (havgW_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    have hm_fn : Measurable (fun z : P2 => ⟪z.snd, z.fst - T_opt r z.fst⟫) :=
      continuous_inner.measurable.comp
        ((by fun_prop : Measurable fun z : P2 => z.snd).prodMk
          ((by fun_prop : Measurable fun z : P2 => z.fst).sub
            ((hT_meas r).comp (by fun_prop : Measurable fun z : P2 => z.fst))))
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm_pair.aemeasurable hm_fn.aestronglyMeasurable]
    rfl
  exact hfin.congr' (Eventually.of_forall fun n => hint_rew (t_n n)) |>.trans (by rw [hint_rew t])

end Helpers

section MainTheorems

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Lemma 4.2** (`lem:regular-comparison`, `arXiv:2611.04831v2` lines 858–916):
second-order and first-order distributional comparison inequalities for a smooth
compact perturbation `g = δ + f` (`δ > 0`, `f ≥ 0`) with bounded-Hessian and semiconvex
potential `U`, given the spatial marginal curve `μ_spatial` and any measurable optimal map
family `T_opt` pushing `μ_spatial t` to `σ`. -/
theorem regular_comparison {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {M_U K : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U)
    (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
        let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
        let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
        (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F))))
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (hμ_vol : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x))))
    (hμ2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤)
    (hac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V))
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ) :
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
    let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
    let m : ℝ × V → V := smoothPerturbVel δ f
    let C : Icc 0 T → ℝ := fun t => ∫ x : V, ⟪m (t.1, x), x - T_opt t x⟫ ∂(μ_spatial t : Measure V)
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    let H_tot : Icc 0 T → ℝ := fun t =>
      (klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ).toReal
    let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
    let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
    let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
    let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪W (t.1, z), z.1 - T_opt t z.1⟫ ∂μ
    let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
    let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
    let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
    Continuous D ∧
    Continuous C ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
    (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
    (∀ t : Icc 0 T, klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ ≠ ⊤ ∧
      klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
    Continuous H_tot ∧
    Continuous H_x ∧
    Continuous H_v ∧
    Continuous Ctrl ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
      -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) := by
  intro μX μ D D_ext m C C_ext H_tot H_x H_v H_σ Ctrl H_tot_ext H_v_ext Ctrl_ext
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW hsupp
  obtain ⟨_, _, h_out⟩ := smoothPerturb_support_and_bounds hT.le hδ hf hf0 hsupp
  have hm_supp : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ t ∈ Icc 0 T, ∀ x : V, R₀ < ‖x‖ → m (t, x) = 0 :=
    ⟨max R 0, le_max_right _ _, fun t _ x hx =>
      (h_out t x (lt_of_le_of_lt (le_max_left R 0) hx)).2.2.1⟩
  have hweak := smoothPerturb_weakContinuityEquation hT hU hZ hδ hf hf0 hW hsupp hdiv μ_spatial hμ_vol
  have hwacc := wasserstein_acceleration_of_smooth_continuity hT μ_spatial hμ2
    (fun t => (hac t).1) hσ2 hcd.2.2.1 hm_supp hweak T_opt hT_meas hT_push hT_opt
  dsimp only at hwacc
  obtain ⟨hD_cont, hC_cont, hD_deriv, hD_ftc, hdist⟩ := hwacc
  obtain ⟨hH_tot_cont, hH_x_cont, hH_v_cont⟩ :=
    regular_comparison_entropy_continuous hT.le hU hZ hδ hf hf0 hsupp hmass μ_spatial hμ_gibbs
  have hCtrl_cont : Continuous Ctrl :=
    regular_comparison_ctrl_continuous hT.le hU hZ hμX2 hδ hf hf0 hW hsupp hσ2 μ_spatial
      hμ_gibbs hμ2 hac T_opt hT_meas hT_push hT_opt
  have hkl_fin : ∀ t : Icc 0 T,
      klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ ≠ ⊤ ∧
      klDiv (μ_spatial t : Measure V) μX ≠ ⊤ := fun t =>
    let hp := regular_comparison_entropy_props hT.le hU hZ hδ hf hf0 hsupp hmass μ_spatial hμ_gibbs t
    ⟨hp.1, hp.2.2.1⟩
  refine ⟨hD_cont, hC_cont, hD_deriv, hD_ftc, hkl_fin, hH_tot_cont, hH_x_cont, hH_v_cont, hCtrl_cont,
    fun η hη_cd hη_supp hη_sub hη_nn => ?_⟩
  obtain ⟨hA_int, hD_sec, hD_fir⟩ := hdist η hη_cd hη_supp hη_sub hη_nn
  have hη_cont : Continuous η := hη_cd.continuous
  have hL_cont : Continuous (fun t : ℝ => (H_tot_ext t - H_σ + K * D_ext t) * η t) :=
    (((hH_tot_cont.comp continuous_projIcc).sub continuous_const).add
      (continuous_const.mul (hD_cont.comp continuous_projIcc))).mul hη_cont
  have hR_cont : Continuous (fun t : ℝ => (3 * H_v_ext t + Ctrl_ext t) * η t) :=
    ((continuous_const.mul (hH_v_cont.comp continuous_projIcc)).add
      (hCtrl_cont.comp continuous_projIcc)).mul hη_cont
  have hL_int : IntegrableOn (fun t : ℝ => (H_tot_ext t - H_σ + K * D_ext t) * η t) (Ioo 0 T) volume :=
    hL_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hR_int : IntegrableOn (fun t : ℝ => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume :=
    hR_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ t ∈ Ioo 0 T,
      (∫ x : V, (‖m (t, x)‖ ^ 2 + ⟪fderiv ℝ m (t, x) (1, m (t, x)),
          x - T_opt (projIcc 0 T hT.le t) x⟫) ∂(μ_spatial (projIcc 0 T hT.le t) : Measure V)) * η t +
        (H_tot_ext t - H_σ + K * D_ext t) * η t ≤
      (3 * H_v_ext t + Ctrl_ext t) * η t := by
    intro t ht
    have hproj : projIcc 0 T hT.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)
    have hst := regular_comparison_static_bound hT hU hZ hM_U hK hδ hf hf0 hW hsupp hmass hdiv
      hσ2 hσ_ent μ_spatial hμ_gibbs hμ_vol hμ2 hac ht (T_opt ⟨t, Ioo_subset_Icc_self ht⟩)
      (hT_meas _) (hT_push _) (hT_opt _)
    dsimp only at hst
    have hmul := mul_le_mul_of_nonneg_right hst (hη_nn t)
    dsimp only [H_tot_ext, H_v_ext, D_ext, Ctrl_ext]
    rw [hproj]
    dsimp only [H_tot, H_x, H_v, D, Ctrl, H_σ]
    linarith [hmul]
  have hint_mono : (∫ t in Ioo 0 T,
        (∫ x : V, (‖m (t, x)‖ ^ 2 + ⟪fderiv ℝ m (t, x) (1, m (t, x)),
            x - T_opt (projIcc 0 T hT.le t) x⟫) ∂(μ_spatial (projIcc 0 T hT.le t) : Measure V)) * η t) +
        (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
      ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t := by
    rw [← integral_add hA_int hL_int]
    exact setIntegral_mono_on (hA_int.add hL_int) hR_int measurableSet_Ioo hpt
  exact ⟨by linarith, by linarith⟩

/-- Existence form of **Lemma 4.2** (`lem:regular-comparison`), constructing `μ_spatial` and `T_opt`. -/
theorem exists_optimal_map_regular_comparison {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {M_U K : ℝ} (hM_U : ∀ x : V, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ M_U)
    (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {W : Z → V} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0 ∧ W p = 0)
    (hmass : ∀ t ∈ Icc 0 T,
      (∫ z : P, (δ + f (t, z)) ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-U y) / ∫ z : V, Real.exp (-U z)
        let ρ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f p)
        let F : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W p
        (ρ, (ρ • p.2.2, -(ρ • gradient U p.2.1) + F))))
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤) :
    ∃ (μ_spatial : C(Icc 0 T, ProbabilityMeasure V)) (T_opt : Icc 0 T → V → V),
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
        (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x))) ∧
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) =
        volume.withDensity (fun x => ENNReal.ofReal (smoothPerturbSpatialDensity U δ f (t.1, x)))) ∧
      (∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤) ∧
      (∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume ∧ volume ≪ (μ_spatial t : Measure V)) ∧
      (∀ t : Icc 0 T, Measurable (T_opt t) ∧
        (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
          transportCost 2 (μ_spatial t) σ) ∧
      (let μX : Measure V := gibbsMeasure volume U hZ
      let μ : Measure P := μX.prod (stdGaussian V)
      let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
      let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
      let m : ℝ × V → V := smoothPerturbVel δ f
      let C : Icc 0 T → ℝ := fun t => ∫ x : V, ⟪m (t.1, x), x - T_opt t x⟫ ∂(μ_spatial t : Measure V)
      let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
      let H_tot : Icc 0 T → ℝ := fun t =>
        (klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ).toReal
      let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
      let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
      let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
      let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪W (t.1, z), z.1 - T_opt t z.1⟫ ∂μ
      let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
      let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
      let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
      Continuous D ∧
      Continuous C ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
      (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
      (∀ t : Icc 0 T, klDiv (μ.withDensity (fun z => ENNReal.ofReal (δ + f (t.1, z)))) μ ≠ ⊤ ∧
        klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
      Continuous H_tot ∧
      Continuous H_x ∧
      Continuous H_v ∧
      Continuous Ctrl ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) →
        (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
        -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t)) := by
  obtain ⟨μ_spatial, hμ_gibbs, hμ_vol, hμ2, hac⟩ :=
    smoothPerturb_spatialCurve_exists hT.le U hU hZ hμX2 hδ hf hf0 hW hsupp hmass
  have hex : ∀ t : Icc 0 T, ∃ T_t : V → V, Measurable T_t ∧
      (μ_spatial t : Measure V).map T_t = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ := fun t => by
    obtain ⟨T_t, h1, h2, h3, _⟩ := exists_optimal_map_ae_unique (μ_spatial t) σ (hμ2 t) hσ2 (hac t).1
    exact ⟨T_t, h1, h2, h3⟩
  let T_opt : Icc 0 T → V → V := fun t => Classical.choose (hex t)
  have hT_props : ∀ t : Icc 0 T, Measurable (T_opt t) ∧
      (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ := fun t => Classical.choose_spec (hex t)
  refine ⟨μ_spatial, T_opt, hμ_gibbs, hμ_vol, hμ2, hac, hT_props, ?_⟩
  exact regular_comparison hT hU hZ hμX2 hM_U hK hδ hf hf0 hW hsupp hmass hdiv hσ2 hσ_ent
    μ_spatial hμ_gibbs hμ_vol hμ2 hac T_opt (fun t => (hT_props t).1)
    (fun t => (hT_props t).2.1) (fun t => (hT_props t).2.2)

end MainTheorems

end SpaceTimeHWI.Kinetic
