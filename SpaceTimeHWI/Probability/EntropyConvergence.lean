/-
Dominated convergence, narrow lower semicontinuity, and convolution bounds
for relative entropy.
-/
module

public import SpaceTimeHWI.Probability.Entropy
public import MathlibExt.InformationTheory.DonskerVaradhan
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence and convolution estimates for relative entropy

Ordinary entropy convergence and convolution lemmas supporting compact smooth
recovery (`arXiv:2611.04831v2`, Theorem A.7):

* `klFun_le_of_le_mul`, `integrable_mul_log_pos_of_klDiv_ne_top`, and
  `tendsto_klDiv_of_toL1_of_dominated`: finite-KL domination transfer and
  convergence of real relative entropies under `L¹` density convergence with
  a multiplicative bound `gs n ≤ C * g`.
* `le_liminf_klDiv_of_narrow_tendsto`: narrow lower semicontinuity of
  `klDiv (· : Measure X) μ` when the limit has finite KL divergence, via
  Donsker–Varadhan and bounded continuous `L¹` approximation.
* `integral_mul_log_convolution_le` and `centered_convolution_taylor_bound`:
  Jensen's inequality for `r ↦ r log r` under probability-kernel convolution
  and quadratic Taylor bounds for centered compactly supported kernels.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Convolution BoundedContinuousFunction

namespace SpaceTimeHWI.Probability

section DominatedKL

/-- A multiplicative density upper bound transfers a linear-plus-log domination
for `klFun`. -/
theorem klFun_le_of_le_mul {C r s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hr0 : 0 ≤ r) (hr : r ≤ C * s) :
    klFun r ≤ C * s * (max (Real.log s) 0 + Real.log C) + 1 := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hrhs_ge_one : 1 ≤ C * s * (max (Real.log s) 0 + Real.log C) + 1 := by
    have h1 : 0 ≤ C * s := mul_nonneg (zero_le_one.trans hC) hs
    have h2 : 0 ≤ max (Real.log s) 0 + Real.log C := add_nonneg (le_max_right _ _) hlogC
    linarith [mul_nonneg h1 h2]
  rw [klFun_apply]
  rcases le_or_gt r 1 with hr1 | hr1
  · rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · simpa using hrhs_ge_one
    · have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0 hr1
      have hmul : r * Real.log r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 hlogr
      linarith
  · have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hspos : 0 < s := by
      by_contra hs0
      have h0 : s = 0 := le_antisymm (le_of_not_gt hs0) hs
      subst h0
      linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have hlog_le : Real.log r ≤ max (Real.log s) 0 + Real.log C := by
      have h1 : Real.log r ≤ Real.log (C * s) := Real.log_le_log (zero_lt_one.trans hr1) hr
      rw [Real.log_mul hCpos.ne' hspos.ne'] at h1
      linarith [le_max_left (Real.log s) 0]
    have hmul_le : r * Real.log r ≤ (C * s) * (max (Real.log s) 0 + Real.log C) :=
      mul_le_mul hr hlog_le hlogr_pos.le (mul_nonneg hCpos.le hs)
    linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Finite relative entropy implies integrability of `g * max (log g) 0`. -/
theorem integrable_mul_log_pos_of_klDiv_ne_top {g : α → ℝ}
    (hg : AEMeasurable g μ) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : ∫ x, g x ∂μ = 1)
    (hfin : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ ≠ ⊤) :
    Integrable (fun x => g x * max (Real.log (g x)) 0) μ := by
  have hint : Integrable (fun x => g x * Real.log (g x)) μ :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hg hg0 hmass).mp hfin
  refine (hint.sup (integrable_const 0)).congr ?_
  filter_upwards [hg0] with x hx
  change max (g x * Real.log (g x)) 0 = g x * max (Real.log (g x)) 0
  rcases eq_or_lt_of_le hx with hzx | hxpos
  · simp [← hzx]
  · rcases le_or_gt (Real.log (g x)) 0 with hlog | hlog
    · have hm : g x * Real.log (g x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hlog
      rw [max_eq_right hm, max_eq_right hlog, mul_zero]
    · have hm : 0 ≤ g x * Real.log (g x) := mul_nonneg hx hlog.le
      rw [max_eq_left hm, max_eq_left hlog.le]

/-- Dominated relative-entropy convergence under `L¹` density convergence and a
multiplicative bound `gs n ≤ C * g`. -/
theorem tendsto_klDiv_of_toL1_of_dominated {g : α → ℝ} {gs : ℕ → α → ℝ}
    {C : ℝ} (hC : 1 ≤ C)
    (hg : AEMeasurable g μ) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : ∫ x, g x ∂μ = 1)
    (hfin : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ ≠ ⊤)
    (hgs : ∀ n, AEMeasurable (gs n) μ) (hgs0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ gs n x)
    (hgs_mass : ∀ n, ∫ x, gs n x ∂μ = 1)
    (hdom : ∀ n, ∀ᵐ x ∂μ, gs n x ≤ C * g x)
    (htend : Tendsto (fun n => ∫ x, ‖gs n x - g x‖ ∂μ) atTop (𝓝 0)) :
    (∀ n, klDiv (μ.withDensity (fun x => ENNReal.ofReal (gs n x))) μ ≠ ⊤) ∧
      Tendsto (fun n => (klDiv (μ.withDensity (fun x => ENNReal.ofReal (gs n x))) μ).toReal)
        atTop (𝓝 (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ).toReal) := by
  let bound : α → ℝ := fun x => C * (g x * max (Real.log (g x)) 0) + (C * Real.log C) * g x + 1
  have hlog_pos := integrable_mul_log_pos_of_klDiv_ne_top hg hg0 hmass hfin
  have hg_int : Integrable g μ := integrable_of_integral_eq_one hmass
  have hbound_int : Integrable bound μ :=
    ((hlog_pos.const_mul C).add (hg_int.const_mul (C * Real.log C))).add (integrable_const 1)
  have hpw (n : ℕ) : ∀ᵐ x ∂μ, klFun (gs n x) ≤ bound x := by
    filter_upwards [hg0, hgs0 n, hdom n] with x hx0 hxn hle
    have hkl := klFun_le_of_le_mul hC hx0 hxn hle
    dsimp only [bound]
    linarith [hkl]
  have hkl_meas (q : α → ℝ) (hq : AEMeasurable q μ) :
      AEMeasurable (fun x => klFun (q x)) μ :=
    continuous_klFun.measurable.comp_aemeasurable hq
  have hkl_int (n : ℕ) : Integrable (fun x => klFun (gs n x)) μ := by
    refine hbound_int.mono_nonneg (hkl_meas (gs n) (hgs n)).aestronglyMeasurable ?_ (hpw n)
    exact Eventually.mono (hgs0 n) fun x hx => klFun_nonneg hx
  have hkl_fin (n : ℕ) :
      klDiv (μ.withDensity (fun x => ENNReal.ofReal (gs n x))) μ ≠ ⊤ := by
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun (hgs n) (hgs0 n) (hgs_mass n),
      ← ofReal_integral_eq_lintegral_ofReal (hkl_int n)
        (Eventually.mono (hgs0 n) fun x hx => klFun_nonneg hx)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hkl_fin, ?_⟩
  have hkl_eq (n : ℕ) :
      (klDiv (μ.withDensity (fun x => ENNReal.ofReal (gs n x))) μ).toReal =
        ∫ x, klFun (gs n x) ∂μ := by
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun (hgs n) (hgs0 n) (hgs_mass n),
      ← ofReal_integral_eq_lintegral_ofReal (hkl_int n)
        (Eventually.mono (hgs0 n) fun x hx => klFun_nonneg hx),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae
        (Eventually.mono (hgs0 n) fun x hx => klFun_nonneg hx))]
  have hkl_lim_int : Integrable (fun x => klFun (g x)) μ := by
    refine hbound_int.mono_nonneg (hkl_meas g hg).aestronglyMeasurable ?_ ?_
    · exact Eventually.mono hg0 fun x hx => klFun_nonneg hx
    · filter_upwards [hg0] with x hx0
      have hle : g x ≤ C * g x := le_mul_of_one_le_left hx0 hC
      have hkl := klFun_le_of_le_mul hC hx0 hx0 hle
      dsimp only [bound]
      linarith [hkl]
  have hkl_lim_eq :
      (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ).toReal =
        ∫ x, klFun (g x) ∂μ := by
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hg hg0 hmass,
      ← ofReal_integral_eq_lintegral_ofReal hkl_lim_int
        (Eventually.mono hg0 fun x hx => klFun_nonneg hx),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae
        (Eventually.mono hg0 fun x hx => klFun_nonneg hx))]
  simp_rw [hkl_eq]
  rw [hkl_lim_eq]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have htend_sub : Tendsto (fun k => ∫ x, ‖gs (ns k) x - g x‖ ∂μ) atTop (𝓝 0) :=
    htend.comp hns
  have htend_eLp : Tendsto (fun k => eLpNorm (fun x => gs (ns k) x - g x) 1 μ) atTop (𝓝 0) := by
    have h_eq (k : ℕ) : eLpNorm (fun x => gs (ns k) x - g x) 1 μ =
        ENNReal.ofReal (∫ x, ‖gs (ns k) x - g x‖ ∂μ) := by
      have hi : Integrable (fun x => gs (ns k) x - g x) μ :=
        (integrable_of_integral_eq_one (hgs_mass (ns k))).sub hg_int
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hi]
    simp_rw [h_eq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_sub
  have hm : TendstoInMeasure μ (fun k => gs (ns k)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero htend_eLp
  obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ, ?_⟩
  have hcomp_ae : ∀ᵐ x ∂μ, Tendsto (fun k => gs (ns (φ k)) x) atTop (𝓝 (g x)) := hφ_ae
  apply tendsto_integral_of_dominated_convergence bound
    (fun k => (hkl_meas (gs (ns (φ k))) (hgs (ns (φ k)))).aestronglyMeasurable) hbound_int
  · intro k
    filter_upwards [hpw (ns (φ k)), hgs0 (ns (φ k))] with x hx hx0
    rw [Real.norm_of_nonneg (klFun_nonneg hx0)]
    exact hx
  · filter_upwards [hcomp_ae] with x hx
    exact continuous_klFun.continuousAt.tendsto.comp hx

end DominatedKL

section NarrowLSC

/-- Lower semicontinuity of `klDiv (· : Measure X) μ` along narrow convergence
when the limit has finite relative entropy. -/
theorem le_liminf_klDiv_of_narrow_tendsto {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hconv : Tendsto νs atTop (𝓝 ν))
    (hfin : klDiv (ν : Measure X) μ ≠ ⊤) :
    klDiv (ν : Measure X) μ ≤ liminf (fun n => klDiv (νs n : Measure X) μ) atTop := by
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hfin
  let r : X → ℝ := fun x => ((ν : Measure X).rnDeriv μ x).toReal
  have hr_m : Measurable r := ((ν : Measure X).measurable_rnDeriv μ).ennreal_toReal
  have hr0 : ∀ x, 0 ≤ r x := fun _ => ENNReal.toReal_nonneg
  have hr_int : Integrable r μ := by
    refine ⟨hr_m.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖r x‖ₑ ∂μ) < ⊤
    have heq : (fun x => ‖r x‖ₑ) =ᵐ[μ] (ν : Measure X).rnDeriv μ := by
      filter_upwards [(ν : Measure X).rnDeriv_lt_top μ] with x hx
      dsimp only [r]
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [lintegral_congr_ae heq, Measure.lintegral_rnDeriv hac, measure_univ]
    exact ENNReal.one_lt_top
  have hr_eq : (ν : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (r x)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (ν : Measure X) μ hac]
    apply withDensity_congr_ae
    filter_upwards [(ν : Measure X).rnDeriv_lt_top μ] with x hx
    rw [ENNReal.ofReal_toReal hx.ne]
  have hr_int_one : ∫ x, r x ∂μ = 1 := by
    have h1 : ENNReal.ofReal (∫ x, r x ∂μ) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hr_int (Eventually.of_forall hr0)]
      calc
        ∫⁻ x, ENNReal.ofReal (r x) ∂μ = (μ.withDensity (fun x => ENNReal.ofReal (r x))) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = (ν : Measure X) univ := by rw [hr_eq]
        _ = 1 := measure_univ
    rw [← ENNReal.toReal_ofReal (integral_nonneg hr0), h1, ENNReal.toReal_one]
  let h : ℕ → X → ℝ := fun M x =>
    if r x = 0 then -(M : ℝ) else max (-(M : ℝ)) (min (M : ℝ) (Real.log (r x)))
  have hh_m (M : ℕ) : Measurable (h M) := by
    refine Measurable.ite (hr_m (MeasurableSet.singleton 0)) measurable_const ?_
    exact measurable_const.max (measurable_const.min hr_m.log)
  have hh_bdd (M : ℕ) (x : X) : |h M x| ≤ (M : ℝ) := by
    dsimp only [h]
    split_ifs with hz
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    · rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
  have hM_bound (M : ℕ) :
      ENNReal.ofReal (∫ x, h M x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (h M x) ∂μ)) ≤
        liminf (fun n => klDiv (νs n : Measure X) μ) atTop := by
    let κ : Measure X := (ν : Measure X) + μ
    have hκ_int : Integrable (h M) κ :=
      Integrable.of_bound (hh_m M).aestronglyMeasurable M (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hh_bdd M x)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε htop
    have hε0 : (0 : ℝ) < (ε : ℝ) := hε
    let δ : ℝ := (ε : ℝ) / (2 * (1 + Real.exp (2 * (M : ℝ))))
    have hδ0 : 0 < δ := by positivity
    obtain ⟨G, hG_err, hG_intκ⟩ := hκ_int.exists_boundedContinuous_integral_sub_le hδ0
    let G_c : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => max (-(M : ℝ)) (min (M : ℝ) (G x)),
        continuous_const.max (continuous_const.min G.continuous)⟩
      (2 * (M : ℝ)) (fun x y => by
        have hbx : |max (-(M : ℝ)) (min (M : ℝ) (G x))| ≤ M := by
          rw [abs_le]; constructor; exact le_max_left _ _
          exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
        have hby : |max (-(M : ℝ)) (min (M : ℝ) (G y))| ≤ M := by
          rw [abs_le]; constructor; exact le_max_left _ _
          exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
        rw [Real.dist_eq]
        calc
          |max (-(M : ℝ)) (min (M : ℝ) (G x)) - max (-(M : ℝ)) (min (M : ℝ) (G y))| ≤
              |max (-(M : ℝ)) (min (M : ℝ) (G x))| + |max (-(M : ℝ)) (min (M : ℝ) (G y))| :=
            abs_sub _ _
          _ ≤ (M : ℝ) + (M : ℝ) := add_le_add hbx hby
          _ = 2 * (M : ℝ) := by ring)
    have hGc_bdd (x : X) : |G_c x| ≤ (M : ℝ) := by
      change |max (-(M : ℝ)) (min (M : ℝ) (G x))| ≤ M
      rw [abs_le]; constructor; exact le_max_left _ _
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
    have hpt_err (x : X) : ‖G_c x - h M x‖ ≤ ‖G x - h M x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      change |max (-(M : ℝ)) (min (M : ℝ) (G x)) - h M x| ≤ _
      have hminM : -(M : ℝ) ≤ h M x := (abs_le.mp (hh_bdd M x)).1
      have hmaxM : h M x ≤ (M : ℝ) := (abs_le.mp (hh_bdd M x)).2
      rcases le_total (G x) (-(M : ℝ)) with h1 | h1
      · have h2 : G x ≤ M := h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
        rw [min_eq_right h2, max_eq_left h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total (G x) (M : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M]),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
    have hGc_int_sub : (∫ x, ‖G_c x - h M x‖ ∂κ) ≤ δ := by
      have hGc_diff : Integrable (fun x => G_c x - h M x) κ :=
        (G_c.integrable κ).sub hκ_int
      have hG_err' : (∫ x, ‖G x - h M x‖ ∂κ) ≤ δ := by
        simpa only [norm_sub_rev] using hG_err
      exact (integral_mono hGc_diff.norm ((G.integrable κ).sub hκ_int).norm hpt_err).trans hG_err'
    have hGc_err_ν : |∫ x, G_c x ∂(ν : Measure X) - ∫ x, h M x ∂(ν : Measure X)| ≤ δ := by
      have h1 : Integrable (fun x => G_c x - h M x) (ν : Measure X) :=
        (G_c.integrable _).sub (hκ_int.mono_measure (Measure.le_add_right le_rfl))
      rw [← integral_sub (G_c.integrable _) (hκ_int.mono_measure (Measure.le_add_right le_rfl))]
      calc
        |∫ x, G_c x - h M x ∂(ν : Measure X)| ≤ ∫ x, ‖G_c x - h M x‖ ∂(ν : Measure X) := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun x => G_c x - h M x) (μ := (ν : Measure X)))
        _ ≤ ∫ x, ‖G_c x - h M x‖ ∂κ :=
          integral_mono_measure (Measure.le_add_right le_rfl) (Eventually.of_forall fun _ => norm_nonneg _)
            ((G_c.integrable _).sub hκ_int).norm
        _ ≤ δ := hGc_int_sub
    have hGc_err_μ : (∫ x, ‖G_c x - h M x‖ ∂μ) ≤ δ := by
      refine (integral_mono_measure (Measure.le_add_left le_rfl) (Eventually.of_forall fun _ => norm_nonneg _)
        ((G_c.integrable _).sub hκ_int).norm).trans hGc_int_sub
    have h_exp_lip (x : X) :
        |Real.exp (G_c x) - Real.exp (h M x)| ≤ Real.exp (M : ℝ) * ‖G_c x - h M x‖ := by
      have hconvex : Convex ℝ (Icc (-(M : ℝ)) (M : ℝ)) := convex_Icc _ _
      have hdiff : ∀ z ∈ interior (Icc (-(M : ℝ)) (M : ℝ)), DifferentiableAt ℝ Real.exp z :=
        fun z _ => Real.differentiableAt_exp
      have hder : ∀ z ∈ Icc (-(M : ℝ)) (M : ℝ), ‖deriv Real.exp z‖ ≤ Real.exp (M : ℝ) := by
        intro z hz
        rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hz.2
      have hmvt := hconvex.norm_image_sub_le_of_norm_deriv_le (fun z _ => Real.differentiableAt_exp)
        hder (abs_le.mp (hh_bdd M x)) (abs_le.mp (hGc_bdd x))
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hexp_Gc_int : Integrable (fun x => Real.exp (G_c x)) μ :=
      Integrable.of_bound (Real.continuous_exp.comp G_c.continuous).measurable.aestronglyMeasurable
        (Real.exp M)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hGc_bdd x)).2)
    have hexp_h_int : Integrable (fun x => Real.exp (h M x)) μ :=
      Integrable.of_bound ((hh_m M).exp).aestronglyMeasurable (Real.exp M)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (hh_bdd M x)).2)
    have hexp_diff : |∫ x, Real.exp (G_c x) ∂μ - ∫ x, Real.exp (h M x) ∂μ| ≤
        Real.exp M * δ := by
      rw [← integral_sub hexp_Gc_int hexp_h_int]
      have hsub_norm : Integrable (fun x => Real.exp (G_c x) - Real.exp (h M x)) μ :=
        hexp_Gc_int.sub hexp_h_int
      have hrhs_int : Integrable (fun x => Real.exp (M : ℝ) * ‖G_c x - h M x‖) μ :=
        (((G_c.integrable _).sub (hκ_int.mono_measure (Measure.le_add_left le_rfl))).norm).const_mul _
      calc
        |∫ x, Real.exp (G_c x) - Real.exp (h M x) ∂μ| ≤
            ∫ x, |Real.exp (G_c x) - Real.exp (h M x)| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun x => Real.exp (G_c x) - Real.exp (h M x)) (μ := μ))
        _ ≤ ∫ x, Real.exp (M : ℝ) * ‖G_c x - h M x‖ ∂μ :=
          integral_mono (by simpa only [Real.norm_eq_abs] using hsub_norm.norm) hrhs_int h_exp_lip
        _ = Real.exp (M : ℝ) * ∫ x, ‖G_c x - h M x‖ ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (M : ℝ) * δ := mul_le_mul_of_nonneg_left hGc_err_μ (Real.exp_pos _).le
    have hA_low : Real.exp (-(M : ℝ)) ≤ ∫ x, Real.exp (G_c x) ∂μ := by
      have hconst : (∫ x, Real.exp (-(M : ℝ)) ∂μ) = Real.exp (-(M : ℝ)) := by
        simp [integral_const]
      rw [← hconst]
      exact integral_mono (integrable_const _) hexp_Gc_int fun x =>
        Real.exp_le_exp.mpr (abs_le.mp (hGc_bdd x)).1
    have hB_low : Real.exp (-(M : ℝ)) ≤ ∫ x, Real.exp (h M x) ∂μ := by
      have hconst : (∫ x, Real.exp (-(M : ℝ)) ∂μ) = Real.exp (-(M : ℝ)) := by
        simp [integral_const]
      rw [← hconst]
      exact integral_mono (integrable_const _) hexp_h_int fun x =>
        Real.exp_le_exp.mpr (abs_le.mp (hh_bdd M x)).1
    have hlog_err : |Real.log (∫ x, Real.exp (G_c x) ∂μ) - Real.log (∫ x, Real.exp (h M x) ∂μ)| ≤
        Real.exp (2 * (M : ℝ)) * δ := by
      have hconv : Convex ℝ (Ici (Real.exp (-(M : ℝ)))) := convex_Ici _
      have hder : ∀ z ∈ Ici (Real.exp (-(M : ℝ))), ‖deriv Real.log z‖ ≤ Real.exp (M : ℝ) := by
        intro z hz
        have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz
        rw [Real.deriv_log, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_eq_one_div,
          div_le_iff₀ hzpos]
        have h1 : 1 = Real.exp (-(M : ℝ)) * Real.exp (M : ℝ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [h1, mul_comm (Real.exp (M : ℝ)) z]
        exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      have hdiff_log : ∀ z ∈ Ici (Real.exp (-(M : ℝ))), DifferentiableAt ℝ Real.log z :=
        fun z hz => Real.differentiableAt_log (lt_of_lt_of_le (Real.exp_pos _) hz).ne'
      have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff_log hder hB_low hA_low
      calc
        |Real.log (∫ x, Real.exp (G_c x) ∂μ) - Real.log (∫ x, Real.exp (h M x) ∂μ)| ≤
            Real.exp (M : ℝ) * |∫ x, Real.exp (G_c x) ∂μ - ∫ x, Real.exp (h M x) ∂μ| := by
          simpa only [Real.norm_eq_abs] using hmvt
        _ ≤ Real.exp (M : ℝ) * (Real.exp (M : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hexp_diff (Real.exp_pos _).le
        _ = Real.exp (2 * (M : ℝ)) * δ := by
          rw [← mul_assoc, ← Real.exp_add, two_mul]
    have hdiff_total :
        (∫ x, h M x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (h M x) ∂μ)) ≤
          (∫ x, G_c x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (G_c x) ∂μ)) + (ε : ℝ) := by
      have h1 : ∫ x, h M x ∂(ν : Measure X) - ∫ x, G_c x ∂(ν : Measure X) ≤ δ := by
        linarith [(abs_le.mp hGc_err_ν).1, (abs_le.mp hGc_err_ν).2]
      have h2 : Real.log (∫ x, Real.exp (G_c x) ∂μ) - Real.log (∫ x, Real.exp (h M x) ∂μ) ≤
          Real.exp (2 * (M : ℝ)) * δ := (abs_le.mp hlog_err).2
      have hsum : (1 + Real.exp (2 * (M : ℝ))) * δ ≤ (ε : ℝ) := by
        dsimp only [δ]
        have hp : 0 < 1 + Real.exp (2 * (M : ℝ)) := by positivity
        nlinarith [mul_div_cancel₀ (ε : ℝ) (show 2 * (1 + Real.exp (2 * (M : ℝ))) ≠ 0 by positivity)]
      linarith
    have hGc_lim :
        Tendsto (fun n => ENNReal.ofReal (∫ x, G_c x ∂(νs n : Measure X) -
            Real.log (∫ x, Real.exp (G_c x) ∂μ)))
          atTop (𝓝 (ENNReal.ofReal (∫ x, G_c x ∂(ν : Measure X) -
            Real.log (∫ x, Real.exp (G_c x) ∂μ)))) := by
      have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) G_c
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hint_lim.sub tendsto_const_nhds)
    have hdv (n : ℕ) :
        ENNReal.ofReal (∫ x, G_c x ∂(νs n : Measure X) - Real.log (∫ x, Real.exp (G_c x) ∂μ)) ≤
          klDiv (νs n : Measure X) μ :=
      MathlibExt.InformationTheory.DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv
        G_c.continuous.measurable hGc_bdd
    have hliminf_Gc :
        ENNReal.ofReal (∫ x, G_c x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (G_c x) ∂μ)) ≤
          liminf (fun n => klDiv (νs n : Measure X) μ) atTop := by
      calc
        _ = liminf (fun n => ENNReal.ofReal (∫ x, G_c x ∂(νs n : Measure X) -
              Real.log (∫ x, Real.exp (G_c x) ∂μ))) atTop := hGc_lim.liminf_eq.symm
        _ ≤ liminf (fun n => klDiv (νs n : Measure X) μ) atTop :=
          liminf_le_liminf (Eventually.of_forall hdv)
    calc
      ENNReal.ofReal (∫ x, h M x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (h M x) ∂μ)) ≤
          ENNReal.ofReal ((∫ x, G_c x ∂(ν : Measure X) -
            Real.log (∫ x, Real.exp (G_c x) ∂μ)) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdiff_total
      _ ≤ ENNReal.ofReal (∫ x, G_c x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (G_c x) ∂μ)) +
            ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => klDiv (νs n : Measure X) μ) atTop + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add hliminf_Gc le_rfl
  have hlog_exp_lim : Tendsto (fun M : ℕ => Real.log (∫ x, Real.exp (h M x) ∂μ))
      atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun M : ℕ => ∫ x, Real.exp (h M x) ∂μ) atTop (𝓝 1) := by
      rw [← hr_int_one]
      apply tendsto_integral_of_dominated_convergence (fun x => 1 + r x)
        (fun M => ((hh_m M).exp).aestronglyMeasurable) ((integrable_const 1).add hr_int)
      · intro M
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only [h]
        split_ifs with hz
        · have hle : -(M : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) M]
          exact (Real.exp_le_exp.mpr hle).trans (by rw [Real.exp_zero]; linarith [hr0 x])
        · have hrpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hz)
          rcases le_or_gt (r x) 1 with hr1 | hr1
          · have hmin : min (M : ℝ) (Real.log (r x)) ≤ 0 :=
              min_le_of_right_le (Real.log_nonpos (hr0 x) hr1)
            have hmax : max (-(M : ℝ)) (min (M : ℝ) (Real.log (r x))) ≤ 0 :=
              max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) hmin
            exact (Real.exp_le_exp.mpr hmax).trans (by rw [Real.exp_zero]; linarith [hr0 x])
          · have hmin : min (M : ℝ) (Real.log (r x)) ≤ Real.log (r x) := min_le_right _ _
            have hmax : max (-(M : ℝ)) (min (M : ℝ) (Real.log (r x))) ≤ Real.log (r x) :=
              max_le (by linarith [Nat.cast_nonneg (α := ℝ) M, Real.log_pos hr1]) hmin
            exact (Real.exp_le_exp.mpr hmax).trans (by rw [Real.exp_log hrpos]; linarith)
      · refine Eventually.of_forall fun x => ?_
        by_cases hz : r x = 0
        · simp only [h, hz, ↓reduceIte]
          exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp tendsto_natCast_atTop_atTop
        · have hrpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hz)
          rw [← Real.exp_log hrpos]
          refine Real.continuous_exp.continuousAt.tendsto.comp ?_
          apply tendsto_const_nhds.congr'
          obtain ⟨N, hN⟩ := exists_nat_ge |Real.log (r x)|
          filter_upwards [eventually_ge_atTop N] with M hM
          have hMb : |Real.log (r x)| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
          have hl1 : -(M : ℝ) ≤ Real.log (r x) := (abs_le.mp hMb).1
          have hl2 : Real.log (r x) ≤ (M : ℝ) := (abs_le.mp hMb).2
          simp only [h, hz, ↓reduceIte, min_eq_right hl2, max_eq_right hl1]
    simpa only [Real.log_one, Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hexp_lim :
        Tendsto (fun M : ℕ => Real.log (∫ x, Real.exp (h M x) ∂μ)) atTop (𝓝 (Real.log 1)))
  have hν_pos : ∀ᵐ x ∂(ν : Measure X), 0 < r x := by
    have hzero : (ν : Measure X) (r ⁻¹' {0}) = 0 := by
      rw [hr_eq, withDensity_apply _ (hr_m (MeasurableSet.singleton 0))]
      apply setLIntegral_eq_zero (hr_m (MeasurableSet.singleton 0))
      intro x hx
      simp [show r x = 0 from hx]
    have hzero' : (ν : Measure X) {x | ¬ 0 < r x} = 0 :=
      measure_mono_null (fun x hx => le_antisymm (not_lt.mp hx) (hr0 x)) hzero
    exact ae_iff.mpr hzero'
  have hllr_eq : ∀ᵐ x ∂(ν : Measure X), llr (ν : Measure X) μ x = Real.log (r x) := by
    filter_upwards [hac ((ν : Measure X).rnDeriv_lt_top μ)] with x _
    rfl
  have hν_lim : Tendsto (fun M : ℕ => ∫ x, h M x ∂(ν : Measure X))
      atTop (𝓝 (klDiv (ν : Measure X) μ).toReal) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖llr (ν : Measure X) μ x‖)
      (fun M => (hh_m M).aestronglyMeasurable) hllr_int.norm
    · intro M
      filter_upwards [hν_pos, hllr_eq] with x hxpos hxe
      rw [hxe, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [h, hxpos.ne', ↓reduceIte]
      rcases le_total (Real.log (r x)) (-(M : ℝ)) with h1 | h1
      · have h2 : Real.log (r x) ≤ M := h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
        rw [min_eq_right h2, max_eq_left h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg M),
          abs_of_nonpos (h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) M]))]
        linarith
      · rcases le_total (Real.log (r x)) (M : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M]),
            abs_of_nonneg (Nat.cast_nonneg M),
            abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) M).trans h2)]
          exact h2
    · filter_upwards [hν_pos, hllr_eq] with x hxpos hxe
      rw [hxe]
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge |Real.log (r x)|
      filter_upwards [eventually_ge_atTop N] with M hM
      have hMb : |Real.log (r x)| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
      simp only [h, hxpos.ne', ↓reduceIte, min_eq_right (abs_le.mp hMb).2,
        max_eq_right (abs_le.mp hMb).1]
  have hfull : Tendsto (fun M : ℕ =>
      ENNReal.ofReal (∫ x, h M x ∂(ν : Measure X) - Real.log (∫ x, Real.exp (h M x) ∂μ)))
      atTop (𝓝 (klDiv (ν : Measure X) μ)) := by
    have heq : ENNReal.ofReal ((klDiv (ν : Measure X) μ).toReal - 0) = klDiv (ν : Measure X) μ := by
      rw [sub_zero, ENNReal.ofReal_toReal hfin]
    rw [← heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hν_lim.sub hlog_exp_lim)
  exact le_of_tendsto hfull (Eventually.of_forall hM_bound)

end NarrowLSC

section ConvolutionEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Jensen's inequality for `r ↦ r log r` under probability-kernel convolution
for nonnegative integrable compactly supported densities. -/
theorem integral_mul_log_convolution_le
    [Measure.IsNegInvariant (volume : Measure E)]
    {k : E → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ y, 0 ≤ k y) (hkmass : ∫ y, k y = 1)
    {ρ : E → ℝ} (hρm : Measurable ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ volume)
    (hρlog : Integrable (fun z => ρ z * Real.log (ρ z)) volume) :
    Integrable (fun z => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
        Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z)) volume ∧
      (∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
          Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z)) ≤
        ∫ z, ρ z * Real.log (ρ z) := by
  have hki : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have hconv_i : Integrable (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) volume :=
    hki.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hρi
  have hconv_supp : HasCompactSupport (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) :=
    hkc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hρc
  obtain ⟨Mk, hMk⟩ := (hkc.isCompact).bddAbove_image hk.continuousOn
  have hMk_nn : 0 ≤ Mk := by
    by_cases he : tsupport k = ∅
    · have : ∫ y, k y = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y =>
        image_eq_zero_of_notMem_tsupport (by simp [he]))
      linarith
    · obtain ⟨y₀, hy₀⟩ := nonempty_iff_ne_empty.mpr he
      exact (hk0 y₀).trans (hMk (mem_image_of_mem k hy₀))
  have hk_bdd (y : E) : k y ≤ Mk := by
    by_cases hy : y ∈ tsupport k
    · exact hMk (mem_image_of_mem k hy)
    · rw [image_eq_zero_of_notMem_tsupport hy]
      exact hMk_nn
  have hρ_sub (z : E) : Integrable (fun y => ρ (z - y)) volume :=
    ((volume : Measure E).measurePreserving_sub_left z).integrable_comp_of_integrable hρi
  have hk_mul_int (z : E) : Integrable (fun y => k y * ρ (z - y)) volume := by
    refine ((hρ_sub z).const_mul Mk).mono_nonneg
      ((hk.measurable.mul (hρm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun y => mul_nonneg (hk0 y) (hρ0 _))
      (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hk_bdd y) (hρ0 _))
  have hconv_bdd (z : E) : 0 ≤ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z ∧
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z ≤ Mk * ∫ x, ρ x := by
    constructor
    · exact integral_nonneg fun y => smul_nonneg (hk0 y) (hρ0 _)
    · calc
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z = ∫ y, k y * ρ (z - y) := rfl
        _ ≤ ∫ y, Mk * ρ (z - y) :=
          integral_mono (hk_mul_int z) ((hρ_sub z).const_mul Mk)
            (fun y => mul_le_mul_of_nonneg_right (hk_bdd y) (hρ0 _))
        _ = Mk * ∫ y, ρ (z - y) := integral_const_mul _ _
        _ = Mk * ∫ x, ρ x := by rw [integral_sub_left_eq_self ρ volume z]
  let Mconv : ℝ := Mk * ∫ x, ρ x
  have hMconv_nn : 0 ≤ Mconv := mul_nonneg hMk_nn (integral_nonneg hρ0)
  have hmul_log_cont : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
  obtain ⟨Bml, hBml⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Mconv)).bddAbove_image
    (hmul_log_cont.continuousOn.norm)
  have hconv_log_int : Integrable (fun z => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
      Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z)) volume := by
    let F : E → ℝ := fun z => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
      Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z)
    have hsm : AEStronglyMeasurable F volume :=
      Real.continuous_mul_log.comp_aestronglyMeasurable hconv_i.aestronglyMeasurable
    have hK_fin : volume (tsupport (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ)) ≠ ⊤ :=
      hconv_supp.isCompact.measure_lt_top.ne
    have hsupp_sub : Function.support F ⊆ tsupport (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) := by
      intro z hz
      apply subset_tsupport
      intro h0
      exact hz (by simp [F, h0])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp_sub]
    have : IsFiniteMeasure (volume.restrict (tsupport (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hconv_supp.isCompact.measure_lt_top⟩
    refine Integrable.of_bound hsm.restrict Bml (Eventually.of_forall fun z => ?_)
    have hmem : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z ∈ Icc 0 Mconv := hconv_bdd z
    exact hBml ⟨_, hmem, rfl⟩
  let κ : Measure E := volume.withDensity (fun y => ENNReal.ofReal (k y))
  have hκ_prob : IsProbabilityMeasure κ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hki (Eventually.of_forall hk0), hkmass, ENNReal.ofReal_one]
  have hpw (z : E) : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
      Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z) ≤
      ∫ y, k y * (ρ (z - y) * Real.log (ρ (z - y))) := by
    have hρ_κ_int : Integrable (fun y => ρ (z - y)) κ := by
      dsimp only [κ]
      rw [integrable_withDensity_iff_integrable_smul₀'
        hk.measurable.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine (hk_mul_int z).congr (Eventually.of_forall fun y => ?_)
      simp [ENNReal.toReal_ofReal (hk0 y), smul_eq_mul]
    have hρlog_sub : Integrable (fun y => ρ (z - y) * Real.log (ρ (z - y))) volume :=
      ((volume : Measure E).measurePreserving_sub_left z).integrable_comp_of_integrable hρlog
    have hρlog_κ_int : Integrable (fun y => ρ (z - y) * Real.log (ρ (z - y))) κ := by
      dsimp only [κ]
      rw [integrable_withDensity_iff_integrable_smul₀'
        hk.measurable.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine (hρlog_sub.norm.const_mul Mk).mono ?_ ?_
      · exact (hk.measurable.aestronglyMeasurable.smul
          hρlog_sub.aestronglyMeasurable).congr (Eventually.of_forall fun y => by
            simp [ENNReal.toReal_ofReal (hk0 y)])
      · filter_upwards with y
        rw [ENNReal.toReal_ofReal (hk0 y), smul_eq_mul, norm_mul, Real.norm_of_nonneg (hk0 y),
          Real.norm_of_nonneg (mul_nonneg hMk_nn (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hk_bdd y) (norm_nonneg _)
    have hj := Real.convexOn_mul_log.map_integral_le
      Real.continuous_mul_log.continuousOn isClosed_Ici
      (Eventually.of_forall fun y => hρ0 (z - y)) hρ_κ_int hρlog_κ_int
    have h1 : ∫ y, ρ (z - y) ∂κ = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z := by
      dsimp only [κ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hk.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [ENNReal.toReal_ofReal (hk0 y), smul_eq_mul]
    have h2 : ∫ y, ρ (z - y) * Real.log (ρ (z - y)) ∂κ =
        ∫ y, k y * (ρ (z - y) * Real.log (ρ (z - y))) := by
      dsimp only [κ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hk.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [ENNReal.toReal_ofReal (hk0 y), smul_eq_mul]
    rwa [h1, h2] at hj
  have hprod_int : Integrable (fun p : E × E => k p.2 * (ρ (p.1 - p.2) * Real.log (ρ (p.1 - p.2))))
      ((volume : Measure E).prod volume) :=
    hki.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hρlog
  refine ⟨hconv_log_int, ?_⟩
  calc
    (∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z *
        Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z)) ≤
        ∫ z, ∫ y, k y * (ρ (z - y) * Real.log (ρ (z - y))) :=
      integral_mono hconv_log_int hprod_int.integral_prod_left hpw
    _ = ∫ y, ∫ z, k y * (ρ (z - y) * Real.log (ρ (z - y))) :=
      integral_integral_swap hprod_int
    _ = ∫ y, k y * (∫ x, ρ x * Real.log (ρ x)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul, integral_sub_right_eq_self (fun z => ρ z * Real.log (ρ z)) y]
    _ = ∫ x, ρ x * Real.log (ρ x) := by
      rw [integral_mul_const, hkmass, one_mul]

/-- Uniform second-order Taylor bound for integrating a `C²` function against a
centered compactly supported probability kernel on a compact base set. -/
theorem centered_convolution_taylor_bound
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {K : Set E} (hK : IsCompact K)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ →
      ∀ {k : E → ℝ}, Continuous k → HasCompactSupport k →
        (∀ y, 0 ≤ k y) → (∫ y, k y = 1) → (∫ y, k y • y = 0) →
        (∀ y ∈ Function.support k, ‖y‖ ≤ r) →
        ∀ z ∈ K, (∫ y, (Φ (z + y) - Φ z) * k y) ≤ C * r ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall 0
    have hRK_nn : 0 ≤ RK := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hRK hKne.some_mem))
    let B_K : Set E := Metric.closedBall 0 (RK + r₀)
    have hBK_comp : IsCompact B_K := isCompact_closedBall 0 (RK + r₀)
    have hDf : ContDiff ℝ 1 (fderiv ℝ Φ) := (contDiff_succ_iff_fderiv.mp hΦ).2.2
    have hD2_diff : Differentiable ℝ (fderiv ℝ Φ) := hDf.differentiable one_ne_zero
    have hD2_cont : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ Φ) x‖) :=
      (hDf.continuous_fderiv one_ne_zero).norm
    obtain ⟨M, hM⟩ := hBK_comp.bddAbove_image hD2_cont.continuousOn
    have hM_nn : 0 ≤ M := by
      have h0 : (0 : E) ∈ B_K := by
        rw [mem_closedBall_zero_iff, norm_zero]
        exact add_nonneg hRK_nn hr₀
      exact (norm_nonneg (fderiv ℝ (fderiv ℝ Φ) (0 : E))).trans (hM ⟨(0 : E), h0, rfl⟩)
    refine ⟨M, hM_nn, fun {r} hr hr_le {k} hk hkc hk0 hkmass hcent hsupp z hz => ?_⟩
    have hki : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
    have hky_int : Integrable (fun y => k y • y) volume :=
      (hk.smul continuous_id).integrable_of_hasCompactSupport (hkc.smul_right)
    have hder_int : Integrable (fun y => (fderiv ℝ Φ z y) * k y) volume := by
      have heq : (fun y => (fderiv ℝ Φ z y) * k y) = fun y => fderiv ℝ Φ z (k y • y) := by
        funext y
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      exact (fderiv ℝ Φ z).integrable_comp hky_int
    have hder_zero : (∫ y, (fderiv ℝ Φ z y) * k y) = 0 := by
      have heq : (fun y => (fderiv ℝ Φ z y) * k y) = fun y => fderiv ℝ Φ z (k y • y) := by
        funext y
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [heq, (fderiv ℝ Φ z).integral_comp_comm hky_int, hcent, map_zero]
    have hrem_int : Integrable (fun y => (Φ (z + y) - Φ z) * k y) volume := by
      have hcont : Continuous (fun y => (Φ (z + y) - Φ z) * k y) :=
        ((hΦ.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).mul hk
      exact hcont.integrable_of_hasCompactSupport (hkc.mul_left)
    have hpw (y : E) :
        (Φ (z + y) - Φ z - fderiv ℝ Φ z y) * k y ≤ (M * r ^ 2) * k y := by
      by_cases hy : k y = 0
      · simp [hy]
      have hyr : ‖y‖ ≤ r := hsupp y (Function.mem_support.mpr hy)
      have hz_BK : z ∈ B_K := mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (hRK hz)).trans (by linarith))
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • y ∈ B_K := by
        intro t ht
        rw [mem_closedBall_zero_iff]
        calc
          ‖z + t • y‖ ≤ ‖z‖ + ‖t • y‖ := norm_add_le _ _
          _ = ‖z‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ RK + 1 * r₀ := by
            have hzR : ‖z‖ ≤ RK := mem_closedBall_zero_iff.mp (hRK hz)
            have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
            exact add_le_add hzR (mul_le_mul ht1 (hyr.trans hr_le) (norm_nonneg _) zero_le_one)
          _ = RK + r₀ := by rw [one_mul]
      let g : ℝ → ℝ := fun t => Φ (z + t • y)
      let g' : ℝ → ℝ := fun t => fderiv ℝ Φ (z + t • y) y
      have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
        intro t _
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ (z + t • y)) (z + t • y) :=
          (hΦ.differentiable (by decide)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => z + s • y) y t := by
          simpa using (hasDerivAt_id t |>.smul_const y).const_add z
        exact h1.comp_hasDerivAt t h2
      have hg'_cont : Continuous g' :=
        ((hΦ.continuous_fderiv (by decide)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hftc : Φ (z + y) - Φ z - fderiv ℝ Φ z y = ∫ t in (0 : ℝ)..1, (g' t - g' 0) := by
        have hg_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg_deriv t (by simpa only [uIcc_of_le zero_le_one] using ht))
          (hg'_cont.intervalIntegrable 0 1)
        simp only [g, zero_smul, one_smul, add_zero] at hg_ftc
        rw [← hg_ftc, intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1)
          intervalIntegrable_const]
        simp [g']
      have hdiff_fderiv : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t - g' 0‖ ≤ M * r ^ 2 := by
        intro t ht
        have hconv_BK : Convex ℝ B_K := convex_closedBall 0 (RK + r₀)
        have hder_B : ∀ w ∈ B_K, ‖fderiv ℝ (fderiv ℝ Φ) w‖ ≤ M :=
          fun w hw => hM (mem_image_of_mem _ hw)
        have hmvt := hconv_BK.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ => hD2_diff.differentiableAt) hder_B hz_BK (hseg t ht)
        have hsub : g' t - g' 0 = (fderiv ℝ Φ (z + t • y) - fderiv ℝ Φ z) y := by
          simp [g']
        have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
        calc
          ‖g' t - g' 0‖ = ‖(fderiv ℝ Φ (z + t • y) - fderiv ℝ Φ z) y‖ := by rw [hsub]
          _ ≤ ‖fderiv ℝ Φ (z + t • y) - fderiv ℝ Φ z‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M * ‖(z + t • y) - z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
          _ = M * ((|t| * ‖y‖) * ‖y‖) := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; ring
          _ ≤ M * ((1 * r) * r) := by
            gcongr
          _ = M * r ^ 2 := by ring
      have hrem_le : Φ (z + y) - Φ z - fderiv ℝ Φ z y ≤ M * r ^ 2 := by
        calc
          Φ (z + y) - Φ z - fderiv ℝ Φ z y ≤ ‖Φ (z + y) - Φ z - fderiv ℝ Φ z y‖ := by
            rw [Real.norm_eq_abs]
            exact le_abs_self _
          _ = ‖∫ t in (0 : ℝ)..1, (g' t - g' 0)‖ := by rw [hftc]
          _ ≤ ∫ t in (0 : ℝ)..1, (M * r ^ 2) := by
            have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (0 : ℝ)) (b := 1) (f := fun t => g' t - g' 0) (C := M * r ^ 2)
              (fun t ht => by
                rw [uIoc_of_le zero_le_one] at ht
                exact hdiff_fderiv t (Ioc_subset_Icc_self ht))
            simpa only [sub_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul] using
              hbound.trans_eq (by simp)
          _ = M * r ^ 2 := by simp
      exact mul_le_mul_of_nonneg_right hrem_le (hk0 y)
    calc
      (∫ y, (Φ (z + y) - Φ z) * k y) =
          ∫ y, ((Φ (z + y) - Φ z) * k y - (fderiv ℝ Φ z y) * k y) := by
        rw [integral_sub hrem_int hder_int, hder_zero, sub_zero]
      _ = ∫ y, (Φ (z + y) - Φ z - fderiv ℝ Φ z y) * k y := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ ≤ ∫ y, (M * r ^ 2) * k y :=
        integral_mono (hrem_int.sub hder_int |>.congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring))
          (hki.const_mul (M * r ^ 2)) hpw
      _ = M * r ^ 2 := by rw [integral_const_mul, hkmass, mul_one]
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ z hz => False.elim hz⟩

end ConvolutionEntropy

end SpaceTimeHWI.Probability

end
