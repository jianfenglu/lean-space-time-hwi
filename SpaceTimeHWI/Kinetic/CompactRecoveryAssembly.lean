/-
Compact smooth recovery for controlled kinetic Gibbs curves (Theorem A.7).
-/
module

public import SpaceTimeHWI.Analysis.Semiconvex
public import SpaceTimeHWI.Analysis.WeightedActionSmoothing
public import SpaceTimeHWI.Kinetic.EntropyChainLiteral
public import SpaceTimeHWI.Kinetic.GalileanCompactSmoothing
public import SpaceTimeHWI.Kinetic.HamiltonianTimeSmoothing
public import SpaceTimeHWI.Kinetic.TrajectoryRestriction
public import SpaceTimeHWI.Probability.EntropyConvergence
public import SpaceTimeHWI.Transport.QuadraticJointLaw
public import SpaceTimeHWI.Transport.WassersteinQuadraticIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact smooth recovery for controlled kinetic Gibbs curves

Assembles Steps 1–3 of Theorem A.7 (`thm:recovery` in `arXiv:2611.04831v2`,
lines 1784–1899) into a single diagonal sequence `(ν_k, ρ_k, F_k)` under the
exact literal hypotheses of `thm:weak` (`Proposition A.1` / `Theorem 4.1`),
deriving the quadratic coercivity correction internally from the Hessian lower
bound via `exists_coercive_quadratic_correction_of_hessian_lower_bound`.

Each index `k : ℕ` yields globally `ContDiff ℝ ∞` densities and currents
`(ρ_k k, F_k k)` with uniform compact phase-space support, nonnegative density,
unit mass on `[0, T]`, vacuum compatibility, the weak continuity equation on
`(0, T) × P`, and finite total and spatial-marginal entropies on `[0, T]`,
converging to the original curve in:
* uniform-in-time `W₂` on `[0, T]`;
* weighted space-time `L¹` density `(1 + |x|² + |v|²) |ρ_k - ρ|`;
* space-time `L¹` current `‖F_k - F‖`;
* extended and real quadratic action, plus strong `L²((0, T) × P)` convergence
  of the normalized currents `F_k / √ρ_k → F / √ρ`;
* pointwise on `[0, T]` and `L¹(0, T)` total and spatial-marginal relative
  entropies.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.WassersteinWanted
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open scoped ENNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section DiagonalHelpers

private theorem withDensity_mul_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {g : α → ℝ} (hgm : Measurable g) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).withDensity
      (fun x => ENNReal.ofReal (g x)) =
      μ.withDensity (fun x => ENNReal.ofReal (w x * g x)) := by
  rw [← withDensity_mul μ hwm.ennreal_ofReal hgm.ennreal_ofReal]
  refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
  change ENNReal.ofReal (w x) * ENNReal.ofReal (g x) = ENNReal.ofReal (w x * g x)
  rw [ENNReal.ofReal_mul (hw0 x)]

private theorem action_ratio_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 ≤ r) (v : V) :
    (‖r • v‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal r = ENNReal.ofReal r * ENNReal.ofReal (‖v‖ ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hlt0 : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsq_v : (‖v‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]
    have hnn : (‖r • v‖₊ : ℝ≥0∞) ^ 2 = (ENNReal.ofReal r) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [nnNorm_smul, Real.nnNorm_of_nonneg hpos.le, ENNReal.coe_mul, mul_pow,
        ENNReal.ofReal_eq_coe_nnreal hpos.le, hsq_v]
    rw [hnn, sq, ENNReal.mul_div_right_comm, ENNReal.mul_div_cancel_right hne0 hlt0]

private theorem isProbabilityMeasure_gibbs {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    IsProbabilityMeasure (gibbsMeasure volume U hZ) := by
  refine ⟨?_⟩
  have hpos_Z : 0 < ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-U y) := integral_exp_pos hZ
  have hdens_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-U x) / ∫ y, Real.exp (-U y)) volume :=
    hZ.div_const _
  change (volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal
    (Real.exp (-U x) / ∫ y, Real.exp (-U y)))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdens_int
      (Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le hpos_Z.le),
    integral_div, div_self hpos_Z.ne', ENNReal.ofReal_one]

private theorem tendsto_l1_abs_sub_of_pw (T M : ℝ)
    (F_k : ℕ → ℝ → ℝ) (F₀ : ℝ → ℝ)
    (hFm : ∀ k, Measurable (F_k k)) (hF₀m : Measurable F₀)
    (hbnd : ∀ k t, |F_k k t - F₀ t| ≤ M)
    (hpw : ∀ t, Tendsto (fun k => F_k k t) atTop (𝓝 (F₀ t))) :
    Tendsto (fun k => ∫ t in Ioo 0 T, |F_k k t - F₀ t|) atTop (𝓝 0) := by
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hτ_fin : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioo]⟩
  conv_rhs => rw [← MeasureTheory.integral_zero (μ := τ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => (continuous_abs.measurable.comp ((hFm k).sub hF₀m)).aestronglyMeasurable)
    (integrable_const M) (fun k => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hbnd k t
  · have h1 : Tendsto (fun k => |F_k k t - F₀ t|) atTop (𝓝 |F₀ t - F₀ t|) :=
      ((hpw t).sub tendsto_const_nhds).abs
    rwa [sub_self, abs_zero] at h1

private theorem tendsto_toReal_of_le_liminf_and_le
    {a : ℕ → ℝ≥0∞} {a₀ : ℝ≥0∞} {y : ℕ → ℝ}
    (ha_ne : ∀ k, a k ≠ ⊤) (ha₀_ne : a₀ ≠ ⊤)
    (hliminf : a₀ ≤ liminf a atTop)
    (hle : ∀ k, (a k).toReal ≤ y k)
    (hy : Tendsto y atTop (𝓝 a₀.toReal)) :
    Tendsto (fun k => (a k).toReal) atTop (𝓝 a₀.toReal) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy ε hε
  let r : ℝ := a₀.toReal - ε
  have hlow : ∀ᶠ k in atTop, r < (a k).toReal := by
    by_cases hr0 : r < 0
    · exact Eventually.of_forall fun k => hr0.trans_le ENNReal.toReal_nonneg
    · have hr_nn : 0 ≤ r := not_lt.mp hr0
      have ha₀_pos : 0 < a₀.toReal := by dsimp only [r] at hr_nn; linarith
      have hof_lt : ENNReal.ofReal r < a₀ := by
        rw [← ENNReal.ofReal_toReal ha₀_ne]
        exact ENNReal.ofReal_lt_ofReal_iff ha₀_pos |>.mpr (by dsimp only [r]; linarith)
      have hev := eventually_lt_of_lt_liminf (hof_lt.trans_le hliminf)
      refine hev.mono fun k hk => ?_
      have hmono := ENNReal.toReal_strict_mono (ha_ne k) hk
      rwa [ENNReal.toReal_ofReal hr_nn] at hmono
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hlow
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hyk := (abs_lt.mp (by simpa [Real.dist_eq] using hK₁ k (le_trans (le_max_left _ _) hk))).2
  refine ⟨by linarith [hle k, hyk], ?_⟩
  have hlk := hK₂ k (le_trans (le_max_right _ _) hk)
  dsimp only [r] at hlk
  linarith

private theorem tendsto_iSup_ennreal_of_uniform_ofReal
    {α : Type*} (f : ℕ → α → ℝ≥0∞)
    (hf : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x : α, f k x ≤ ENNReal.ofReal ε) :
    Tendsto (fun k => ⨆ x : α, f k x) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨0, fun _ _ => le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let r : ℝ := ε.toReal / 2
    have hr_pos : 0 < r := half_pos hε_pos
    have hr_le : ENNReal.ofReal r ≤ ε := by
      rw [← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal (half_le_self hε_pos.le)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hf r hr_pos)
    exact ⟨K, fun k hk => iSup_le fun x => (hK k hk x).trans hr_le⟩

private theorem finite_second_moment_lp_of_closedBall {d : ℕ}
    (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (_hR : 0 ≤ R)
    (hball : (η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    (∫⁻ z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        ‖z‖ₑ ^ (2 : ℝ)
      ∂((η.map (WithLp.toLp 2)) : Measure _)) < ⊤ := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let Phase := WithLp 2 P
  let toLp : P → Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm
  have htoLp_c : Continuous toLp :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  change (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂((η.map toLp) : Measure Phase)) < ⊤
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) htoLp_c.measurable]
  have hae : ∀ᵐ z ∂(η : Measure P), z ∈ Metric.closedBall (0 : P) R := by
    rw [← compl_compl (Metric.closedBall (0 : P) R)]
    exact compl_mem_ae_iff.mpr hball
  have hle : (∫⁻ z : P, ‖toLp z‖ₑ ^ (2 : ℝ) ∂(η : Measure P)) ≤
      2 * (ENNReal.ofReal R) ^ 2 := by
    have hpt : (∫⁻ z : P, ‖toLp z‖ₑ ^ (2 : ℝ) ∂(η : Measure P)) ≤
        ∫⁻ _ : P, 2 * (ENNReal.ofReal R) ^ 2 ∂(η : Measure P) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with z hz
      have hzn : ‖z‖ ≤ R := by rw [← dist_zero_right z]; exact Metric.mem_closedBall.mp hz
      have hz1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hzn
      have hz2 : ‖z.2‖ ≤ R := (norm_snd_le z).trans hzn
      have he1 : ‖z.1‖ₑ ≤ ENNReal.ofReal R := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz1
      have he2 : ‖z.2‖ₑ ≤ ENNReal.ofReal R := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz2
      rw [eNorm_two_withLp_prod (toLp z)]
      change ‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ) ≤ 2 * (ENNReal.ofReal R) ^ 2
      rw [ENNReal.rpow_two, ENNReal.rpow_two, two_mul]
      exact add_le_add (pow_le_pow_left' he1 2) (pow_le_pow_left' he2 2)
    calc
      (∫⁻ z : P, ‖toLp z‖ₑ ^ (2 : ℝ) ∂(η : Measure P))
          ≤ ∫⁻ _ : P, 2 * (ENNReal.ofReal R) ^ 2 ∂(η : Measure P) := hpt
      _ = 2 * (ENNReal.ofReal R) ^ 2 := by rw [lintegral_const, measure_univ, mul_one]
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

private theorem narrow_and_fst_of_wasserstein_tendsto {d : ℕ}
    (νs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (R_bnd : ℕ → ℝ) (hR_nn : ∀ k, 0 ≤ R_bnd k)
    (h_ball : ∀ k, (νs k : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (R_bnd k))ᶜ = 0)
    (hν_mom : (∫⁻ z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        ‖z‖ₑ ^ (2 : ℝ) ∂((ν.map (WithLp.toLp 2)) : Measure _)) < ⊤)
    (hW2 : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      wasserstein 2 ((νs k).map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) ≤ ENNReal.ofReal ε) :
    Tendsto νs atTop (𝓝 ν) ∧
      Tendsto (fun k => (νs k).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)) := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let Phase := WithLp 2 P
  let toLp : P → Phase := WithLp.toLp 2
  let ofLp : Phase → P := WithLp.ofLp
  have htoLp_c : Continuous toLp :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have hofLp_c : Continuous ofLp := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  have hW2_zero : Tendsto (fun k => wasserstein 2 ((νs k).map toLp) (ν.map toLp))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, fun _ _ => le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hW2 (ε.toReal / 2) (half_pos hε_pos))
      refine ⟨K, fun k hk => (hK k hk).trans ?_⟩
      exact le_trans (ENNReal.ofReal_le_ofReal (half_le_self hε_pos.le))
        (by rw [ENNReal.ofReal_toReal hε_top])
  have h_mom_s : ∀ k, (∫⁻ x : Phase, edist 0 x ^ (2 : ℝ) ∂(((νs k).map toLp) : Measure Phase)) < ⊤ := by
    intro k
    simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using
      finite_second_moment_lp_of_closedBall (νs k) (hR_nn k) (h_ball k)
  have h_mom : (∫⁻ x : Phase, edist 0 x ^ (2 : ℝ) ∂((ν.map toLp) : Measure Phase)) < ⊤ := by
    simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hν_mom
  have hweak_lp : Tendsto (fun k => (νs k).map toLp) atTop (𝓝 (ν.map toLp)) :=
    ((tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2) (0 : Phase)
      (fun k => (νs k).map toLp) (ν.map toLp) h_mom_s h_mom).1 hW2_zero).1
  have h_map_inv (η : ProbabilityMeasure P) : (η.map toLp).map ofLp = η := by
    ext1
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hofLp_c.measurable htoLp_c.measurable]
    have hid : ofLp ∘ toLp = id := rfl
    rw [hid, Measure.map_id]
  have hweak : Tendsto νs atTop (𝓝 ν) := by
    have h1 := ((ProbabilityMeasure.continuous_map hofLp_c).tendsto (ν.map toLp)).comp hweak_lp
    simpa only [Function.comp_def, h_map_inv] using h1
  refine ⟨hweak, ((ProbabilityMeasure.continuous_map continuous_fst).tendsto ν).comp hweak⟩

private theorem klDiv_continuous_density_meas {d : ℕ}
    (T : ℝ) (hT : 0 ≤ T)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν_k : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (ρ_k : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hρ_cont : Continuous ρ_k)
    (hρ_nn : ∀ p, 0 ≤ ρ_k p)
    (hν_vol : ∀ t : Icc 0 T,
      (ν_k t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ_k (t.1, z)))) :
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    Measurable (fun t : ℝ =>
      (klDiv (ν_k (projIcc 0 T hT t) :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μ).toReal) ∧
      Measurable (fun t : ℝ =>
        (klDiv ((ν_k (projIcc 0 T hT t) :
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst) μ_X).toReal) := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let μ_X := gibbsMeasure volume U hZ
  let μ := μ_X.prod (stdGaussian V)
  have h_isProb_X : IsProbabilityMeasure μ_X := isProbabilityMeasure_gibbs U hZ
  have h_isProb_μ : IsProbabilityMeasure μ := inferInstance
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
      (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
        Real.exp (-(‖z.2‖ ^ 2) / 2))
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : μ = volume.withDensity (fun z : P => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  let g_k : ℝ → P → ℝ := fun t z => ρ_k ((projIcc 0 T hT t).1, z) / w z
  have hg_joint : Measurable (fun p : ℝ × P => g_k p.1 p.2) := by
    have hcont : Continuous (fun p : ℝ × P => ρ_k ((projIcc 0 T hT p.1).1, p.2) / w p.2) :=
      (hρ_cont.comp ((continuous_subtype_val.comp continuous_projIcc).prodMap continuous_id)).div
        (hw_cont.comp continuous_snd) (fun p => (hw_pos p.2).ne')
    exact hcont.measurable
  have hg_m (t : ℝ) : Measurable (g_k t) := hg_joint.comp (measurable_const.prodMk measurable_id)
  have hg_nn (t : ℝ) (z : P) : 0 ≤ g_k t z := div_nonneg (hρ_nn _) (hw_pos z).le
  have hν_eq_g (t : ℝ) :
      (ν_k (projIcc 0 T hT t) : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g_k t z)) := by
    rw [hν_vol (projIcc 0 T hT t), hμ_eq,
      withDensity_mul_of_pos volume hw_cont.measurable (fun z => (hw_pos z).le)
        (hg_m t)]
    congr 1
    ext z
    dsimp only [g_k]
    rw [mul_div_cancel₀ _ (hw_pos z).ne']
  have hg_mass (t : ℝ) : ∫ z, g_k t z ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hg_nn t))
      (hg_m t).aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hν_eq_g t, measure_univ, ENNReal.toReal_one]
  refine ⟨?_, ?_⟩
  · have h_eq (t : ℝ) : klDiv (ν_k (projIcc 0 T hT t) : Measure P) μ =
        ∫⁻ z, ENNReal.ofReal (klFun (g_k t z)) ∂μ := by
      rw [hν_eq_g t, klDiv_withDensity_ofReal_eq_lintegral_klFun
        (hg_m t).aemeasurable (Eventually.of_forall (hg_nn t)) (hg_mass t)]
    have h_fn_eq : (fun t : ℝ => (klDiv (ν_k (projIcc 0 T hT t) : Measure P) μ).toReal) =
        fun t : ℝ => (∫⁻ z, ENNReal.ofReal (klFun (g_k t z)) ∂μ).toReal :=
      funext fun t => congrArg ENNReal.toReal (h_eq t)
    rw [h_fn_eq]
    exact (continuous_klFun.measurable.comp hg_joint).ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
  · let q_k : ℝ × V → ℝ := fun p =>
      (∫⁻ v, ENNReal.ofReal (g_k p.1 (p.2, v)) ∂(stdGaussian V)).toReal
    have hqm : Measurable q_k := by
      have hm_in : Measurable (fun p : (ℝ × V) × V =>
          ENNReal.ofReal (g_k p.1.1 (p.1.2, p.2))) :=
        (hg_joint.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
      exact hm_in.lintegral_prod_right'.ennreal_toReal
    have h_eq (t : ℝ) : klDiv ((ν_k (projIcc 0 T hT t) : Measure P).fst) μ_X =
        ∫⁻ x, ENNReal.ofReal (klFun (q_k (t, x))) ∂μ_X := by
      have hmarg := density_marginal_properties (μ := μ_X) (κ := stdGaussian V)
        (hg_m t) (hg_nn t) (hg_mass t)
      have hg_int : Integrable (g_k t) μ := integrable_of_integral_eq_one (hg_mass t)
      have hq_ae : ∀ᵐ x ∂μ_X, q_k (t, x) = ∫ v, g_k t (x, v) ∂(stdGaussian V) := by
        filter_upwards [hg_int.prod_right_ae] with x hx
        dsimp only [q_k]
        rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hg_nn t (x, v)),
          ENNReal.toReal_ofReal (integral_nonneg fun v => hg_nn t (x, v))]
      have hfst_wd : (ν_k (projIcc 0 T hT t) : Measure P).fst =
          μ_X.withDensity (fun x => ENNReal.ofReal (q_k (t, x))) := by
        have hmrg_w := hmarg.2.2.2
        rw [hν_eq_g t, hmrg_w]
        exact withDensity_congr_ae (Eventually.mono hq_ae fun x hx => by dsimp only; rw [← hx])
      have hq_mass : ∫ x, q_k (t, x) ∂μ_X = 1 :=
        (integral_congr_ae hq_ae).trans hmarg.2.2.1
      have hqm_t : Measurable (fun x : V => q_k (t, x)) := hqm.comp measurable_prodMk_left
      rw [hfst_wd, klDiv_withDensity_ofReal_eq_lintegral_klFun
        hqm_t.aemeasurable (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hq_mass]
    have h_fn_eq : (fun t : ℝ => (klDiv ((ν_k (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal) =
        fun t : ℝ => (∫⁻ x, ENNReal.ofReal (klFun (q_k (t, x))) ∂μ_X).toReal :=
      funext fun t => congrArg ENNReal.toReal (h_eq t)
    rw [h_fn_eq]
    exact (continuous_klFun.measurable.comp hqm).ennreal_ofReal.lintegral_prod_right'.ennreal_toReal

private theorem integrable_weighted_of_ball {d : ℕ}
    (T : ℝ)
    (ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (_hρ_m : Measurable ρ) (hρ_nn : ∀ p, 0 ≤ ρ p)
    (hρ_int : Integrable ρ ((volume.restrict (Ioo 0 T)).prod volume))
    {R : ℝ} (_hR : 0 ≤ R)
    (h_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : _) R → ρ p = 0) :
    Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  have hwt_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) :=
    (measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
      ((measurable_snd.comp measurable_snd).norm.pow_const 2)
  have hm : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p) := hwt_m.mul _hρ_m
  refine (hρ_int.const_mul (1 + 2 * R ^ 2)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hwt_nn : 0 ≤ 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hwt_nn (hρ_nn p))]
  by_cases hp : p.2 ∈ Metric.closedBall (0 : _) R
  · have hzn : ‖p.2‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    have hx : ‖p.2.1‖ ≤ R := (norm_fst_le p.2).trans hzn
    have hv : ‖p.2.2‖ ≤ R := (norm_snd_le p.2).trans hzn
    have hx2 : ‖p.2.1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hv2 : ‖p.2.2‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have h1 : 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ 1 + 2 * R ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right h1 (hρ_nn p)
  · rw [h_supp p hp, mul_zero, mul_zero]

private theorem space_time_weighted_L1_integral_le {d : ℕ}
    (T : ℝ) (hT : 0 ≤ T)
    (ρ₁ ρ₂ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hρ₁_m : Measurable ρ₁) (hρ₂_m : Measurable ρ₂)
    (hρ₁_nn : ∀ p, 0 ≤ ρ₁ p) (hρ₂_nn : ∀ p, 0 ≤ ρ₂ p)
    (hwt₁ : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ₁ p)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hwt₂ : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ₂ p)
      ((volume.restrict (Ioo 0 T)).prod volume))
    {η : ℝ} (_hη : 0 ≤ η)
    (ht_bnd : ∀ t : Icc 0 T,
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρ₁ (t.1, z) - ρ₂ (t.1, z)| ≤ η) :
    Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ₁ p - ρ₂ p|)
      ((volume.restrict (Ioo 0 T)).prod volume) ∧
      (∫ p in Ioo 0 T ×ˢ (univ : Set _),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ₁ p - ρ₂ p|) ≤ T * η := by
  let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Z := ℝ × P
  let μ_st : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  let G : Z → ℝ := fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ₁ p - ρ₂ p|
  have hwt_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) :=
    (measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
      ((measurable_snd.comp measurable_snd).norm.pow_const 2)
  have hG_m : Measurable G := hwt_m.mul (continuous_abs.measurable.comp (hρ₁_m.sub hρ₂_m))
  have hG_i : Integrable G μ_st := by
    refine (hwt₁.add hwt₂).mono' hG_m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hwt_nn : 0 ≤ 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hwt_nn (abs_nonneg _))]
    have habs : |ρ₁ p - ρ₂ p| ≤ ρ₁ p + ρ₂ p :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (hρ₁_nn p), abs_of_nonneg (hρ₂_nn p)])
    simpa [mul_add] using mul_le_mul_of_nonneg_left habs hwt_nn
  refine ⟨hG_i, ?_⟩
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [h_st_eq, MeasureTheory.integral_prod G hG_i]
  have hτ_fin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  calc
    ∫ t in Ioo 0 T, ∫ z : P, G (t, z) ≤ ∫ _ in Ioo 0 T, η := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t =>
        integral_nonneg fun z => mul_nonneg (by positivity) (abs_nonneg _)) (integrable_const η) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ht_bnd ⟨t, Ioo_subset_Icc_self ht⟩
    _ = T * η := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hT]

private theorem norm_sq_tendsto_from_eLpNorm {d : ℕ}
    (T : ℝ)
    (g : ℕ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hg_m : ∀ k, Measurable (g k))
    (hg_mem : ∀ k, MemLp (g k) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hg_eLp : Tendsto (fun k => eLpNorm (g k) 2 ((volume.restrict (Ioo 0 T)).prod volume))
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set _), ‖g k p‖ ^ 2) atTop (𝓝 0) := by
  let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Z := ℝ × P
  let μ_st : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h_rpow : Tendsto (fun k => (eLpNorm (g k) 2 μ_st) ^ (2 : ℕ)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, fun _ _ => le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let r : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ε.toReal)
      have hr_pos : 0 < r := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hε_pos)
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((ENNReal.tendsto_atTop_zero.mp hg_eLp) r hr_pos |>
        fun ⟨N, hN⟩ => eventually_atTop.mpr ⟨N, hN⟩)
      refine ⟨K, fun k hk => ?_⟩
      calc
        (eLpNorm (g k) 2 μ_st) ^ (2 : ℕ) ≤ r ^ (2 : ℕ) := pow_le_pow_left' (hK k hk) 2
        _ = ENNReal.ofReal (Real.sqrt ε.toReal ^ 2) := by
            rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2]
        _ = ε := by rw [Real.sq_sqrt hε_pos.le, ENNReal.ofReal_toReal hε_top]
  have h_lint_eq (k : ℕ) : (eLpNorm (g k) 2 μ_st) ^ (2 : ℕ) =
      ∫⁻ p, ENNReal.ofReal (‖g k p‖ ^ 2) ∂μ_st := by
    rw [eLpNorm_two_eq_lintegral_norm_sq_rpow (hg_m k).aestronglyMeasurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  have h_lint : Tendsto (fun k => ∫⁻ p, ENNReal.ofReal (‖g k p‖ ^ 2) ∂μ_st) atTop (𝓝 0) :=
    h_rpow.congr h_lint_eq
  have h_toReal : Tendsto (fun k => (∫⁻ p, ENNReal.ofReal (‖g k p‖ ^ 2) ∂μ_st).toReal)
      atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h_lint
  rw [ENNReal.toReal_zero] at h_toReal
  refine h_toReal.congr fun k => ?_
  rw [h_st_eq]
  have h_lt : (∫⁻ p, ENNReal.ofReal (‖g k p‖ ^ 2) ∂μ_st) < ⊤ := by
    rw [← h_lint_eq k]
    exact ENNReal.pow_lt_top (hg_mem k)
  have hi : Integrable (fun p => ‖g k p‖ ^ 2) μ_st :=
    integrable_of_lintegral_ofReal_lt_top
      (((hg_m k).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun _ => sq_nonneg _) h_lt
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem recovery_normalized_L2_and_sq {d : ℕ}
    (T : ℝ)
    (ρ_k : ℕ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (F_k : ℕ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (R_bnd : ℕ → ℝ) (hR_nn : ∀ k, 0 ≤ R_bnd k)
    (h_supp : ∀ k p, p.2 ∉ Metric.closedBall (0 : _) (R_bnd k) → ρ_k k p = 0)
    (hρ_m : ∀ k, Measurable (ρ_k k)) (hρ₀_m : Measurable ρ)
    (hρ_nn : ∀ k p, 0 ≤ ρ_k k p) (hρ₀_nn : ∀ p, 0 ≤ ρ p)
    (hF_m : ∀ k, Measurable (F_k k)) (hF₀_m : Measurable F)
    (hρ_i : ∀ k, Integrable (ρ_k k) ((volume.restrict (Ioo 0 T)).prod volume))
    (hρ₀_i : Integrable ρ ((volume.restrict (Ioo 0 T)).prod volume))
    (hwt₀_i : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hF_i : ∀ k, Integrable (F_k k) ((volume.restrict (Ioo 0 T)).prod volume))
    (hF₀_i : Integrable F ((volume.restrict (Ioo 0 T)).prod volume))
    (hact_fin : ∀ k, (∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
      (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) < ⊤)
    (hact₀_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    (h_wt_tendsto : Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set _),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) atTop (𝓝 0))
    (h_F_tendsto : Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set _), ‖F_k k p - F p‖)
      atTop (𝓝 0))
    (h_act_enn : Tendsto (fun k => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) atTop
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)))) :
    Tendsto (fun k => eLpNorm
      (fun p => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p)
      2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set _),
        ‖(Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) atTop (𝓝 0) := by
  let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Z := ℝ × P
  let μ_st : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hwt_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) :=
    (measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
      ((measurable_snd.comp measurable_snd).norm.pow_const 2)
  have hρ_toL1 : Tendsto (fun k => (hρ_i k).toL1 (ρ_k k)) atTop (𝓝 (hρ₀_i.toL1 ρ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_norm_le (k : ℕ) : ‖(hρ_i k).toL1 (ρ_k k) - hρ₀_i.toL1 ρ‖ ≤
        ∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p| := by
      rw [← Integrable.toL1_sub (ρ_k k) ρ (hρ_i k) hρ₀_i, L1.norm_of_fun_eq_integral_norm,
        h_st_eq]
      have hwt_k : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_k k p) μ_st :=
        integrable_weighted_of_ball T (ρ_k k) (hρ_m k) (hρ_nn k) (hρ_i k) (hR_nn k) (h_supp k)
      have h_wt_i : Integrable (fun p : Z =>
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) μ_st := by
        refine (hwt_k.add hwt₀_i).mono' (hwt_m.mul (continuous_abs.measurable.comp
            ((hρ_m k).sub hρ₀_m))).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
        have habs : |ρ_k k p - ρ p| ≤ ρ_k k p + ρ p :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (hρ_nn k p), abs_of_nonneg (hρ₀_nn p)])
        simpa [mul_add] using mul_le_mul_of_nonneg_left habs (by positivity)
      refine integral_mono ((hρ_i k).sub hρ₀_i).norm h_wt_i fun p => ?_
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (by linarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖])
    exact squeeze_zero (fun _ => norm_nonneg _) h_norm_le h_wt_tendsto
  have hF_toL1 : Tendsto (fun k => (hF_i k).toL1 (F_k k)) atTop (𝓝 (hF₀_i.toL1 F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h_F_tendsto.congr fun k => ?_
    rw [← Integrable.toL1_sub (F_k k) F (hF_i k) hF₀_i, L1.norm_of_fun_eq_integral_norm,
      h_st_eq]
    rfl
  have h_act_q_fin : ∀ k, (∫⁻ p, quadraticAction (ρ_k k p).toNNReal (F_k k p) ∂μ_st) ≠ ⊤ := by
    intro k
    have h0 := (hact_fin k).ne
    rwa [h_st_eq] at h0
  have h_act_q_orig_fin : (∫⁻ p, quadraticAction (ρ p).toNNReal (F p) ∂μ_st) ≠ ⊤ := by
    have h0 := hact₀_fin.ne
    rwa [h_st_eq] at h0
  have h_act_q_tendsto : Tendsto (fun k => ∫⁻ p, quadraticAction (ρ_k k p).toNNReal (F_k k p) ∂μ_st)
      atTop (𝓝 (∫⁻ p, quadraticAction (ρ p).toNNReal (F p) ∂μ_st)) := by
    rwa [← h_st_eq]
  have h_eLp := tendsto_normalized_fields_of_toL1_and_action hρ_i hρ₀_i
    (fun k => Eventually.of_forall (hρ_nn k)) (Eventually.of_forall hρ₀_nn)
    hF_i hF₀_i hρ_toL1 hF_toL1 h_act_q_fin h_act_q_orig_fin h_act_q_tendsto
  refine ⟨h_eLp, norm_sq_tendsto_from_eLpNorm T _ ?_ ?_ h_eLp⟩
  · intro k
    exact (((hρ_m k).sqrt.inv.smul (hF_m k)).sub (hρ₀_m.sqrt.inv.smul hF₀_m))
  · intro k
    exact MemLp.sub
      (memLp_inv_sqrt_smul_of_real_action (hρ_i k).aestronglyMeasurable.aemeasurable
        (Eventually.of_forall (hρ_nn k)) (hF_i k).aestronglyMeasurable (h_act_q_fin k))
      (memLp_inv_sqrt_smul_of_real_action hρ₀_i.aestronglyMeasurable.aemeasurable
        (Eventually.of_forall hρ₀_nn) hF₀_i.aestronglyMeasurable h_act_q_orig_fin)

private theorem recovery_per_k_diagonal {d : ℕ}
    (T : ℝ) (hT : 0 ≤ T)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hρ_m : Measurable ρ) (hρ_nn : ∀ p, 0 ≤ ρ p)
    (hwt_orig_i : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hF_orig_i : Integrable F ((volume.restrict (Ioo 0 T)).prod volume))
    (R : ℝ) (hR_nn : 0 ≤ R)
    (νR : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (ρR : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (FR : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hρR_m : Measurable ρR) (hFR_m : Measurable FR)
    (hρR_nn : ∀ p, 0 ≤ ρR p) (hFR_vac : ∀ p, ρR p = 0 → FR p = 0)
    (hFR_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) R →
      ρR p = 0 ∧ FR p = 0)
    (hνR_vol : ∀ t : Icc 0 T,
      (νR t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 ∧
      (νR t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))
    (hPDE_R : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρR p, (ρR p • p.2.2, -(ρR p • gradient U p.2.1) + FR p))))
    (hact_R_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤)
    (hent_R : ∀ t : Icc 0 T,
      klDiv (νR t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        ((gibbsMeasure volume U hZ).prod (stdGaussian _)) ≠ ⊤ ∧
      klDiv ((νR t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst)
        (gibbsMeasure volume U hZ) ≠ ⊤)
    {η : ℝ} (hη_pos : 0 < η)
    (hW2_R_bnd : ∀ t : Icc 0 T,
      wasserstein 2 ((νR t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
        ENNReal.ofReal (η / 3))
    (hL1wt_R_bnd : ∀ t : Icc 0 T,
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR (t.1, z) - ρ (t.1, z)| ≤ η / (3 * (T + 1)))
    (hFL1_R_bnd : (∫ p in Ioo 0 T ×ˢ (univ : Set _), ‖FR p - F p‖) ≤ η / 3)
    (hact_R_bnd : |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
        (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal -
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set _),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal| ≤ η / 3) :
    let V := EuclideanSpace ℝ (Fin d)
    let P := V × V
    let Z := ℝ × P
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian V)
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let μ_st : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
    ∃ (R_bnd : ℝ) (ν_k : C(Icc 0 T, ProbabilityMeasure P)) (ρ_k : Z → ℝ) (F_k : Z → V),
      (0 ≤ R_bnd ∧
        ContDiff ℝ ∞ ρ_k ∧
        ContDiff ℝ ∞ F_k ∧
        (∀ p : Z, 0 ≤ ρ_k p) ∧
        (∀ p : Z, ρ_k p = 0 → F_k p = 0) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R_bnd → ρ_k p = 0 ∧ F_k p = 0) ∧
        (∀ t ∈ Icc 0 T, (∫ z : P, ρ_k (t, z)) = 1) ∧
        (∀ t : Icc 0 T, (ν_k t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_k (t.1, z)))) ∧
        (∀ t : Icc 0 T, (ν_k t : Measure P) (Metric.closedBall (0 : P) R_bnd)ᶜ = 0) ∧
        HasWeakDivergenceZero Ω volume
          (fun p => (ρ_k p, (ρ_k p • p.2.2, -(ρ_k p • gradient U p.2.1) + F_k p))) ∧
        Integrable F_k μ_st ∧
        ((∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k p)) < ⊤) ∧
        (∀ t : Icc 0 T, klDiv (ν_k t : Measure P) μ ≠ ⊤ ∧
          klDiv ((ν_k t : Measure P).fst) μ_X ≠ ⊤)) ∧
      ((∀ t : Icc 0 T,
          wasserstein 2 ((ν_k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
            ENNReal.ofReal η) ∧
        (∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k p - ρ p|) ≤ η ∧
        (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k p - F p‖) ≤ η ∧
        |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖F_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k p)).toReal -
          (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal| ≤ η ∧
        (∀ t : Icc 0 T,
          (klDiv (ν_k t : Measure P) μ).toReal ≤ (klDiv (νR t : Measure P) μ).toReal + η ∧
          (klDiv ((ν_k t : Measure P).fst) μ_X).toReal ≤
            (klDiv ((νR t : Measure P).fst) μ_X).toReal + η) ∧
        Integrable ρ_k μ_st) := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let Z := ℝ × P
  let μ_X := gibbsMeasure volume U hZ
  let μ := μ_X.prod (stdGaussian V)
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hwt_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) :=
    (measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
      ((measurable_snd.comp measurable_snd).norm.pow_const 2)
  obtain ⟨R₁, hR₁, C_R, _hC_R, ν_ε, ρ_ε, F_ε, hε_props, hW2_ε, hL1wt_ε, hFL1_ε, hact_ε, hent_ε⟩ :=
    galilean_compact_smoothing T hT U hU hZ R hR_nn νR ρR FR
      hρR_m hFR_m hρR_nn hFR_vac hFR_supp hνR_vol hPDE_R hact_R_fin hent_R
  -- Choose `ε_k ∈ Ioc 0 1`
  have hev_W2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.sqrt ((1 + T) ^ 2 + 1) * ε ≤ η / 3 := by
    have hcont : Continuous (fun ε : ℝ => Real.sqrt ((1 + T) ^ 2 + 1) * ε) :=
      continuous_const.mul continuous_id
    have htend : Tendsto (fun ε : ℝ => Real.sqrt ((1 + T) ^ 2 + 1) * ε) (𝓝[>] 0) (𝓝 0) :=
      ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    refine (Metric.tendsto_nhds.mp htend (η / 3) (div_pos hη_pos (by norm_num))).mono
      fun ε hε => ?_
    rw [Real.dist_eq, sub_zero] at hε
    exact (le_abs_self _).trans hε.le
  have hev_ent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C_R * ε ^ 2 ≤ η / 2 := by
    have hcont : Continuous (fun ε : ℝ => C_R * ε ^ 2) := continuous_const.mul (continuous_pow 2)
    have htend : Tendsto (fun ε : ℝ => C_R * ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    refine (Metric.tendsto_nhds.mp htend (η / 2) (half_pos hη_pos)).mono fun ε hε => ?_
    rw [Real.dist_eq, sub_zero] at hε
    exact (le_abs_self _).trans hε.le
  have hev_wt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ p in Ioo 0 T ×ˢ (univ : Set P), (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p|) ≤
        η / 3 :=
    (Metric.tendsto_nhds.mp hL1wt_ε (η / 3) (div_pos hη_pos (by norm_num))).mono fun ε hε => by
      have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p| :=
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ =>
          mul_nonneg (by positivity) (abs_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hε
      exact hε.le
  have hev_F : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_ε ε p - FR p‖) ≤ η / 3 :=
    (Metric.tendsto_nhds.mp hFL1_ε (η / 3) (div_pos hη_pos (by norm_num))).mono fun ε hε => by
      have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_ε ε p - FR p‖ :=
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hε
      exact hε.le
  have hev_act : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)).toReal -
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal| ≤ η / 3 :=
    (Metric.tendsto_nhds.mp hact_ε (η / 3) (div_pos hη_pos (by norm_num))).mono fun ε hε => by
      rw [Real.dist_eq] at hε
      exact hε.le
  have hev_eps_all :=
    eventually_nhdsWithin_iff.mp (hev_W2.and (hev_ent.and (hev_wt.and (hev_F.and hev_act))))
  obtain ⟨r_ε, hr_ε, hr_ε_spec⟩ := Metric.eventually_nhds_iff.mp hev_eps_all
  let ε_k : ℝ := min (r_ε / 2) 1
  have hε_pos : 0 < ε_k := lt_min (half_pos hr_ε) zero_lt_one
  have hε_mem : ε_k ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, min_le_right _ _⟩
  have hε_dist : dist ε_k 0 < r_ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [min_le_left (r_ε / 2) 1]
  obtain ⟨hε_W2_bnd, hε_ent_bnd, hε_wt_bnd, hε_F_bnd, hε_act_bnd⟩ := hr_ε_spec hε_dist hε_pos
  -- Step 3 at `(R, ε_k)`
  obtain ⟨hρ_cont_ε, hρ_sm_ε, hρ_nn_ε, hρ_mass_ε, hν_vol_ε, hF_vac_ε, hρ_supp_ε, hF_supp_ε,
      _hF_t_ε, hρ_conv_ε, hF_conv_ε, hPDE_ε, hF_i_ε, hact_fin_ε⟩ := hε_props ε_k hε_mem
  have hθ_sm := (compactRecoveryPhaseKernel_props d).1
  have hkp : ContDiff ℝ ∞ (scaledPhaseKernel (compactRecoveryPhaseKernel d) ε_k) := by
    change ContDiff ℝ ∞ (fun z : P => (ε_k ^ (2 * d))⁻¹ * compactRecoveryPhaseKernel d (ε_k⁻¹ • z))
    exact contDiff_const.mul (hθ_sm.comp ((contDiff_const (c := ε_k⁻¹)).smul contDiff_id))
  obtain ⟨δ₀, _hδ₀, _hδ₀_half, ν_δ, ρ_δ, F_δ, hδ_props, hL1wt_δ, hFL1_δ, _hact_enn_δ,
      hact_δ, hunif_δ⟩ :=
    hamiltonian_time_smoothing T hT U hU hZ R R₁ hR_nn hR₁ νR ρR FR hρR_m hFR_m hρR_nn
      hFR_supp hνR_vol hact_R_fin hkp (ν_ε ε_k hε_mem) (ρ_ε ε_k) (F_ε ε_k)
      hρ_cont_ε hρ_sm_ε hρ_nn_ε hρ_mass_ε hν_vol_ε hF_vac_ε hρ_supp_ε hF_supp_ε
      (fun t ht z => hρ_conv_ε t z ht) (fun t ht z => hF_conv_ε t z ht)
      hPDE_ε hF_i_ε hact_fin_ε
      (fun t => ⟨(hent_ε ε_k hε_mem t).1, (hent_ε ε_k hε_mem t).2.2.1⟩)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif_δ (η / 3) (div_pos hη_pos (by norm_num))
  -- Choose `δ_k ∈ Ioc 0 δ₁ ⊆ Ioc 0 (δ₀ / 2)`
  have hev_δ_wt : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ p in Ioo 0 T ×ˢ (univ : Set P), (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε ε_k p|) ≤
        η / 3 :=
    (Metric.tendsto_nhds.mp hL1wt_δ (η / 3) (div_pos hη_pos (by norm_num))).mono fun δ hδ => by
      have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε ε_k p| :=
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ =>
          mul_nonneg (by positivity) (abs_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hδ
      exact hδ.le
  have hev_δ_F : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ δ p - F_ε ε_k p‖) ≤ η / 3 :=
    (Metric.tendsto_nhds.mp hFL1_δ (η / 3) (div_pos hη_pos (by norm_num))).mono fun δ hδ => by
      have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ δ p - F_ε ε_k p‖ :=
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hδ
      exact hδ.le
  have hev_δ_act : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p)).toReal -
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε ε_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε_k p)).toReal| ≤ η / 3 :=
    (Metric.tendsto_nhds.mp hact_δ (η / 3) (div_pos hη_pos (by norm_num))).mono fun δ hδ => by
      rw [Real.dist_eq] at hδ
      exact hδ.le
  have hev_δ_all := eventually_nhdsWithin_iff.mp (hev_δ_wt.and (hev_δ_F.and hev_δ_act))
  obtain ⟨r_δ, hr_δ, hr_δ_spec⟩ := Metric.eventually_nhds_iff.mp hev_δ_all
  let δ_k : ℝ := min (r_δ / 2) δ₁
  have hδ_pos : 0 < δ_k := lt_min (half_pos hr_δ) hδ₁.1
  have hδ_le1 : δ_k ≤ δ₁ := min_le_right _ _
  have hδ_mem1 : δ_k ∈ Ioc 0 δ₁ := ⟨hδ_pos, hδ_le1⟩
  have hδ_full : δ_k ∈ Ioc 0 (δ₀ / 2) := ⟨hδ_pos, hδ_le1.trans hδ₁.2.le⟩
  have hδ_dist : dist δ_k 0 < r_δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    linarith [min_le_left (r_δ / 2) δ₁]
  obtain ⟨hδ_wt_bnd, hδ_F_bnd, hδ_act_bnd⟩ := hr_δ_spec hδ_dist hδ_pos
  obtain ⟨hρ_sm_δ, hF_sm_δ, hρ_nn_δ, h_supp_δ, h_vac_δ, hρ_mass_δ, hν_vol_δ, h_ball_δ,
      hPDE_δ, hact_le_δ⟩ := hδ_props δ_k hδ_full
  have hact_fin_δ : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_δ δ_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ_k p)) < ⊤ :=
    hact_le_δ.trans_lt hact_fin_ε
  have hρ_occ_δ : occupationMeasure hT (ν_δ δ_k hδ_full) =
      μ_st.withDensity (fun p => ENNReal.ofReal (ρ_δ δ_k p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT (ν_δ δ_k hδ_full) volume
      hρ_sm_δ.continuous.measurable.aemeasurable hν_vol_δ
  have hρ_i_δ : Integrable (ρ_δ δ_k) μ_st := by
    refine integrable_of_lintegral_ofReal_lt_top hρ_sm_δ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall hρ_nn_δ) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ_occ_δ]
    exact measure_lt_top _ _
  have hact_st_δ : (∫⁻ p, (‖F_δ δ_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ_k p) ∂μ_st) < ⊤ := by
    rwa [← h_st_eq]
  have hF_i_δ : Integrable (F_δ δ_k) μ_st :=
    integrable_field_of_real_action hρ_i_δ (Eventually.of_forall hρ_nn_δ)
      hF_sm_δ.continuous.measurable.aestronglyMeasurable hact_st_δ.ne
  have h_ent_ne_top : ∀ t : Icc 0 T,
      klDiv (ν_δ δ_k hδ_full t : Measure P) μ ≠ ⊤ ∧
      klDiv ((ν_δ δ_k hδ_full t : Measure P).fst) μ_X ≠ ⊤ := fun t =>
    ⟨(hδ₁_spec δ_k hδ_mem1 t).2.1, (hδ₁_spec δ_k hδ_mem1 t).2.2.2.1⟩
  refine ⟨R₁ + 1, ν_δ δ_k hδ_full, ρ_δ δ_k, F_δ δ_k,
    ⟨by positivity, hρ_sm_δ, hF_sm_δ, hρ_nn_δ, h_vac_δ, h_supp_δ, hρ_mass_δ, hν_vol_δ,
      h_ball_δ, hPDE_δ, hF_i_δ, hact_fin_δ, h_ent_ne_top⟩,
    ?_, ?_, ?_, ?_, ?_, hρ_i_δ⟩
  · -- Uniform `W₂`
    intro t
    have htri1 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2)
      ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2)) ((ν_ε ε_k hε_mem t).map (WithLp.toLp 2))
      ((νR t).map (WithLp.toLp 2))
    have htri2 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2)
      ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2)) ((νR t).map (WithLp.toLp 2))
      ((ν t).map (WithLp.toLp 2))
    have h1 : wasserstein 2 ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2))
        ((ν_ε ε_k hε_mem t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal (η / 3) :=
      (hδ₁_spec δ_k hδ_mem1 t).1
    have h2 : wasserstein 2 ((ν_ε ε_k hε_mem t).map (WithLp.toLp 2))
        ((νR t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal (η / 3) :=
      (hW2_ε ε_k hε_mem t).trans (ENNReal.ofReal_le_ofReal hε_W2_bnd)
    have h3 : wasserstein 2 ((νR t).map (WithLp.toLp 2))
        ((ν t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal (η / 3) := hW2_R_bnd t
    calc
      wasserstein 2 ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))
          ≤ wasserstein 2 ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2)) ((νR t).map (WithLp.toLp 2)) +
            wasserstein 2 ((νR t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) := htri2
      _ ≤ (wasserstein 2 ((ν_δ δ_k hδ_full t).map (WithLp.toLp 2))
              ((ν_ε ε_k hε_mem t).map (WithLp.toLp 2)) +
            wasserstein 2 ((ν_ε ε_k hε_mem t).map (WithLp.toLp 2)) ((νR t).map (WithLp.toLp 2))) +
          wasserstein 2 ((νR t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) :=
          add_le_add htri1 le_rfl
      _ ≤ (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) + ENNReal.ofReal (η / 3) :=
          add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal η := by
          have hnn : 0 ≤ η / 3 := by positivity
          rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by positivity) hnn]
          congr 1; ring
  · -- Weighted space-time `L¹` density error
    have hρ_occ_R : occupationMeasure hT νR = μ_st.withDensity (fun p => ENNReal.ofReal (ρR p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume
        hρR_m.aemeasurable fun t => (hνR_vol t).2
    have hρ_i_R : Integrable ρR μ_st := by
      refine integrable_of_lintegral_ofReal_lt_top hρR_m.aestronglyMeasurable
        (Eventually.of_forall hρR_nn) ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ_occ_R]
      exact measure_lt_top _ _
    have hwt_R : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρR p) μ_st :=
      integrable_weighted_of_ball T ρR hρR_m hρR_nn hρ_i_R hR_nn fun p hp => (hFR_supp p hp).1
    obtain ⟨hsub_st_i, hsub_st_le⟩ := space_time_weighted_L1_integral_le T hT ρR ρ hρR_m hρ_m
      hρR_nn hρ_nn hwt_R hwt_orig_i (div_nonneg hη_pos.le (by positivity)) hL1wt_R_bnd
    have hR_orig_bnd :
        (∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρR p - ρ p|) ≤ η / 3 := by
      refine hsub_st_le.trans ?_
      calc
        T * (η / (3 * (T + 1))) = (T / (T + 1)) * (η / 3) := by field_simp
        _ ≤ 1 * (η / 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = η / 3 := one_mul _
    have hρ_occ_ε : occupationMeasure hT (ν_ε ε_k hε_mem) =
        μ_st.withDensity (fun p => ENNReal.ofReal (ρ_ε ε_k p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT (ν_ε ε_k hε_mem) volume
        hρ_cont_ε.measurable.aemeasurable hν_vol_ε
    have hρ_i_ε : Integrable (ρ_ε ε_k) μ_st := by
      refine integrable_of_lintegral_ofReal_lt_top hρ_cont_ε.measurable.aestronglyMeasurable
        (Eventually.of_forall hρ_nn_ε) ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ_occ_ε]
      exact measure_lt_top _ _
    have hwt_ε : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_ε ε_k p) μ_st := by
      refine (hρ_i_ε.const_mul (1 + 2 * R₁ ^ 2)).mono'
        (hwt_m.mul hρ_cont_ε.measurable).aestronglyMeasurable ?_
      have h_ae_time : ∀ᵐ p : Z ∂μ_st, p.1 ∈ Ioo 0 T := by
        rw [← h_st_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
        exact hp.1
      filter_upwards [h_ae_time] with p hp
      have hwt_nn : 0 ≤ 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hwt_nn (hρ_nn_ε p))]
      by_cases hball : p.2 ∈ Metric.closedBall (0 : P) R₁
      · have hzn : ‖p.2‖ ≤ R₁ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hball
        have hx2 : ‖p.2.1‖ ^ 2 ≤ R₁ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le p.2).trans hzn) 2
        have hv2 : ‖p.2.2‖ ^ 2 ≤ R₁ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le p.2).trans hzn) 2
        exact mul_le_mul_of_nonneg_right (by linarith) (hρ_nn_ε p)
      · rw [hρ_supp_ε p.1 (Ioo_subset_Icc_self hp) p.2 hball, mul_zero, mul_zero]
    have hwt_δ : Integrable (fun p => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_δ δ_k p) μ_st :=
      integrable_weighted_of_ball T (ρ_δ δ_k) hρ_sm_δ.continuous.measurable hρ_nn_δ hρ_i_δ
        (by positivity) fun p hp => (h_supp_δ p hp).1
    have hi_δε : Integrable (fun p =>
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ_ε ε_k p|) μ_st := by
      refine (hwt_δ.add hwt_ε).mono' (hwt_m.mul (continuous_abs.measurable.comp
          (hρ_sm_δ.continuous.measurable.sub hρ_cont_ε.measurable))).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      have habs : |ρ_δ δ_k p - ρ_ε ε_k p| ≤ ρ_δ δ_k p + ρ_ε ε_k p :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hρ_nn_δ p), abs_of_nonneg (hρ_nn_ε p)])
      simpa [mul_add] using mul_le_mul_of_nonneg_left habs (by positivity)
    have hi_εR : Integrable (fun p =>
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε_k p - ρR p|) μ_st := by
      refine (hwt_ε.add hwt_R).mono' (hwt_m.mul (continuous_abs.measurable.comp
          (hρ_cont_ε.measurable.sub hρR_m))).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      have habs : |ρ_ε ε_k p - ρR p| ≤ ρ_ε ε_k p + ρR p :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hρ_nn_ε p), abs_of_nonneg (hρR_nn p)])
      simpa [mul_add] using mul_le_mul_of_nonneg_left habs (by positivity)
    have hpw_tri (p : Z) :
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ p| ≤
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ_ε ε_k p| +
            (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε_k p - ρR p| +
            (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρR p - ρ p| := by
      have h_abs := abs_sub_le (ρ_δ δ_k p) (ρ_ε ε_k p) (ρ p)
      have h_abs2 := abs_sub_le (ρ_ε ε_k p) (ρR p) (ρ p)
      have hwt_nn : 0 ≤ 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (h_abs.trans (add_le_add le_rfl h_abs2)) hwt_nn]
    have hsum_i : Integrable (fun p : Z =>
        ((1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ_ε ε_k p| +
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε_k p - ρR p|) +
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρR p - ρ p|) μ_st :=
      (hi_δε.add hi_εR).add hsub_st_i
    have hi_δorig : Integrable (fun p =>
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ p|) μ_st :=
      hsum_i.mono'
        (hwt_m.mul (continuous_abs.measurable.comp
          (hρ_sm_δ.continuous.measurable.sub hρ_m))).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
          exact hpw_tri p)
    have hδ_wt_st : ∫ p, (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ_ε ε_k p| ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hδ_wt_bnd
    have hε_wt_st : ∫ p, (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε_k p - ρR p| ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hε_wt_bnd
    have hR_wt_st : ∫ p, (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρR p - ρ p| ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hR_orig_bnd
    have hsum12_i : Integrable (fun p : Z =>
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ_ε ε_k p| +
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε_k p - ρR p|) μ_st :=
      hi_δε.add hi_εR
    have h_int_le := integral_mono hi_δorig hsum_i hpw_tri
    rw [integral_add hsum12_i hsub_st_i, integral_add hi_δε hi_εR] at h_int_le
    change ∫ p, (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ_k p - ρ p|
      ∂((volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P))) ≤ η
    rw [h_st_eq]
    linarith
  · -- Space-time `L¹` current error
    have hF_occ_R : occupationMeasure hT νR = μ_st.withDensity (fun p => ENNReal.ofReal (ρR p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume
        hρR_m.aemeasurable fun t => (hνR_vol t).2
    have hρ_i_R : Integrable ρR μ_st := by
      refine integrable_of_lintegral_ofReal_lt_top hρR_m.aestronglyMeasurable
        (Eventually.of_forall hρR_nn) ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hF_occ_R]
      exact measure_lt_top _ _
    have hact_st_R : (∫⁻ p, (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) ∂μ_st) < ⊤ := by
      rwa [← h_st_eq]
    have hF_i_R : Integrable FR μ_st :=
      integrable_field_of_real_action hρ_i_R (Eventually.of_forall hρR_nn)
        hFR_m.aestronglyMeasurable hact_st_R.ne
    have hi_δε : Integrable (fun p => ‖F_δ δ_k p - F_ε ε_k p‖) μ_st := (hF_i_δ.sub hF_i_ε).norm
    have hi_εR : Integrable (fun p => ‖F_ε ε_k p - FR p‖) μ_st := (hF_i_ε.sub hF_i_R).norm
    have hi_Rorig : Integrable (fun p => ‖FR p - F p‖) μ_st := (hF_i_R.sub hF_orig_i).norm
    have hi_δorig : Integrable (fun p => ‖F_δ δ_k p - F p‖) μ_st := (hF_i_δ.sub hF_orig_i).norm
    have hpw_tri (p : Z) :
        ‖F_δ δ_k p - F p‖ ≤ ‖F_δ δ_k p - F_ε ε_k p‖ + ‖F_ε ε_k p - FR p‖ + ‖FR p - F p‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (F_δ δ_k p) (F_ε ε_k p) (F p)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (F_ε ε_k p) (FR p) (F p)
      linarith
    have hFsum_i : Integrable (fun p : Z =>
        (‖F_δ δ_k p - F_ε ε_k p‖ + ‖F_ε ε_k p - FR p‖) + ‖FR p - F p‖) μ_st :=
      (hi_δε.add hi_εR).add hi_Rorig
    have hδ_F_st : ∫ p, ‖F_δ δ_k p - F_ε ε_k p‖ ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hδ_F_bnd
    have hε_F_st : ∫ p, ‖F_ε ε_k p - FR p‖ ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hε_F_bnd
    have hR_F_st : ∫ p, ‖FR p - F p‖ ∂μ_st ≤ η / 3 := by
      simpa only [h_st_eq] using hFL1_R_bnd
    have hFsum12_i : Integrable (fun p : Z =>
        ‖F_δ δ_k p - F_ε ε_k p‖ + ‖F_ε ε_k p - FR p‖) μ_st :=
      hi_δε.add hi_εR
    have h_int_le := integral_mono hi_δorig hFsum_i hpw_tri
    rw [integral_add hFsum12_i hi_Rorig, integral_add hi_δε hi_εR] at h_int_le
    change ∫ p, ‖F_δ δ_k p - F p‖ ∂((volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P))) ≤ η
    rw [h_st_eq]
    linarith
  · -- Real action error
    have h1 := hδ_act_bnd
    have h2 := hε_act_bnd
    have h3 := hact_R_bnd
    have htri1 := abs_sub_le
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖F_δ δ_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ_k p)).toReal
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖F_ε ε_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε_k p)).toReal
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal
    have htri2 := abs_sub_le
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖F_ε ε_k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε_k p)).toReal
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal
    linarith
  · -- Entropy upper bounds
    intro t
    have hu := hδ₁_spec δ_k hδ_mem1 t
    have he := hent_ε ε_k hε_mem t
    have h_tot_1 : (klDiv (ν_δ δ_k hδ_full t : Measure P) μ).toReal ≤
        (klDiv (ν_ε ε_k hε_mem t : Measure P) μ).toReal + η / 3 := by
      linarith [(abs_sub_le_iff.mp hu.2.2.1).1]
    have h_fst_1 : (klDiv ((ν_δ δ_k hδ_full t : Measure P).fst) μ_X).toReal ≤
        (klDiv ((ν_ε ε_k hε_mem t : Measure P).fst) μ_X).toReal + η / 3 := by
      linarith [(abs_sub_le_iff.mp hu.2.2.2.2).1]
    refine ⟨?_, ?_⟩
    · linarith [he.2.1, hε_ent_bnd]
    · linarith [he.2.2.2, hε_ent_bnd]

end DiagonalHelpers

section MainTheorem

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Theorem A.7** (`thm:recovery`, `arXiv:2611.04831v2`, lines 1784–1793):
under the exact assumptions of `thm:weak` (`Proposition A.1` / `Theorem 4.1`),
there exist globally `ContDiff ℝ ∞` density-current pairs `(ρ_k k, F_k k)`
compactly supported in phase space uniformly in time on all of `ℝ`, with
nonnegative density, unit mass and continuous probability laws `ν_k k` on
`[0, T]`, satisfying the weak continuity equation on `(0, T) × P` and
converging to `(ν, ρ, F)` in uniform-in-time `W₂`, weighted space-time `L¹`
density, space-time `L¹` current, extended and real action, strong `L²`
normalized currents, and both pointwise and `L¹(0, T)` total and
spatial-marginal entropies. -/
theorem compact_recovery_of_original_gibbs_curve
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ_X : Measure V := volume.withDensity (fun x : V => ENNReal.ofReal
      (Real.exp (-U x) / (∫ y, Real.exp (-U y))))
    let μ : Measure P := μ_X.prod (stdGaussian V)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (_hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (_hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤)
      (W : Z → V) (_hW : Measurable W)
      (_hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤)
      (_hFisher : (∫⁻ t,
        4 * ⨅ (G : P → V)
          (_ : LocallyIntegrableOn (fun z => Real.sqrt (g (projIcc 0 T hT t) z)) (⊤ : Opens P) volume ∧
            LocallyIntegrableOn G (⊤ : Opens P) volume ∧
            ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
              (∫ z in (⊤ : Opens P), Real.sqrt (g (projIcc 0 T hT t) z) * fderiv ℝ φ z (0, v)) =
                -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G z) v)),
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
        (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
          Real.exp (-(‖z.2‖ ^ 2) / 2))
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let F : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
    (LocallyIntegrableOn J Ω volume ∧ ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    ∃ (R_bnd : ℕ → ℝ) (ν_k : ℕ → C(Icc 0 T, ProbabilityMeasure P))
      (ρ_k : ℕ → Z → ℝ) (F_k : ℕ → Z → V),
      (∀ k : ℕ,
        0 ≤ R_bnd k ∧
        ContDiff ℝ ∞ (ρ_k k) ∧
        ContDiff ℝ ∞ (F_k k) ∧
        (∀ p : Z, 0 ≤ ρ_k k p) ∧
        (∀ p : Z, ρ_k k p = 0 → F_k k p = 0) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R_bnd k) → ρ_k k p = 0 ∧ F_k k p = 0) ∧
        (∀ t ∈ Icc 0 T, (∫ z : P, ρ_k k (t, z)) = 1) ∧
        (∀ t : Icc 0 T, (ν_k k t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_k k (t.1, z)))) ∧
        (∀ t : Icc 0 T, (ν_k k t : Measure P) (Metric.closedBall (0 : P) (R_bnd k))ᶜ = 0) ∧
        HasWeakDivergenceZero Ω volume
          (fun p => (ρ_k k p, (ρ_k k p • p.2.2, -(ρ_k k p • gradient U p.2.1) + F_k k p))) ∧
        Integrable (F_k k) ((volume.restrict (Ioo 0 T)).prod volume) ∧
        ((∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) < ⊤) ∧
        (∀ t : Icc 0 T, klDiv (ν_k k t : Measure P) μ ≠ ⊤ ∧
          klDiv ((ν_k k t : Measure P).fst) μ_X ≠ ⊤)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t : Icc 0 T,
        wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
          ENNReal.ofReal ε) ∧
      Tendsto (fun k => ⨆ t : Icc 0 T,
        wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)))
        atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k k p - F p‖) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) atTop
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p))) ∧
      Tendsto (fun k => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)).toReal) atTop
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal) ∧
      Tendsto (fun k => eLpNorm
        (fun p => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p)
        2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        ‖(Real.sqrt (ρ_k k p))⁻¹ • F_k k p - (Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) atTop (𝓝 0) ∧
      (∀ t : Icc 0 T, Tendsto (fun k => (klDiv (ν_k k t : Measure P) μ).toReal)
        atTop (𝓝 (klDiv (ν t : Measure P) μ).toReal)) ∧
      (∀ t : Icc 0 T, Tendsto (fun k => (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal)
        atTop (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal)) ∧
      Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv (ν_k k (projIcc 0 T hT t) : Measure P) μ).toReal -
          (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal|) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv ((ν_k k (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal -
          (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal|) atTop (𝓝 0) := by
  classical
  intro μ_X μ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher
    κ f w ρ F Ω J hweak
  have h_isProb_X : IsProbabilityMeasure μ_X := isProbabilityMeasure_gibbs U hZ
  have h_isProb_μ : IsProbabilityMeasure μ := inferInstance
  -- Internal quadratic coercivity from the Hessian lower bound (Semiconvex.lean)
  obtain ⟨c, C₀, hc, _hC₀_nn, hE_x⟩ :=
    exists_coercive_quadratic_correction_of_hessian_lower_bound (hU.of_le (by simp)) hHessian
  have hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 :=
    fun z => by linarith [hE_x z.1]
  -- Original superposition bounds and entropy finiteness
  obtain ⟨hν_lp_2, _, A, hA, hFA, hA_energy, Q, hQ_marg, _, _, hQ_sup_fin⟩ :=
    superposition_from_original_gibbs_curve T hT U hU hZ K hHessian c C₀ hc hE
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hweak
  obtain ⟨_, _, _, _, _, _, hKL_fin, _, _⟩ :=
    SpaceTimeHWI.Paper.entropy_chain_rule T hT U hU hZ K hHessian
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher hweak
  have hKL_t_fin (t : Icc 0 T) :
      klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv ((ν t : Measure P).fst) μ_X ≠ ⊤ := by
    have ht_eq : projIcc 0 T hT t.1 = t := by ext; simp [projIcc_of_mem hT t.2]
    have hlt : klDiv (ν t : Measure P) μ < ⊤ := by
      have h0 := hKL_fin t.1 t.2
      rwa [ht_eq] at h0
    have hfst_le : klDiv ((ν t : Measure P).fst) μ_X ≤ klDiv (ν t : Measure P) μ :=
      (klDiv_marginal_and_conditional_le (ν := (ν t : Measure P)) (μ := μ_X)
        (κ := stdGaussian V)).1
    exact ⟨hlt.ne, (hlt.trans_le' hfst_le).ne⟩
  -- Original space-time density & current integrability, weighted integrability, and finite action
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : μ = volume.withDensity (fun z : P => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hf_orig := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  have hf_orig_m : Measurable f :=
    Probability.measurable_toReal_kernel_rnDeriv_const (probabilityCurveKernel hT ν) μ
  have hρ_m : Measurable ρ := (hw_cont.measurable.comp measurable_snd).mul hf_orig_m
  have hρ_nn (p : Z) : 0 ≤ ρ p := mul_nonneg (hw_pos p.2).le (hf_orig.2.1 p)
  have hρ_vol (t : Icc 0 T) :
      (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))) := by
    have hνt_f : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [probabilityCurveKernel_of_mem hT ν t.2] using (hf_orig.2.2.1 t.1).2.2.symm
    rw [hνt_f, hμ_eq]
    exact withDensity_mul_of_pos volume hw_cont.measurable (fun z => (hw_pos z).le)
      (hf_orig_m.comp measurable_prodMk_left)
  have hocc_orig_wd : occupationMeasure hT ν =
      μ_st.withDensity (fun p => ENNReal.ofReal (ρ p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT ν volume hρ_m.aemeasurable hρ_vol
  have hρ_orig_i : Integrable ρ μ_st := by
    refine integrable_of_lintegral_ofReal_lt_top hρ_m.aestronglyMeasurable
      (Eventually.of_forall hρ_nn) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_orig_wd]
    exact measure_lt_top _ _
  have hwt_m : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) :=
    (measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
      ((measurable_snd.comp measurable_snd).norm.pow_const 2)
  have hwt_orig_i : Integrable (fun p : Z => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p) μ_st := by
    have hm : Measurable (fun p : Z => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p) := hwt_m.mul hρ_m
    refine integrable_of_lintegral_ofReal_lt_top hm.aestronglyMeasurable
      (Eventually.of_forall fun p => mul_nonneg (by positivity) (hρ_nn p)) ?_
    let ψ : Z → ℝ := fun p => 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2
    have h_lint_eq : (∫⁻ p, ENNReal.ofReal (ψ p * ρ p) ∂μ_st) =
        ∫⁻ p, ENNReal.ofReal (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) ∂(occupationMeasure hT ν) := by
      rw [hocc_orig_wd, lintegral_withDensity_eq_lintegral_mul _ hρ_m.ennreal_ofReal
        hwt_m.ennreal_ofReal]
      refine lintegral_congr fun p => ?_
      dsimp only [ψ, Pi.mul_apply]
      rw [mul_comm, ENNReal.ofReal_mul (hρ_nn p)]
    rw [h_lint_eq, lintegral_occupationMeasure hT ν hwt_m.ennreal_ofReal]
    let M_Q : ℝ≥0∞ := 1 + ∫⁻ γ : C(Icc 0 T, P),
      ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)
        ∂(Q : Measure C(Icc 0 T, P))
    have hM_Q_lt : M_Q < ⊤ := ENNReal.add_lt_top.2 ⟨by simp, hQ_sup_fin⟩
    have hslice (s : Icc 0 T) : (∫⁻ z : P, ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν s : Measure P)) ≤ M_Q := by
      have hm_z : Measurable (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :=
        ((measurable_const.add (measurable_fst.norm.pow_const 2)).add
          (measurable_snd.norm.pow_const 2)).ennreal_ofReal
      have heval_c : Continuous (fun γ : C(Icc 0 T, P) => γ s) := continuous_eval_const s
      rw [← hQ_marg s, ProbabilityMeasure.toMeasure_map, lintegral_map hm_z heval_c.measurable]
      have hpw (γ : C(Icc 0 T, P)) :
          ENNReal.ofReal (1 + ‖(γ s).1‖ ^ 2 + ‖(γ s).2‖ ^ 2) ≤
            1 + ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) := by
        rw [add_assoc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        exact add_le_add le_rfl (le_iSup (fun t : Icc 0 T =>
          ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)) s)
      calc
        (∫⁻ γ : C(Icc 0 T, P), ENNReal.ofReal (1 + ‖(γ s).1‖ ^ 2 + ‖(γ s).2‖ ^ 2)
            ∂(Q : Measure C(Icc 0 T, P)))
            ≤ ∫⁻ γ : C(Icc 0 T, P),
                (1 + ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2))
                ∂(Q : Measure C(Icc 0 T, P)) := lintegral_mono hpw
        _ = M_Q := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    calc
      (∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (ψ (t, z)) ∂probabilityCurveKernel hT ν t)
          ≤ ∫⁻ _ in Ioo 0 T, M_Q := setLIntegral_mono' measurableSet_Ioo fun t _ =>
            hslice (projIcc 0 T hT t)
      _ = M_Q * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ < ⊤ := ENNReal.mul_lt_top hM_Q_lt ENNReal.ofReal_lt_top
  have hact_orig_eq : (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂μ_st) =
      ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν := by
    rw [hocc_orig_wd, lintegral_withDensity_eq_lintegral_mul _ hρ_m.ennreal_ofReal
      ((hA.norm.pow_const 2).ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [hFA] with p hp
    dsimp only [Pi.mul_apply, Function.comp_def]
    rw [show F p = ρ p • A p from hp.symm, action_ratio_smul_eq (hρ_nn p) (A p)]
  have hact_orig_fin_st : (∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂μ_st) < ⊤ := by
    rw [hact_orig_eq, lintegral_occupationMeasure hT ν ((hA.norm.pow_const 2).ennreal_ofReal)]
    have h_eq : (∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
        ∂probabilityCurveKernel hT ν t) =
        ∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
          ∂(ν (projIcc 0 T hT t) : Measure P) := rfl
    rw [h_eq, hA_energy]
    exact hcontrol
  have hact_orig_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤ := by
    rwa [h_st_eq]
  have hF_m : Measurable F := (hw_cont.measurable.comp measurable_snd).smul hW
  have hF_orig_i : Integrable F μ_st :=
    integrable_field_of_real_action hρ_orig_i (Eventually.of_forall hρ_nn)
      hF_m.aestronglyMeasurable hact_orig_fin_st.ne
  -- Step 1: trajectory restriction
  obtain ⟨R₀, hR₀, M_ent, _hM_ent, νR, _gR, _qR, ρR, FR, hR_props,
      hW2_R, hL1wt_R, hact_R, hFL1_R, hEnt_pw_R, hEnt_fst_R, _hEnt_L1_R, _hEnt_fst_L1_R⟩ :=
    controlled_path_restriction T hT U hU hZ K hHessian c C₀ hc hE
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher hweak
  -- Diagonal choice of `(R_k, ε_k, δ_k)` for each `k : ℕ`
  let η : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hη_pos (k : ℕ) : 0 < η k := by positivity
  have hη_le_one (k : ℕ) : η k ≤ 1 := by
    dsimp only [η]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hη_tendsto : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hStep1_choose (k : ℕ) : ∃ R : ℝ,
      max R₀ (k : ℝ) ≤ R ∧
      (∀ t : Icc 0 T, wasserstein 2 ((νR R t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
        ENNReal.ofReal (η k / 3)) ∧
      (∀ t : Icc 0 T, ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤
        η k / (3 * (T + 1))) ∧
      (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR R p - F p‖) ≤ η k / 3 ∧
      |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)).toReal -
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal| ≤ η k / 3 := by
    have h1 : ∀ᶠ R in atTop, max R₀ (k : ℝ) ≤ R := eventually_ge_atTop _
    have h2 := hW2_R (η k / 3) (div_pos (hη_pos k) (by norm_num))
    have h3 := hL1wt_R (η k / (3 * (T + 1))) (div_pos (hη_pos k) (by positivity))
    have h4 : ∀ᶠ R in atTop, (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR R p - F p‖) ≤ η k / 3 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hFL1_R (η k / 3) (div_pos (hη_pos k) (by norm_num))
      refine eventually_atTop.mpr ⟨N, fun R hR => ?_⟩
      have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR R p - F p‖ :=
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _
      have h0 := hN R hR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      exact h0.le
    have h5 : ∀ᶠ R in atTop,
        |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)).toReal -
          (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal| ≤ η k / 3 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hact_R (η k / 3) (div_pos (hη_pos k) (by norm_num))
      refine eventually_atTop.mpr ⟨N, fun R hR => ?_⟩
      have h0 := hN R hR
      rw [Real.dist_eq] at h0
      exact h0.le
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and h5))))
    exact ⟨R, hR R le_rfl⟩
  choose R_k hR_k_spec using hStep1_choose
  have hR_ge (k : ℕ) : R₀ ≤ R_k k := (le_max_left R₀ (k : ℝ)).trans (hR_k_spec k).1
  have hR_nn (k : ℕ) : 0 ≤ R_k k := hR₀.trans (hR_ge k)
  have hR_tendsto : Tendsto R_k atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_ge b
    refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    exact hK.trans ((Nat.cast_le.mpr hk).trans ((le_max_right R₀ (k : ℝ)).trans (hR_k_spec k).1))
  have hDiag (k : ℕ) :=
    let hRk := hR_props (R_k k) (hR_ge k)
    recovery_per_k_diagonal T hT U hU hZ ν ρ F hρ_m hρ_nn hwt_orig_i hF_orig_i (R_k k)
      (hR_nn k) (νR (R_k k)) (ρR (R_k k)) (FR (R_k k))
      hRk.2.2.1.1 hRk.2.2.1.2.1 hRk.2.2.1.2.2.1 hRk.2.2.1.2.2.2.1 hRk.2.2.1.2.2.2.2.1
      hRk.2.2.1.2.2.2.2.2 hRk.2.2.2.2.1 hRk.2.2.2.2.2.1
      (fun t => ⟨(hRk.2.2.2.2.2.2 t).1, (hRk.2.2.2.2.2.2 t).2.2.1⟩)
      (hη_pos k) (hR_k_spec k).2.1 (hR_k_spec k).2.2.1 (hR_k_spec k).2.2.2.1 (hR_k_spec k).2.2.2.2
  choose R_bnd ν_k ρ_k F_k hk_spec using hDiag
  -- Clean destructured accessors
  have h_R_nn (k : ℕ) : 0 ≤ R_bnd k := (hk_spec k).1.1
  have h_ρ_sm (k : ℕ) : ContDiff ℝ ∞ (ρ_k k) := (hk_spec k).1.2.1
  have h_F_sm (k : ℕ) : ContDiff ℝ ∞ (F_k k) := (hk_spec k).1.2.2.1
  have h_ρ_nn (k : ℕ) : ∀ p : Z, 0 ≤ ρ_k k p := (hk_spec k).1.2.2.2.1
  have h_supp (k : ℕ) : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R_bnd k) →
      ρ_k k p = 0 ∧ F_k k p = 0 := (hk_spec k).1.2.2.2.2.2.1
  have h_vol (k : ℕ) : ∀ t : Icc 0 T, (ν_k k t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ_k k (t.1, z))) :=
    (hk_spec k).1.2.2.2.2.2.2.2.1
  have h_ball (k : ℕ) : ∀ t : Icc 0 T,
      (ν_k k t : Measure P) (Metric.closedBall (0 : P) (R_bnd k))ᶜ = 0 :=
    (hk_spec k).1.2.2.2.2.2.2.2.2.1
  have h_F_i (k : ℕ) : Integrable (F_k k) μ_st := (hk_spec k).1.2.2.2.2.2.2.2.2.2.2.1
  have h_act_fin (k : ℕ) : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) < ⊤ :=
    (hk_spec k).1.2.2.2.2.2.2.2.2.2.2.2.1
  have h_ent_fin (k : ℕ) : ∀ t : Icc 0 T,
      klDiv (ν_k k t : Measure P) μ ≠ ⊤ ∧ klDiv ((ν_k k t : Measure P).fst) μ_X ≠ ⊤ :=
    (hk_spec k).1.2.2.2.2.2.2.2.2.2.2.2.2
  have h_W2_bnd (k : ℕ) : ∀ t : Icc 0 T,
      wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
        ENNReal.ofReal (η k) := (hk_spec k).2.1
  have h_wt_bnd (k : ℕ) : (∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) ≤ η k := (hk_spec k).2.2.1
  have h_F_bnd (k : ℕ) : (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k k p - F p‖) ≤ η k :=
    (hk_spec k).2.2.2.1
  have h_act_bnd (k : ℕ) : |(∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)).toReal -
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal| ≤ η k := (hk_spec k).2.2.2.2.1
  have h_ent_bnd (k : ℕ) : ∀ t : Icc 0 T,
      (klDiv (ν_k k t : Measure P) μ).toReal ≤ (klDiv (νR (R_k k) t : Measure P) μ).toReal + η k ∧
      (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal ≤
        (klDiv ((νR (R_k k) t : Measure P).fst) μ_X).toReal + η k :=
    (hk_spec k).2.2.2.2.2.1
  have h_ρ_i (k : ℕ) : Integrable (ρ_k k) μ_st := (hk_spec k).2.2.2.2.2.2
  -- Limits
  have hW2_unif : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t : Icc 0 T,
      wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_tendsto ε hε
    refine eventually_atTop.mpr ⟨K, fun k hk t => ?_⟩
    have hη_lt : η k < ε := by
      have h0 := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at h0
      exact h0
    exact (h_W2_bnd k t).trans (ENNReal.ofReal_le_ofReal hη_lt.le)
  have h_wt_tendsto : Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_tendsto ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p| :=
      setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ =>
        mul_nonneg (by positivity) (abs_nonneg _)
    have h0 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (h_wt_bnd k).trans_lt h0
  have h_F_tendsto : Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k k p - F p‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_tendsto ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hnn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_k k p - F p‖ :=
      setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _
    have h0 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (h_F_bnd k).trans_lt h0
  have h_act_real_tendsto : Tendsto (fun k => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)).toReal) atTop
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_tendsto ε hε
    refine ⟨K, fun k hk => ?_⟩
    have h0 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at h0
    rw [Real.dist_eq]
    exact (h_act_bnd k).trans_lt h0
  have h_act_enn_tendsto : Tendsto (fun k => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) atTop
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p))) := by
    have h1 := ENNReal.continuous_ofReal.tendsto _ |>.comp h_act_real_tendsto
    rw [ENNReal.ofReal_toReal hact_orig_fin.ne] at h1
    exact h1.congr fun k => ENNReal.ofReal_toReal (h_act_fin k).ne
  obtain ⟨h_eLpNorm_tendsto, h_sq_tendsto⟩ :=
    recovery_normalized_L2_and_sq T ρ_k ρ F_k F R_bnd h_R_nn (fun k p hp => (h_supp k p hp).1)
      (fun k => (h_ρ_sm k).continuous.measurable) hρ_m h_ρ_nn hρ_nn
      (fun k => (h_F_sm k).continuous.measurable) hF_m h_ρ_i hρ_orig_i hwt_orig_i h_F_i hF_orig_i
      h_act_fin hact_orig_fin h_wt_tendsto h_F_tendsto h_act_enn_tendsto
  -- Entropy pointwise convergence (total & spatial marginal)
  have hEnt_pw : ∀ t : Icc 0 T,
      Tendsto (fun k => (klDiv (ν_k k t : Measure P) μ).toReal) atTop
        (𝓝 (klDiv (ν t : Measure P) μ).toReal) := by
    intro t
    have hnar := (narrow_and_fst_of_wasserstein_tendsto (fun k => ν_k k t) (ν t) R_bnd h_R_nn
      (fun k => h_ball k t) (hν_lp_2 t) (fun ε hε => (hW2_unif ε hε).mono fun k hk => hk t)).1
    have hliminf := le_liminf_klDiv_of_narrow_tendsto μ (fun k => ν_k k t) (ν t) hnar (hKL_t_fin t).1
    refine tendsto_toReal_of_le_liminf_and_le (fun k => (h_ent_fin k t).1) (hKL_t_fin t).1
      hliminf (fun k => (h_ent_bnd k t).1) ?_
    rw [← add_zero (klDiv (ν t : Measure P) μ).toReal]
    exact ((hEnt_pw_R t).comp hR_tendsto).add hη_tendsto
  have hEnt_fst_pw : ∀ t : Icc 0 T,
      Tendsto (fun k => (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal) atTop
        (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal) := by
    intro t
    have hnar := (narrow_and_fst_of_wasserstein_tendsto (fun k => ν_k k t) (ν t) R_bnd h_R_nn
      (fun k => h_ball k t) (hν_lp_2 t) (fun ε hε => (hW2_unif ε hε).mono fun k hk => hk t)).2
    have hliminf := le_liminf_klDiv_of_narrow_tendsto μ_X
      (fun k => (ν_k k t).map Prod.fst) ((ν t).map Prod.fst) hnar (hKL_t_fin t).2
    refine tendsto_toReal_of_le_liminf_and_le (fun k => (h_ent_fin k t).2) (hKL_t_fin t).2
      hliminf (fun k => (h_ent_bnd k t).2) ?_
    rw [← add_zero (klDiv ((ν t : Measure P).fst) μ_X).toReal]
    exact ((hEnt_fst_R t).comp hR_tendsto).add hη_tendsto
  -- Entropy `L¹(0, T)` convergence
  have h_ent_meas (k : ℕ) :
      Measurable (fun t : ℝ => (klDiv (ν_k k (projIcc 0 T hT t) : Measure P) μ).toReal) ∧
      Measurable (fun t : ℝ => (klDiv ((ν_k k (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal) :=
    klDiv_continuous_density_meas T hT U hU hZ (ν_k k) (ρ_k k)
      (h_ρ_sm k).continuous (h_ρ_nn k) (h_vol k)
  have h_ent_orig_meas :
      Measurable (fun t : ℝ => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal) :=
    measurable_of_tendsto_metrizable (fun k => (h_ent_meas k).1)
      (tendsto_pi_nhds.mpr fun t => hEnt_pw (projIcc 0 T hT t))
  have h_ent_fst_orig_meas :
      Measurable (fun t : ℝ => (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal) :=
    measurable_of_tendsto_metrizable (fun k => (h_ent_meas k).2)
      (tendsto_pi_nhds.mpr fun t => hEnt_fst_pw (projIcc 0 T hT t))
  have h_ent_unif_bnd : ∃ B : ℝ, ∀ k : ℕ, ∀ t : Icc 0 T,
      (klDiv (ν_k k t : Measure P) μ).toReal ≤ B ∧
      (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal ≤ B ∧
      (klDiv (ν t : Measure P) μ).toReal ≤ B ∧
      (klDiv ((ν t : Measure P).fst) μ_X).toReal ≤ B := by
    refine ⟨M_ent + 1, fun k t => ?_⟩
    have hRk := hR_props (R_k k) (hR_ge k)
    have hR_ent := hRk.2.2.2.2.2.2 t
    have hkl_k := h_ent_bnd k t
    have h1 : (klDiv (ν_k k t : Measure P) μ).toReal ≤ M_ent + 1 := by
      linarith [hkl_k.1, hR_ent.2.1, hη_le_one k]
    have h2 : (klDiv ((ν_k k t : Measure P).fst) μ_X).toReal ≤ M_ent + 1 := by
      linarith [hkl_k.2, hR_ent.2.2.2, hη_le_one k]
    have h_zero_tot : (klDiv (ν t : Measure P) μ).toReal ≤ M_ent + 1 :=
      le_of_tendsto (hEnt_pw t) (Eventually.of_forall fun m => by
        linarith [(h_ent_bnd m t).1, (hR_props (R_k m) (hR_ge m)).2.2.2.2.2.2 t |>.2.1,
          hη_le_one m])
    have h_zero_fst : (klDiv ((ν t : Measure P).fst) μ_X).toReal ≤ M_ent + 1 :=
      le_of_tendsto (hEnt_fst_pw t) (Eventually.of_forall fun m => by
        linarith [(h_ent_bnd m t).2, (hR_props (R_k m) (hR_ge m)).2.2.2.2.2.2 t |>.2.2.2,
          hη_le_one m])
    exact ⟨h1, h2, h_zero_tot, h_zero_fst⟩
  obtain ⟨B, hB⟩ := h_ent_unif_bnd
  refine ⟨R_bnd, ν_k, ρ_k, F_k, fun k => (hk_spec k).1, hW2_unif,
    tendsto_iSup_ennreal_of_uniform_ofReal _ hW2_unif, h_wt_tendsto, h_F_tendsto,
    h_act_enn_tendsto, h_act_real_tendsto, h_eLpNorm_tendsto, h_sq_tendsto,
    hEnt_pw, hEnt_fst_pw, ?_, ?_⟩
  · refine tendsto_l1_abs_sub_of_pw T B _ _ (fun k => (h_ent_meas k).1) h_ent_orig_meas
      (fun k t => ?_) (fun t => hEnt_pw (projIcc 0 T hT t))
    have h1 := (hB k (projIcc 0 T hT t)).1
    have h2 := (hB k (projIcc 0 T hT t)).2.2.1
    rw [abs_sub_le_iff]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := klDiv (ν (projIcc 0 T hT t) : Measure P) μ)],
      by linarith [ENNReal.toReal_nonneg (a := klDiv (ν_k k (projIcc 0 T hT t) : Measure P) μ)]⟩
  · refine tendsto_l1_abs_sub_of_pw T B _ _ (fun k => (h_ent_meas k).2) h_ent_fst_orig_meas
      (fun k t => ?_) (fun t => hEnt_fst_pw (projIcc 0 T hT t))
    have h1 := (hB k (projIcc 0 T hT t)).2.1
    have h2 := (hB k (projIcc 0 T hT t)).2.2.2
    rw [abs_sub_le_iff]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X)],
      by linarith [ENNReal.toReal_nonneg (a := klDiv ((ν_k k (projIcc 0 T hT t) : Measure P).fst) μ_X)]⟩

end MainTheorem

end SpaceTimeHWI.Kinetic
