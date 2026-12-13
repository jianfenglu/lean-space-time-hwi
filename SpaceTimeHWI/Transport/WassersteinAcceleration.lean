/-
Smooth-flow Wasserstein first-variation and second-derivative acceleration inequality (`eq:weak-acceleration`).
-/
module

public import SpaceTimeHWI.Kinetic.SmoothSuperposition
import SpaceTimeHWI.Kinetic.FlowStraightening
public import SpaceTimeHWI.Frozen.TransportStability
public import SpaceTimeHWI.Transport.CurrentStability
public import SpaceTimeHWI.Transport.WassersteinMoment
public import SpaceTimeHWI.Transport.MapUniqueness
public import SpaceTimeHWI.Analysis.EnergyCutoff
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Wasserstein acceleration inequality (`eq:weak-acceleration`)

For a smooth spatial continuity curve `∂_t μ_t + ∇·(m_t μ_t) = 0` on `[0, T]` whose
velocity field `m` vanishes outside a ball `closedBall 0 R`, we:
1. Cut `m` off smoothly outside an open neighborhood of `[0, T] × closedBall 0 R` to a globally
   smooth compactly supported field `m_c` agreeing with `m` on `[0, T] × V`.
2. Push `μ_t` forward along the smooth global flow `Φ s t x` of `(1, m_c)` in both time
   directions (`(μ t).map (Φ s t) = μ (t + s)`) and derive uniform 1st- and 3rd-order
   Taylor bounds in `s`.
3. Use `SpaceTimeHWI.Paper.transport_stability` and graph lifts in `WithLp 2 (V × V)` to prove
   continuity of `D t = (1/2) W₂²(μ_t, σ)`, `C t = ∫ ⟪m_t, x - T_t x⟫ dμ_t`, and the
   acceleration observable `A_c t`.
4. Derive a uniform cubic upper barrier `D(t+s) ≤ D(t) + s C(t) + (s²/2) A_c(t) + C₁ |s|³`,
   deduce `d/dt D = C` on `(0, T)` and its closed-endpoint FTC on `[0, T]`, and conclude
   the distributional second-derivative inequality `eq:weak-acceleration`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Metric
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Kinetic SpaceTimeHWI.Analysis
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval

namespace SpaceTimeHWI.Transport

section SmoothCutoff

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma exists_time_cutoff_smooth (T : ℝ) (_hT : 0 ≤ T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), θ t = 1) ∧
      (∀ t, t ∉ Icc (-2 : ℝ) (T + 2) → θ t = 0) := by
  obtain ⟨φ, _, _, hφ_c, _, hφ01, hφ1, hφ0, _, _⟩ :=
    exists_smooth_energy_cutoff_profile
  let θ : ℝ → ℝ := fun t => φ (-t) * φ (t - T)
  refine ⟨θ, hφ_c.comp contDiff_neg |>.mul (hφ_c.comp (contDiff_id.sub contDiff_const)), ?_,
    fun t => ⟨mul_nonneg (hφ01 _).1 (hφ01 _).1,
      by nlinarith [(hφ01 (-t)).1, (hφ01 (-t)).2, (hφ01 (t - T)).1, (hφ01 (t - T)).2]⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-2 : ℝ)) (b := T + 2)) fun t ht => ?_
    rw [Function.mem_support] at ht
    by_contra hmem
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with h1 | h2
    · exact ht (by simp [θ, hφ0 (-t) (by linarith)])
    · exact ht (by simp [θ, hφ0 (t - T) (by linarith)])
  · simp only [θ, hφ1 (-t) (by linarith [ht.1]), hφ1 (t - T) (by linarith [ht.2]), mul_one]
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h1 | h2
    · simp [θ, hφ0 (-t) (by linarith)]
    · simp [θ, hφ0 (t - T) (by linarith)]

private lemma exists_compact_field_extension {T : ℝ} (hT : 0 ≤ T)
    {m : ℝ × V → V} (hm : ContDiff ℝ ∞ m)
    {R : ℝ} (hR : 0 ≤ R) (hm_supp : ∀ t ∈ Icc 0 T, ∀ x : V, R < ‖x‖ → m (t, x) = 0) :
    ∃ m_c : ℝ × V → V,
      ContDiff ℝ ∞ m_c ∧
      HasCompactSupport m_c ∧
      (∀ t ∈ Icc 0 T, ∀ x : V, m_c (t, x) = m (t, x)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : V, m_c =ᶠ[𝓝 (t, x)] m) := by
  obtain ⟨θ, hθ_c, _, _, hθ_one, hθ_zero⟩ := exists_time_cutoff_smooth T hT
  obtain ⟨φ, _, _, hφ_c, _, _, hφ1, hφ0, _, _⟩ := exists_smooth_energy_cutoff_profile
  let ψ : V → ℝ := fun x => φ (‖x‖ ^ 2 / (R + 1) ^ 2)
  have hψ_c : ContDiff ℝ ∞ ψ := by
    have hid : ContDiff ℝ ∞ (fun x : V => ⟪x, x⟫) := ContDiff.inner ℝ contDiff_id contDiff_id
    have hq : ContDiff ℝ ∞ (fun x : V => ‖x‖ ^ 2 / (R + 1) ^ 2) := by
      convert hid.div_const ((R + 1) ^ 2) using 1
      funext x; rw [real_inner_self_eq_norm_sq]
    exact hφ_c.comp hq
  have hψ_one : ∀ x : V, ‖x‖ ≤ R + 1 → ψ x = 1 := fun x hx => by
    have hR1 : 0 < R + 1 := by positivity
    apply hφ1
    rw [div_le_one (sq_pos_of_pos hR1)]
    nlinarith [norm_nonneg x]
  have hψ_zero : ∀ x : V, 2 * (R + 1) ≤ ‖x‖ → ψ x = 0 := fun x hx => by
    have hR1 : 0 < R + 1 := by positivity
    apply hφ0
    rw [le_div_iff₀ (sq_pos_of_pos hR1)]
    nlinarith
  let m_c : ℝ × V → V := fun z => (θ z.1 * ψ z.2) • m z
  refine ⟨m_c, ((hθ_c.comp contDiff_fst).mul (hψ_c.comp contDiff_snd)).smul hm, ?_, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-2 : ℝ)) (b := T + 2)).prod (isCompact_closedBall (0 : V) (2 * (R + 1))))
      fun z hz => ?_
    rw [Function.mem_support] at hz
    refine ⟨?_, ?_⟩
    · by_contra ht
      exact hz (by simp [m_c, hθ_zero z.1 ht])
    · rw [mem_closedBall_zero_iff]
      by_contra hlt
      push Not at hlt
      exact hz (by simp [m_c, hψ_zero z.2 hlt.le])
  · intro t ht x
    by_cases hx : ‖x‖ ≤ R + 1
    · simp [m_c, hθ_one t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hψ_one x hx]
    · push Not at hx
      have hm0 : m (t, x) = 0 := hm_supp t ht x (by linarith)
      simp [m_c, hm0]
  · intro t ht x
    by_cases hx : ‖x‖ < R + 1
    · have hnhd : (Ioo (-1 : ℝ) (T + 1) ×ˢ ball (0 : V) (R + 1)) ∈ 𝓝 (t, x) :=
        (isOpen_Ioo.prod isOpen_ball).mem_nhds
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_zero_iff.mpr hx⟩
      refine Filter.eventually_of_mem hnhd fun z hz => ?_
      simp [m_c, hθ_one z.1 hz.1, hψ_one z.2 (mem_ball_zero_iff.mp hz.2).le]
    · push Not at hx
      have hx_gt : R < ‖x‖ := by linarith
      have hnhd : (Ioo 0 T ×ˢ {y : V | R < ‖y‖}) ∈ 𝓝 (t, x) :=
        (isOpen_Ioo.prod (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨ht, hx_gt⟩
      refine Filter.eventually_of_mem hnhd fun z hz => ?_
      have hm0 : m z = 0 := hm_supp z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2
      simp [m_c, hm0]

end SmoothCutoff

section FlowTaylor

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma hasFDerivAt_acc_comp {m_c : ℝ × V → V} (hm_c : ContDiff ℝ ∞ m_c) :
    ContDiff ℝ ∞ (fun z : ℝ × V => fderiv ℝ m_c z (1, m_c z)) ∧
      (HasCompactSupport m_c → HasCompactSupport (fun z : ℝ × V => fderiv ℝ m_c z (1, m_c z))) := by
  refine ⟨(hm_c.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk hm_c),
    fun hsupp => ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz => ?_
  rw [Function.mem_support] at hz
  by_contra hmem
  have hev : m_c =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hmem
  have hm0 : m_c z = 0 := hev.eq_of_nhds
  have hfd0 : fderiv ℝ m_c z = 0 := by rw [hev.fderiv_eq]; simp
  exact hz (by simp [hm0, hfd0])

private lemma smooth_flow_and_taylor {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Icc 0 T, ProbabilityMeasure V))
    {m_c : ℝ × V → V} (hm_c : ContDiff ℝ ∞ m_c) (hm_supp : HasCompactSupport m_c)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set V), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT μ) m_c) :
    ∃ Φ : ℝ → ℝ → V → V, ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
      (∀ s t x, Φ 0 t x = x ∧ Continuous (Φ s t) ∧ Continuous (fun r => Φ r t x)) ∧
      (∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
        (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩) ∧
      (∀ s t : ℝ, ∀ x : V, ‖Φ s t x - x‖ ≤ M₁ * |s|) ∧
      (∀ s t : ℝ, ∀ x : V,
        ‖Φ s t x - (x + s • m_c (t, x) +
          (s ^ 2 / 2) • fderiv ℝ m_c (t, x) (1, m_c (t, x)))‖ ≤ M₃ * |s| ^ 3) := by
  let V_auto : ℝ × V → ℝ × V := fun z => (1, m_c z)
  have hV_c : ContDiff ℝ ∞ V_auto := contDiff_const.prodMk hm_c
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hm_supp hm_c (by simp)
  have hVL : LipschitzWith L V_auto :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [V_auto, Prod.dist_eq, max_eq_right (mul_nonneg L.2 (dist_nonneg (x := x) (y := y)))]
        using hL.dist_le_mul x y
  obtain ⟨θ, hθ_c, hθ_zero, hθ_ODE, hθ_group⟩ := exists_smooth_global_flow hV_c hVL
  let Φ : ℝ → ℝ → V → V := fun s t x => (θ (s, (t, x))).2
  let a_c : ℝ × V → V := fun z => fderiv ℝ m_c z (1, m_c z)
  obtain ⟨ha_c, ha_supp_fn⟩ := hasFDerivAt_acc_comp hm_c
  have ha_supp : HasCompactSupport a_c := ha_supp_fn hm_supp
  have hpush_all : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩ := by
    let ν' : C(Icc 0 T, ProbabilityMeasure (ℝ × V)) :=
      ⟨fun t => (μ t).map (fun x => ((t : ℝ), x)),
        continuous_probability_map_parameter μ.continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    have hlift : HasWeakContinuityEquation
        ⟨Ioo 0 T ×ˢ (univ : Set (ℝ × V)), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hT ν') (fun z => V_auto z.2) :=
      hasWeakContinuityEquation_clock_lift hT μ hweak
    have hid := probabilityCurve_eq_flow_pushforward hT ν' hθ_c hθ_zero hθ_ODE hθ_group hlift
    have hμ_from_zero (r : ℝ) (hr : r ∈ Icc 0 T) :
        μ ⟨r, hr⟩ = (μ ⟨0, le_rfl, hT⟩).map (Φ r 0) := by
      have hr0 := congrArg (fun ρ : ProbabilityMeasure (ℝ × V) => ρ.map Prod.snd) (hid ⟨r, hr⟩)
      apply ProbabilityMeasure.toMeasure_injective
      have hLHS : ((ν' ⟨r, hr⟩).map Prod.snd : Measure V) = (μ ⟨r, hr⟩ : Measure V) := by
        have hm1 : Measurable (fun x : V => (r, x)) := measurable_const.prodMk measurable_id
        dsimp [ν']
        rw [Measure.map_map measurable_snd hm1]
        simp [Function.comp_def]
      have hRHS : (((ν' ⟨0, le_rfl, hT⟩).map (fun z => θ (r - 0, z))).map Prod.snd : Measure V) =
          ((μ ⟨0, le_rfl, hT⟩).map (Φ r 0) : Measure V) := by
        have hm1 : Measurable (fun x : V => ((0 : ℝ), x)) := measurable_const.prodMk measurable_id
        have hm2 : Measurable (fun z : ℝ × V => θ (r - 0, z)) :=
          (hθ_c.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        dsimp [ν']
        rw [Measure.map_map measurable_snd hm2, Measure.map_map (measurable_snd.comp hm2) hm1]
        simp [Φ, Function.comp_def]
      exact hLHS.symm.trans ((congrArg ProbabilityMeasure.toMeasure hr0).trans hRHS)
    intro t s ht hts
    rw [hμ_from_zero t ht, hμ_from_zero (t + s) hts]
    apply ProbabilityMeasure.toMeasure_injective
    have hmΦt : Measurable (Φ t 0) :=
      (hθ_c.continuous.snd.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    have hmΦs : Measurable (Φ s t) :=
      (hθ_c.continuous.snd.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hmΦs hmΦt]
    congr 1; funext x
    have hclk : (θ (t, (0, x))).1 = t := by
      simpa using flow_time_coordinate hθ_zero hθ_ODE t (0, x)
    have hpair : (t, Φ t 0 x) = θ (t, (0, x)) := Prod.ext hclk.symm rfl
    change (θ (s, (t, Φ t 0 x))).2 = (θ (t + s, (0, x))).2
    rw [hpair, ← hθ_group, add_comm s t]
  have hΦ_deriv (t : ℝ) (x : V) (s : ℝ) :
      HasDerivAt (fun r => Φ r t x) (m_c (t + s, Φ s t x)) s := by
    have hd := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s (hθ_ODE s (t, x))
    have hclk : (θ (s, (t, x))).1 = t + s := by
      simpa [add_comm] using flow_time_coordinate hθ_zero hθ_ODE s (t, x)
    have hpair : θ (s, (t, x)) = (t + s, Φ s t x) := Prod.ext hclk rfl
    have hV : V_auto (θ (s, (t, x))) = (1, m_c (t + s, Φ s t x)) := by
      rw [hpair]
    simpa [Φ, Function.comp_def, hV] using hd
  obtain ⟨M₁, hM₁⟩ : ∃ C : ℝ, ∀ z : ℝ × V, ‖m_c z‖ ≤ C :=
    hm_c.continuous.bounded_above_of_compact_support hm_supp
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (m_c 0)).trans (hM₁ 0)
  let K₃_fun : (ℝ × V) → ℝ := fun z => ‖fderiv ℝ a_c z (1, m_c z)‖
  have hK₃_cont : Continuous K₃_fun :=
    (((ha_c.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk hm_c.continuous))).norm
  have hK₃_supp : HasCompactSupport K₃_fun := by
    refine HasCompactSupport.of_support_subset_isCompact ha_supp.isCompact fun z hz => ?_
    rw [Function.mem_support] at hz
    by_contra hmem
    rw [notMem_tsupport_iff_eventuallyEq] at hmem
    have hfd0 : fderiv ℝ a_c z = 0 := by rw [hmem.fderiv_eq]; simp
    exact hz (by simp [K₃_fun, hfd0])
  obtain ⟨M₃, hM₃⟩ : ∃ C : ℝ, ∀ z : ℝ × V, K₃_fun z ≤ C := by
    obtain ⟨C, hC⟩ := hK₃_cont.bounded_above_of_compact_support hK₃_supp
    refine ⟨C, fun z => ?_⟩
    simpa only [K₃_fun, norm_norm] using hC z
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0)
  refine ⟨Φ, M₁, M₃, hM₁_nn, hM₃_nn, ?_, hpush_all, ?_, ?_⟩
  · intro s t x
    refine ⟨?_,
      hθ_c.continuous.snd.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)),
      hθ_c.continuous.snd.comp (continuous_id.prodMk continuous_const)⟩
    change (θ (0, (t, x))).2 = x
    rw [hθ_zero]
  · intro s t x
    have hcont : Continuous (fun r => m_c (t + r, Φ r t x)) :=
      hm_c.continuous.comp ((continuous_const.add continuous_id).prodMk
        (hθ_c.continuous.snd.comp (continuous_id.prodMk continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hΦ_deriv t x r) (hcont.intervalIntegrable 0 s)
    have h0 : Φ 0 t x = x := by change (θ (0, (t, x))).2 = x; rw [hθ_zero]
    calc
      ‖Φ s t x - x‖ = ‖Φ s t x - Φ 0 t x‖ := by rw [h0]
      _ = ‖∫ r in (0 : ℝ)..s, m_c (t + r, Φ r t x)‖ := by rw [hftc]
      _ ≤ M₁ * |s| := by
        simpa [sub_zero, Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
            fun r _ => hM₁ (t + r, Φ r t x)
  · intro s t x
    let γ : ℝ → V := fun r => Φ r t x
    let v : ℝ → V := fun r => m_c (t + r, γ r)
    let a : ℝ → V := fun r => a_c (t + r, γ r)
    have hγ0 : γ 0 = x := by change (θ (0, (t, x))).2 = x; rw [hθ_zero]
    have hv_cont : Continuous v := hm_c.continuous.comp
      ((continuous_const.add continuous_id).prodMk
        (hθ_c.continuous.snd.comp (continuous_id.prodMk continuous_const)))
    have ha_cont : Continuous a := ha_c.continuous.comp
      ((continuous_const.add continuous_id).prodMk
        (hθ_c.continuous.snd.comp (continuous_id.prodMk continuous_const)))
    have hv_deriv : ∀ r, HasDerivAt v (a r) r := by
      intro r
      have hpair : HasDerivAt (fun u => (t + u, γ u)) (1, v r) r := by
        simpa using ((hasDerivAt_id r).const_add t).prodMk (hΦ_deriv t x r)
      exact (hm_c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hpair
    have ha_deriv : ∀ r, HasDerivAt a (fderiv ℝ a_c (t + r, γ r) (1, v r)) r := by
      intro r
      have hpair : HasDerivAt (fun u => (t + u, γ u)) (1, v r) r := by
        simpa using ((hasDerivAt_id r).const_add t).prodMk (hΦ_deriv t x r)
      exact (ha_c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hpair
    have ha_cont' : Continuous (fun r => fderiv ℝ a_c (t + r, γ r) (1, v r)) :=
      ((ha_c.continuous_fderiv (by simp)).comp
        ((continuous_const.add continuous_id).prodMk
          (hθ_c.continuous.snd.comp (continuous_id.prodMk continuous_const)))).clm_apply
        (continuous_const.prodMk hv_cont)
    have ha_lip : ∀ r : ℝ, ‖a r - a 0‖ ≤ M₃ * |r| := by
      intro r
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => ha_deriv u) (ha_cont'.intervalIntegrable 0 r)
      rw [← hftc]
      simpa [sub_zero, Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
          fun u _ => by dsimp only [v]; exact hM₃ (t + u, γ u)
    have hv_bd : ∀ r : ℝ, ‖v r - (v 0 + r • a 0)‖ ≤ M₃ * |r| ^ 2 := by
      intro r
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hv_deriv u) (ha_cont.intervalIntegrable 0 r)
      have hconst : (∫ u in (0 : ℝ)..r, a 0) = r • a 0 := by simp
      have hdiff : v r - (v 0 + r • a 0) = ∫ u in (0 : ℝ)..r, (a u - a 0) := by
        rw [intervalIntegral.integral_sub (ha_cont.intervalIntegrable 0 r) intervalIntegrable_const,
          hftc, hconst]
        abel
      rw [hdiff]
      have hle : ∀ u ∈ Ι (0 : ℝ) r, ‖a u - a 0‖ ≤ M₃ * |r| := by
        intro u hu
        have hu_abs : |u| ≤ |r| := by
          rcases le_or_gt 0 r with hr | hr
          · rw [uIoc_of_le hr] at hu
            rw [abs_of_pos hu.1, abs_of_nonneg hr]
            exact hu.2
          · rw [uIoc_of_ge hr.le] at hu
            rw [abs_of_nonpos hu.2, abs_of_neg hr]
            linarith [hu.1]
        exact (ha_lip u).trans (mul_le_mul_of_nonneg_left hu_abs hM₃_nn)
      calc
        ‖∫ u in (0 : ℝ)..r, (a u - a 0)‖ ≤ (M₃ * |r|) * |r - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = M₃ * |r| ^ 2 := by rw [sub_zero, sq]; ring
    have hftc_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hΦ_deriv t x r) (hv_cont.intervalIntegrable 0 s)
    have hftc_γ' : (∫ r in (0 : ℝ)..s, v r) = γ s - x := by
      simpa only [γ, v, hγ0] using hftc_γ
    have hci : IntervalIntegrable (fun r : ℝ => r • a 0) volume 0 s :=
      (continuous_id.smul continuous_const).intervalIntegrable 0 s
    have hci2 : IntervalIntegrable (fun r : ℝ => v 0 + r • a 0) volume 0 s :=
      (continuous_const.add (continuous_id.smul continuous_const)).intervalIntegrable 0 s
    have hpoly : (∫ r in (0 : ℝ)..s, (v 0 + r • a 0)) = s • v 0 + (s ^ 2 / 2) • a 0 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hci]
      have h1 : (∫ _ in (0 : ℝ)..s, v 0) = s • v 0 := by simp
      have h2 : (∫ r in (0 : ℝ)..s, r • a 0) = (s ^ 2 / 2) • a 0 := by
        rw [intervalIntegral.integral_smul_const, integral_id]
        simp
      rw [h1, h2]
    have hdiff_γ : γ s - (x + s • v 0 + (s ^ 2 / 2) • a 0) =
        ∫ r in (0 : ℝ)..s, (v r - (v 0 + r • a 0)) := by
      rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable 0 s) hci2, hftc_γ', hpoly]
      abel
    have hv0 : v 0 = m_c (t, x) := by simp [v, hγ0]
    have ha0 : a 0 = fderiv ℝ m_c (t, x) (1, m_c (t, x)) := by simp [a, a_c, hγ0]
    rw [show Φ s t x = γ s from rfl, ← ha0, ← hv0, hdiff_γ]
    have hle : ∀ r ∈ Ι (0 : ℝ) s, ‖v r - (v 0 + r • a 0)‖ ≤ M₃ * |s| ^ 2 := by
      intro r hr
      have hr_abs : |r| ≤ |s| := by
        rcases le_or_gt 0 s with hs | hs
        · rw [uIoc_of_le hs] at hr
          rw [abs_of_pos hr.1, abs_of_nonneg hs]
          exact hr.2
        · rw [uIoc_of_ge hs.le] at hr
          rw [abs_of_nonpos hr.2, abs_of_neg hs]
          linarith [hr.1]
      exact (hv_bd r).trans (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [abs_nonneg r, abs_nonneg s]) hr_abs) hM₃_nn)
    calc
      ‖∫ r in (0 : ℝ)..s, (v r - (v 0 + r • a 0))‖ ≤ (M₃ * |s| ^ 2) * |s - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = M₃ * |s| ^ 3 := by rw [sub_zero, pow_succ]; ring

end FlowTaylor

section ContinuityAndBarrier

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)

private lemma lintegral_enorm_sq_optimal_eq {μ σ : ProbabilityMeasure V}
    (hμ2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure V)) < ⊤)
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {S : V → V} (hS : Measurable S)
    (_hpush : (μ : Measure V).map S = σ)
    (hopt : (∫⁻ x : V, edist x (S x) ^ (2 : ℝ) ∂(μ : Measure V)) = transportCost 2 μ σ) :
    transportCost 2 μ σ < ⊤ ∧
      Integrable (fun x : V => ‖x - S x‖ ^ 2) (μ : Measure V) ∧
      (∫ x : V, ‖x - S x‖ ^ 2 ∂(μ : Measure V)) = (transportCost 2 μ σ).toReal := by
  have hfin : transportCost 2 μ σ < ⊤ := by
    have hprod := transportCost_le_of_isCoupling (p := 2) (isCoupling_prod μ σ)
    refine hprod.trans_lt ?_
    have hle : (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) ≤
        (∫⁻ z : V × V, ((2 : ℝ≥0∞) ^ (2 : ℝ)) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ))
          ∂((μ : Measure V).prod σ)) := by
      refine lintegral_mono fun z => ?_
      have hed : edist z.1 z.2 ≤ ‖z.1‖ₑ + ‖z.2‖ₑ := by
        rw [eDist_eq_eNorm_sub]
        exact eNorm_sub_le
      have hpow : (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
        calc
          (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤ ((2 : ℝ≥0∞) * max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) := by
            gcongr
            calc ‖z.1‖ₑ + ‖z.2‖ₑ ≤ max ‖z.1‖ₑ ‖z.2‖ₑ + max ‖z.1‖ₑ ‖z.2‖ₑ :=
                add_le_add (le_max_left _ _) (le_max_right _ _)
              _ = 2 * max ‖z.1‖ₑ ‖z.2‖ₑ := (two_mul _).symm
          _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * (max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
              gcongr
              rcases le_total ‖z.1‖ₑ ‖z.2‖ₑ with h | h
              · simp [max_eq_right h]
              · simp [max_eq_left h]
      exact (ENNReal.rpow_le_rpow hed (by positivity)).trans hpow
    refine hle.trans_lt ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    have h1 : (∫⁻ z : V × V, ‖z.1‖ₑ ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) =
        ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure V) := by
      rw [lintegral_prod _ (measurable_fst.eNorm.pow_const _).aemeasurable]
      simp
    have h2 : (∫⁻ z : V × V, ‖z.2‖ₑ ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) =
        ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V) := by
      rw [lintegral_prod _ (measurable_snd.eNorm.pow_const _).aemeasurable]
      simp
    rw [h1, h2]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hμ2, hσ2⟩)
  have heq_ofReal : (fun x : V => edist x (S x) ^ (2 : ℝ)) =
      fun x => ENNReal.ofReal (‖x - S x‖ ^ 2) := by
    funext x
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hm_sq : Measurable (fun x : V => ‖x - S x‖ ^ 2) :=
    ((measurable_id.sub hS).norm).pow_const 2
  have hfin_sq : HasFiniteIntegral (fun x : V => ‖x - S x‖ ^ 2) (μ : Measure V) := by
    change (∫⁻ x : V, ‖‖x - S x‖ ^ 2‖ₑ ∂(μ : Measure V)) < ⊤
    have heq' : (fun x : V => ‖‖x - S x‖ ^ 2‖ₑ) = fun x => edist x (S x) ^ (2 : ℝ) := by
      funext x
      have hx := congrFun heq_ofReal x
      simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hx.symm
    rw [heq', hopt]
    exact hfin
  have hint_sq : Integrable (fun x : V => ‖x - S x‖ ^ 2) (μ : Measure V) :=
    ⟨hm_sq.aestronglyMeasurable, hfin_sq⟩
  refine ⟨hfin, hint_sq, ?_⟩
  rw [← hopt, heq_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint_sq
    (Eventually.of_forall fun _ => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private lemma continuous_transport_pairing {T : ℝ} (_hT : 0 ≤ T)
    (μ : C(Icc 0 T, ProbabilityMeasure V))
    (hμ2 : ∀ t, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure V)) < ⊤)
    (hμ_ac : ∀ t, (μ t : Measure V) ≪ volume)
    {σ : ProbabilityMeasure V} (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {Φ : ℝ → ℝ → V → V} {M₁ : ℝ} (_hM₁ : 0 ≤ M₁)
    (hΦ_cont : ∀ s t, Continuous (Φ s t))
    (hΦ_push : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩)
    (hΦ_bd : ∀ s t : ℝ, ∀ x : V, ‖Φ s t x - x‖ ≤ M₁ * |s|)
    {b : ℝ × V → V} (hb : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (T_opt : Icc 0 T → V → V) (hT_meas : ∀ t, Measurable (T_opt t))
    (hT_push : ∀ t, (μ t : Measure V).map (T_opt t) = σ)
    (hT_opt : ∀ t, (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ t : Measure V)) =
      transportCost 2 (μ t) σ) :
    Continuous (fun t : Icc 0 T => ∫ x : V, ⟪b (t.1, x), x - T_opt t x⟫ ∂(μ t : Measure V)) := by
  obtain ⟨Lb, hLb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hb_supp hb (by simp)
  obtain ⟨Mb, hMb⟩ : ∃ C : ℝ, ∀ z : ℝ × V, ‖b z‖ ≤ C :=
    hb.continuous.bounded_above_of_compact_support hb_supp
  let ν : Icc 0 T → ProbabilityMeasure P := fun t =>
    (μ t).map (fun x => WithLp.toLp 2 (x, b (t.1, x)))
  have hν_map_fst : ∀ t : Icc 0 T, (ν t).map (fun z : P => z.fst) = μ t := by
    intro t
    apply ProbabilityMeasure.toMeasure_injective
    have hm_pair : Measurable (fun x : V => WithLp.toLp 2 (x, b (t.1, x))) :=
      (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    dsimp [ν]
    rw [Measure.map_map (by fun_prop) hm_pair]
    simp [Function.comp_def]
  have hν2 : ∀ t : Icc 0 T, (∫⁻ z : P, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P)) < ⊤ := by
    intro t
    have hm_bt : Measurable (fun x : V => b (t.1, x)) :=
      (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    dsimp [ν]
    rw [lintegral_two_moment_graph_map (μ t : Measure V) hm_bt]
    refine ENNReal.add_lt_top.mpr ⟨hμ2 t, ?_⟩
    rw [lintegral_map (by fun_prop : Measurable fun y : V => ‖y‖ₑ ^ (2 : ℝ)) hm_bt]
    calc
      (∫⁻ x : V, ‖b (t.1, x)‖ₑ ^ (2 : ℝ) ∂(μ t : Measure V))
        ≤ ∫⁻ _ : V, ENNReal.ofReal (Mb ^ 2) ∂(μ t : Measure V) := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq'
            (by linarith [norm_nonneg (b (t.1, x)), hMb (t.1, x)]) (hMb (t.1, x)))
      _ = ENNReal.ofReal (Mb ^ 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hν_tend : ∀ t : Icc 0 T, Tendsto (fun s : Icc 0 T => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0) := by
    intro t
    let C : ℝ := M₁ ^ 2 + (Lb : ℝ) ^ 2 * (1 + M₁) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    have hw_bd : ∀ s : Icc 0 T, wasserstein 2 (ν s) (ν t) ≤
        ENNReal.ofReal (Real.sqrt C * |s.1 - t.1|) := by
      intro s
      let S_st : V → V := Φ (s.1 - t.1) t.1
      have hS_st_meas : Measurable S_st := (hΦ_cont (s.1 - t.1) t.1).measurable
      have hts : t.1 + (s.1 - t.1) ∈ Icc 0 T := by simpa only [add_sub_cancel] using s.2
      have hpush_st : (μ t).map S_st = μ s := by
        simpa only [S_st, add_sub_cancel] using hΦ_push t.1 (s.1 - t.1) t.2 hts
      let f₁ : V → P := fun x => WithLp.toLp 2 (S_st x, b (s.1, S_st x))
      let f₂ : V → P := fun x => WithLp.toLp 2 (x, b (t.1, x))
      have hf₁ : Measurable f₁ := (WithLp.measurable_toLp 2 (V × V)).comp
        (hS_st_meas.prodMk ((hb.continuous.comp
          (continuous_const.prodMk (hΦ_cont _ _))).measurable))
      have hf₂ : Measurable f₂ := (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      let π : ProbabilityMeasure (P × P) := (μ t).map (fun x => (f₁ x, f₂ x))
      have hπ_cpl : IsCoupling (ν s) (ν t) π := by
        constructor
        · have hm_gs : Measurable (fun y : V => WithLp.toLp 2 (y, b (s.1, y))) :=
            (WithLp.measurable_toLp 2 (V × V)).comp
              (measurable_id.prodMk
                (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
          change (ν s : Measure P) = ((μ t : Measure V).map (fun x => (f₁ x, f₂ x))).map Prod.fst
          rw [Measure.map_map measurable_fst (hf₁.prodMk hf₂)]
          dsimp [ν]
          rw [← hpush_st, ProbabilityMeasure.toMeasure_map, Measure.map_map hm_gs hS_st_meas]
          rfl
        · change (ν t : Measure P) = ((μ t : Measure V).map (fun x => (f₁ x, f₂ x))).map Prod.snd
          rw [Measure.map_map measurable_snd (hf₁.prodMk hf₂)]
          rfl
      refine (wasserstein_le_of_isCoupling (by positivity : (0 : ℝ) ≤ 2) hπ_cpl).trans ?_
      rw [ProbabilityMeasure.toMeasure_map,
        lintegral_map (measurable_edist.pow_const (2 : ℝ)) (hf₁.prodMk hf₂)]
      have hpoint : ∀ x : V, edist (f₁ x) (f₂ x) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (s.1 - t.1) ^ 2) := by
        intro x
        rw [eDist_eq_eNorm_sub, eNorm_two_withLp_prod]
        have h1 : ‖S_st x - x‖ ≤ M₁ * |s.1 - t.1| := hΦ_bd (s.1 - t.1) t.1 x
        have h2 : ‖b (s.1, S_st x) - b (t.1, x)‖ ≤ (Lb : ℝ) * (1 + M₁) * |s.1 - t.1| := by
          have hl := hLb.dist_le_mul (s.1, S_st x) (t.1, x)
          rw [dist_eq_norm] at hl
          have hd : dist (s.1, S_st x) (t.1, x) ≤ (1 + M₁) * |s.1 - t.1| := by
            rw [Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm]
            exact ⟨le_mul_of_one_le_left (abs_nonneg _) (by linarith),
              h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
          exact hl.trans ((mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg Lb)).trans_eq (by ring))
        have hsq_sum : ‖S_st x - x‖ ^ 2 + ‖b (s.1, S_st x) - b (t.1, x)‖ ^ 2 ≤
            C * (s.1 - t.1) ^ 2 := by
          have hs1 : ‖S_st x - x‖ ^ 2 ≤ M₁ ^ 2 * (s.1 - t.1) ^ 2 := by
            simpa [mul_pow, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (S_st x - x), abs_nonneg (s.1 - t.1)]) h1
          have hs2 : ‖b (s.1, S_st x) - b (t.1, x)‖ ^ 2 ≤ (Lb : ℝ) ^ 2 * (1 + M₁) ^ 2 * (s.1 - t.1) ^ 2 := by
            simpa [mul_pow, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (b (s.1, S_st x) - b (t.1, x)), abs_nonneg (s.1 - t.1)]) h2
          calc
            ‖S_st x - x‖ ^ 2 + ‖b (s.1, S_st x) - b (t.1, x)‖ ^ 2
              ≤ M₁ ^ 2 * (s.1 - t.1) ^ 2 + (Lb : ℝ) ^ 2 * (1 + M₁) ^ 2 * (s.1 - t.1) ^ 2 :=
                add_le_add hs1 hs2
            _ = C * (s.1 - t.1) ^ 2 := by dsimp [C]; ring
        have he1 : ‖(f₁ x - f₂ x).fst‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖S_st x - x‖ ^ 2) := by
          change ‖S_st x - x‖ₑ ^ (2 : ℝ) = _
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        have he2 : ‖(f₁ x - f₂ x).snd‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖b (s.1, S_st x) - b (t.1, x)‖ ^ 2) := by
          change ‖b (s.1, S_st x) - b (t.1, x)‖ₑ ^ (2 : ℝ) = _
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [he1, he2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hsq_sum
      have hconst_int : (∫⁻ _ : V, ENNReal.ofReal (C * (s.1 - t.1) ^ 2) ∂(μ t : Measure V)) =
          ENNReal.ofReal (C * (s.1 - t.1) ^ 2) := by simp
      refine (ENNReal.rpow_le_rpow ((lintegral_mono hpoint).trans_eq hconst_int) (by positivity)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_nn (sq_nonneg _)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hC_nn, Real.sqrt_sq_eq_abs])
    have hzero : Tendsto (fun s : Icc 0 T => ENNReal.ofReal (Real.sqrt C * |s.1 - t.1|)) (𝓝 t) (𝓝 0) := by
      have h1 : Tendsto (fun s : Icc 0 T => Real.sqrt C * |s.1 - t.1|) (𝓝 t) (𝓝 0) := by
        have hcont : Continuous (fun s : Icc 0 T => Real.sqrt C * |s.1 - t.1|) :=
          continuous_const.mul (continuous_subtype_val.sub continuous_const).abs
        simpa only [sub_self, abs_zero, mul_zero] using hcont.tendsto t
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => bot_le) hw_bd
  rw [continuous_iff_seqContinuous]
  intro t_n t ht_lim
  obtain ⟨_, _, _, _, _, _, hstab⟩ := (SpaceTimeHWI.Paper.transport_stability σ hσ2).1
    (fun n => ν (t_n n)) (ν t) (fun n => hν2 (t_n n)) (hν2 t)
    (fun n => by rw [hν_map_fst]; exact hμ_ac (t_n n)) (by rw [hν_map_fst]; exact hμ_ac t)
    ((hν_tend t).comp ht_lim)
  obtain ⟨_, _, _, hfin⟩ := hstab (fun n => T_opt (t_n n)) (T_opt t)
    (fun n => hT_meas (t_n n)) (hT_meas t)
    (fun n => ⟨by rw [hν_map_fst]; exact hT_push (t_n n), by rw [hν_map_fst]; exact hT_opt (t_n n)⟩)
    ⟨by rw [hν_map_fst]; exact hT_push t, by rw [hν_map_fst]; exact hT_opt t⟩
  have hint_rew : ∀ r : Icc 0 T,
      (∫ z : P, inner ℝ z.snd (z.fst - T_opt r z.fst) ∂(ν r : Measure P)) =
        ∫ x : V, ⟪b (r.1, x), x - T_opt r x⟫ ∂(μ r : Measure V) := by
    intro r
    dsimp [ν]
    have hm_pair : Measurable (fun x : V => WithLp.toLp 2 (x, b (r.1, x))) :=
      (WithLp.measurable_toLp 2 (V × V)).comp
        (measurable_id.prodMk (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    have hm_fn : Measurable (fun z : P => inner ℝ z.snd (z.fst - T_opt r z.fst)) :=
      continuous_inner.measurable.comp
        ((by fun_prop : Measurable fun z : P => z.snd).prodMk
          ((by fun_prop : Measurable fun z : P => z.fst).sub
            ((hT_meas r).comp (by fun_prop : Measurable fun z : P => z.fst))))
    rw [integral_map hm_pair.aemeasurable hm_fn.aestronglyMeasurable]
    simp
  simpa only [Function.comp_def, hint_rew] using hfin

private lemma continuous_norm_sq_pushforward {T : ℝ} (_hT : 0 ≤ T)
    (μ : C(Icc 0 T, ProbabilityMeasure V))
    {Φ : ℝ → ℝ → V → V}
    (hΦ0 : ∀ t x, Φ 0 t x = x)
    (hΦ_cont_x : ∀ s t, Continuous (Φ s t))
    (hΦ_cont_s : ∀ t x, Continuous (fun s => Φ s t x))
    (hΦ_push : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩)
    {m_c : ℝ × V → V} (hm_c : ContDiff ℝ ∞ m_c) (hm_supp : HasCompactSupport m_c) :
    Continuous (fun t : Icc 0 T => ∫ x : V, ‖m_c (t.1, x)‖ ^ 2 ∂(μ t : Measure V)) := by
  obtain ⟨M₁, hM₁⟩ : ∃ C : ℝ, ∀ z : ℝ × V, ‖m_c z‖ ≤ C :=
    hm_c.continuous.bounded_above_of_compact_support hm_supp
  rw [continuous_iff_continuousAt]
  intro t
  have heq : (fun s : Icc 0 T => ∫ x : V, ‖m_c (s.1, x)‖ ^ 2 ∂(μ s : Measure V)) =
      fun s => ∫ x : V, ‖m_c (s.1, Φ (s.1 - t.1) t.1 x)‖ ^ 2 ∂(μ t : Measure V) := by
    funext s
    have hpush : (μ t : Measure V).map (Φ (s.1 - t.1) t.1) = (μ s : Measure V) := by
      have hts : t.1 + (s.1 - t.1) ∈ Icc 0 T := by simpa only [add_sub_cancel] using s.2
      have h := congrArg ProbabilityMeasure.toMeasure (hΦ_push t.1 (s.1 - t.1) t.2 hts)
      rw [ProbabilityMeasure.toMeasure_map] at h
      simpa only [add_sub_cancel] using h
    have hmeas_Φ : Measurable (Φ (s.1 - t.1) t.1) := (hΦ_cont_x _ _).measurable
    have hae_m : AEStronglyMeasurable (fun x : V => ‖m_c (s.1, x)‖ ^ 2) ((μ t : Measure V).map (Φ (s.1 - t.1) t.1)) :=
      ((hm_c.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
    rw [← hpush, integral_map hmeas_Φ.aemeasurable hae_m]
  rw [heq, ContinuousAt]
  have hconv : Tendsto (fun s : Icc 0 T => ∫ x : V, ‖m_c (s.1, Φ (s.1 - t.1) t.1 x)‖ ^ 2 ∂(μ t : Measure V))
      (𝓝 t) (𝓝 (∫ x : V, ‖m_c (t.1, Φ (t.1 - t.1) t.1 x)‖ ^ 2 ∂(μ t : Measure V))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M₁ ^ 2) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun s =>
        ((hm_c.continuous.comp (continuous_const.prodMk (hΦ_cont_x _ _))).norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (m_c (s.1, Φ (s.1 - t.1) t.1 x)), hM₁ (s.1, Φ (s.1 - t.1) t.1 x)])
        (hM₁ _)
    · refine Eventually.of_forall fun x => ?_
      have hcont : Continuous (fun s : Icc 0 T => ‖m_c (s.1, Φ (s.1 - t.1) t.1 x)‖ ^ 2) :=
        ((hm_c.continuous.comp (continuous_subtype_val.prodMk
          ((hΦ_cont_s t.1 x).comp (continuous_subtype_val.sub continuous_const)))).norm).pow 2
      exact hcont.tendsto t
  simpa only [sub_self, hΦ0] using hconv

private lemma continuous_D {T : ℝ} (_hT : 0 ≤ T)
    (μ : C(Icc 0 T, ProbabilityMeasure V))
    (hμ2 : ∀ t, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure V)) < ⊤)
    {σ : ProbabilityMeasure V} (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {Φ : ℝ → ℝ → V → V} {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hΦ_cont_x : ∀ s t, Continuous (Φ s t))
    (hΦ_push : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩)
    (hΦ_bd : ∀ s t : ℝ, ∀ x : V, ‖Φ s t x - x‖ ≤ M₁ * |s|) :
    Continuous (fun t : Icc 0 T => (1 / 2 : ℝ) * (transportCost 2 (μ t) σ).toReal) := by
  have hfin_cost : ∀ t : Icc 0 T, transportCost 2 (μ t) σ < ⊤ := by
    intro t
    have hprod := transportCost_le_of_isCoupling (p := 2) (isCoupling_prod (μ t) σ)
    refine hprod.trans_lt ?_
    have hle : (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂((μ t : Measure V).prod σ)) ≤
        (∫⁻ z : V × V, ((2 : ℝ≥0∞) ^ (2 : ℝ)) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ))
          ∂((μ t : Measure V).prod σ)) := by
      refine lintegral_mono fun z => ?_
      have hed : edist z.1 z.2 ≤ ‖z.1‖ₑ + ‖z.2‖ₑ := by
        rw [eDist_eq_eNorm_sub]
        exact eNorm_sub_le
      refine (ENNReal.rpow_le_rpow hed (by positivity)).trans ?_
      calc
        (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤ ((2 : ℝ≥0∞) * max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) := by
          gcongr
          calc ‖z.1‖ₑ + ‖z.2‖ₑ ≤ max ‖z.1‖ₑ ‖z.2‖ₑ + max ‖z.1‖ₑ ‖z.2‖ₑ :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * max ‖z.1‖ₑ ‖z.2‖ₑ := (two_mul _).symm
        _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * (max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
            gcongr
            rcases le_total ‖z.1‖ₑ ‖z.2‖ₑ with h | h
            · simp [max_eq_right h]
            · simp [max_eq_left h]
    refine hle.trans_lt ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    have h1 : (∫⁻ z : V × V, ‖z.1‖ₑ ^ (2 : ℝ) ∂((μ t : Measure V).prod σ)) =
        ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure V) := by
      rw [lintegral_prod _ (measurable_fst.eNorm.pow_const _).aemeasurable]
      simp
    have h2 : (∫⁻ z : V × V, ‖z.2‖ₑ ^ (2 : ℝ) ∂((μ t : Measure V).prod σ)) =
        ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V) := by
      rw [lintegral_prod _ (measurable_snd.eNorm.pow_const _).aemeasurable]
      simp
    rw [h1, h2]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hμ2 t, hσ2⟩)
  have hw_step : ∀ s t : Icc 0 T, wasserstein 2 (μ s) (μ t) ≤ ENNReal.ofReal (M₁ * |s.1 - t.1|) := by
    intro s t
    let S_st := Φ (s.1 - t.1) t.1
    have hmS : Measurable S_st := (hΦ_cont_x _ _).measurable
    have hts : t.1 + (s.1 - t.1) ∈ Icc 0 T := by simpa only [add_sub_cancel] using s.2
    have hpush_st : (μ t).map S_st = μ s := by
      simpa only [S_st, add_sub_cancel] using hΦ_push t.1 (s.1 - t.1) t.2 hts
    have hm_pair : Measurable (fun x : V => (S_st x, x)) := hmS.prodMk measurable_id
    let π : ProbabilityMeasure (V × V) := (μ t).map (fun x => (S_st x, x))
    have hcpl : IsCoupling (μ s) (μ t) π := by
      constructor
      · change (μ s : Measure V) = ((μ t : Measure V).map (fun x => (S_st x, x))).map Prod.fst
        rw [Measure.map_map measurable_fst hm_pair]
        have h := congrArg ProbabilityMeasure.toMeasure hpush_st
        rw [ProbabilityMeasure.toMeasure_map] at h
        exact h.symm
      · change (μ t : Measure V) = ((μ t : Measure V).map (fun x => (S_st x, x))).map Prod.snd
        rw [Measure.map_map measurable_snd hm_pair]
        simp [Function.comp_def]
    refine (wasserstein_le_of_isCoupling (by positivity : (0 : ℝ) ≤ 2) hcpl).trans ?_
    change (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂(((μ t).map (fun x => (S_st x, x)) : ProbabilityMeasure (V × V)) : Measure (V × V))) ^ (1 / 2 : ℝ) ≤ _
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_edist.pow_const (2 : ℝ)) hm_pair]
    have hpt : ∀ x : V, edist (S_st x) x ^ (2 : ℝ) ≤ ENNReal.ofReal ((M₁ * |s.1 - t.1|) ^ 2) := by
      intro x
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq'
        (by linarith [norm_nonneg (S_st x - x), hΦ_bd (s.1 - t.1) t.1 x])
        (hΦ_bd (s.1 - t.1) t.1 x))
    have hconst_int : (∫⁻ _ : V, ENNReal.ofReal ((M₁ * |s.1 - t.1|) ^ 2) ∂(μ t : Measure V)) =
        ENNReal.ofReal ((M₁ * |s.1 - t.1|) ^ 2) := by simp
    refine (ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans_eq hconst_int) (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (mul_nonneg hM₁_nn (abs_nonneg _))).le)
  have hcont_w : Continuous (fun t : Icc 0 T => (wasserstein 2 (μ t) σ).toReal) := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / (M₁ + 1), by positivity, fun s hs => ?_⟩
    have htri1 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) (μ s) (μ t) σ
    have htri2 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) (μ t) (μ s) σ
    rw [wasserstein_comm (p := 2) (μ t) (μ s)] at htri2
    have hlt_s : wasserstein 2 (μ s) σ < ⊤ := by
      rw [wasserstein]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hfin_cost s).ne
    have hlt_t : wasserstein 2 (μ t) σ < ⊤ := by
      rw [wasserstein]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hfin_cost t).ne
    have hlt_st : wasserstein 2 (μ s) (μ t) ≤ ENNReal.ofReal (M₁ * |s.1 - t.1|) := hw_step s t
    have hto1 : (wasserstein 2 (μ s) σ).toReal ≤
        (wasserstein 2 (μ s) (μ t)).toReal + (wasserstein 2 (μ t) σ).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
        ⟨hlt_st.trans_lt ENNReal.ofReal_lt_top, hlt_t⟩).ne htri1
      rwa [ENNReal.toReal_add (hlt_st.trans_lt ENNReal.ofReal_lt_top).ne hlt_t.ne] at h1
    have hto2 : (wasserstein 2 (μ t) σ).toReal ≤
        (wasserstein 2 (μ s) (μ t)).toReal + (wasserstein 2 (μ s) σ).toReal := by
      have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
        ⟨hlt_st.trans_lt ENNReal.ofReal_lt_top, hlt_s⟩).ne htri2
      rwa [ENNReal.toReal_add (hlt_st.trans_lt ENNReal.ofReal_lt_top).ne hlt_s.ne] at h2
    have hst_real : (wasserstein 2 (μ s) (μ t)).toReal ≤ M₁ * |s.1 - t.1| := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt_st
      rwa [ENNReal.toReal_ofReal (mul_nonneg hM₁_nn (abs_nonneg _))] at h
    have hdist : dist s.1 t.1 < ε / (M₁ + 1) := hs
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_lt] at hdist ⊢
    have hmul : M₁ * |s.1 - t.1| < ε := by
      calc M₁ * |s.1 - t.1| ≤ M₁ * (ε / (M₁ + 1)) := by
            gcongr; exact abs_le.mpr ⟨hdist.1.le, hdist.2.le⟩
        _ < (M₁ + 1) * (ε / (M₁ + 1)) := by
            have hdiv_pos : 0 < ε / (M₁ + 1) := by positivity
            linarith
        _ = ε := by field_simp
    constructor <;> linarith
  have heq : (fun t : Icc 0 T => (1 / 2 : ℝ) * (transportCost 2 (μ t) σ).toReal) =
      fun t => (1 / 2 : ℝ) * ((wasserstein 2 (μ t) σ).toReal) ^ 2 := by
    funext t
    congr 1
    rw [wasserstein, ← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [heq]
  exact continuous_const.mul (hcont_w.pow 2)

private lemma quadratic_cost_upper_barrier {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Icc 0 T, ProbabilityMeasure V))
    (hμ2 : ∀ t, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure V)) < ⊤)
    {σ : ProbabilityMeasure V} (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {Φ : ℝ → ℝ → V → V} {M₁ M₃ : ℝ} (_hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (hΦ_cont : ∀ s t, Continuous (Φ s t))
    (hΦ_push : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (μ ⟨t, ht⟩).map (Φ s t) = μ ⟨t + s, hts⟩)
    {m_c : ℝ × V → V} (hm_c : ContDiff ℝ ∞ m_c) (hm_supp : HasCompactSupport m_c)
    (hΦ_bd : ∀ s t : ℝ, ∀ x : V,
      ‖Φ s t x - (x + s • m_c (t, x) +
        (s ^ 2 / 2) • fderiv ℝ m_c (t, x) (1, m_c (t, x)))‖ ≤ M₃ * |s| ^ 3)
    (hΦ_lip : ∀ s t : ℝ, ∀ x : V, ‖Φ s t x - x‖ ≤ M₁ * |s|)
    (T_opt : Icc 0 T → V → V) (hT_meas : ∀ t, Measurable (T_opt t))
    (hT_push : ∀ t, (μ t : Measure V).map (T_opt t) = σ)
    (hT_opt : ∀ t, (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ t : Measure V)) =
      transportCost 2 (μ t) σ)
    (hD_cont : Continuous (fun t : Icc 0 T => (1 / 2 : ℝ) * (transportCost 2 (μ t) σ).toReal)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      (1 / 2 : ℝ) * (transportCost 2 (μ ⟨t + s, hts⟩) σ).toReal ≤
        (1 / 2 : ℝ) * (transportCost 2 (μ ⟨t, ht⟩) σ).toReal +
        s * (∫ x : V, ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫ ∂(μ ⟨t, ht⟩ : Measure V)) +
        (s ^ 2 / 2) * (∫ x : V, (‖m_c (t, x)‖ ^ 2 +
          ⟪fderiv ℝ m_c (t, x) (1, m_c (t, x)), x - T_opt ⟨t, ht⟩ x⟫) ∂(μ ⟨t, ht⟩ : Measure V)) +
        C₁ * |s| ^ 3 := by
  let a_c : ℝ × V → V := fun z => fderiv ℝ m_c z (1, m_c z)
  obtain ⟨ha_c, ha_supp_fn⟩ := hasFDerivAt_acc_comp hm_c
  obtain ⟨Mm, hMm⟩ : ∃ C : ℝ, ∀ z : ℝ × V, ‖m_c z‖ ≤ C :=
    hm_c.continuous.bounded_above_of_compact_support hm_supp
  obtain ⟨Ma, hMa⟩ : ∃ C : ℝ, ∀ z : ℝ × V, ‖a_c z‖ ≤ C :=
    ha_c.continuous.bounded_above_of_compact_support (ha_supp_fn hm_supp)
  have hMm_nn : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0)
  have hMa_nn : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0)
  obtain ⟨tmax, _, htmax⟩ := (isCompact_univ : IsCompact (univ : Set (Icc 0 T))).exists_isMaxOn
    ⟨⟨0, le_rfl, hT⟩, mem_univ _⟩ hD_cont.continuousOn
  let D_max : ℝ := (1 / 2 : ℝ) * (transportCost 2 (μ tmax) σ).toReal
  let M_disp : ℝ := 1 + 2 * D_max
  have hD_max_nn : 0 ≤ D_max := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hM_disp_nn : 0 ≤ M_disp := by positivity
  let M₂ : ℝ := Ma / 2 + M₃ * T
  have hM₂_nn : 0 ≤ M₂ := by positivity
  let C₁ : ℝ := M₃ * M_disp + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T
  refine ⟨C₁, by positivity, fun t s ht hts => ?_⟩
  let D_fn := fun r : Icc 0 T => (1 / 2 : ℝ) * (transportCost 2 (μ r) σ).toReal
  have hs_le_T : |s| ≤ T := by
    rw [abs_le]
    exact ⟨by linarith [ht.2, hts.1], by linarith [ht.1, hts.2]⟩
  obtain ⟨_, hsq_int, hsq_eq⟩ := lintegral_enorm_sq_optimal_eq
    (hμ2 ⟨t, ht⟩) hσ2 (hT_meas ⟨t, ht⟩) (hT_push ⟨t, ht⟩) (hT_opt ⟨t, ht⟩)
  have hdisp_int : Integrable (fun x : V => ‖x - T_opt ⟨t, ht⟩ x‖) (μ ⟨t, ht⟩ : Measure V) := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
      ((continuous_id.measurable.sub (hT_meas _)).norm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖x - T_opt ⟨t, ht⟩ x‖ ≤ 1 + ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2
    nlinarith [sq_nonneg (‖x - T_opt ⟨t, ht⟩ x‖ - 1), norm_nonneg (x - T_opt ⟨t, ht⟩ x)]
  have hdisp_bd : (∫ x : V, ‖x - T_opt ⟨t, ht⟩ x‖ ∂(μ ⟨t, ht⟩ : Measure V)) ≤ M_disp := by
    calc
      (∫ x : V, ‖x - T_opt ⟨t, ht⟩ x‖ ∂(μ ⟨t, ht⟩ : Measure V))
        ≤ ∫ x : V, (1 + ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2) ∂(μ ⟨t, ht⟩ : Measure V) := by
          refine integral_mono hdisp_int ((integrable_const (1 : ℝ)).add hsq_int) fun x => ?_
          change ‖x - T_opt ⟨t, ht⟩ x‖ ≤ 1 + ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2
          nlinarith [sq_nonneg (‖x - T_opt ⟨t, ht⟩ x‖ - 1), norm_nonneg (x - T_opt ⟨t, ht⟩ x)]
      _ = 1 + (transportCost 2 (μ ⟨t, ht⟩) σ).toReal := by
          rw [integral_add (integrable_const _) hsq_int, integral_const, hsq_eq]
          simp
      _ ≤ 1 + 2 * D_max := by
          have hle_max : (1 / 2 : ℝ) * (transportCost 2 (μ ⟨t, ht⟩) σ).toReal ≤ D_max :=
            htmax (mem_univ (⟨t, ht⟩ : Icc 0 T))
          dsimp only [M_disp, D_max] at *
          linarith
  have hm_pair_ts : Measurable (fun x : V => (Φ s t x, T_opt ⟨t, ht⟩ x)) :=
    (hΦ_cont s t).measurable.prodMk (hT_meas _)
  have hcpl_ts : IsCoupling (μ ⟨t + s, hts⟩) σ
      ((μ ⟨t, ht⟩).map (fun x => (Φ s t x, T_opt ⟨t, ht⟩ x))) := by
    constructor
    · change (μ ⟨t + s, hts⟩ : Measure V) =
        ((μ ⟨t, ht⟩ : Measure V).map (fun x => (Φ s t x, T_opt ⟨t, ht⟩ x))).map Prod.fst
      rw [Measure.map_map measurable_fst hm_pair_ts]
      have h := congrArg ProbabilityMeasure.toMeasure (hΦ_push t s ht hts)
      rw [ProbabilityMeasure.toMeasure_map] at h
      exact h.symm
    · change (σ : Measure V) =
        ((μ ⟨t, ht⟩ : Measure V).map (fun x => (Φ s t x, T_opt ⟨t, ht⟩ x))).map Prod.snd
      rw [Measure.map_map measurable_snd hm_pair_ts]
      exact (hT_push ⟨t, ht⟩).symm
  have hcost_le := transportCost_le_of_isCoupling (p := 2) hcpl_ts
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_edist.pow_const (2 : ℝ)) hm_pair_ts] at hcost_le
  have hint_shift : Integrable (fun x : V => ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2)
      (μ ⟨t, ht⟩ : Measure V) := by
    have hm_sh : Measurable (fun x : V => ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2) :=
      (((hΦ_cont s t).measurable.sub (hT_meas _)).norm).pow_const 2
    refine ((hsq_int.const_mul 2).add (integrable_const (2 * (M₁ * |s|) ^ 2))).mono'
      hm_sh.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ≤ ‖x - T_opt ⟨t, ht⟩ x‖ + M₁ * |s| := by
      have h1 : Φ s t x - T_opt ⟨t, ht⟩ x = (x - T_opt ⟨t, ht⟩ x) + (Φ s t x - x) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hΦ_lip s t x))
    have hsq := sq_le_sq'
      (by linarith [norm_nonneg (Φ s t x - T_opt ⟨t, ht⟩ x), norm_nonneg (x - T_opt ⟨t, ht⟩ x), abs_nonneg s])
      htri
    change ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2 ≤ 2 * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 + 2 * (M₁ * |s|) ^ 2
    nlinarith [sq_nonneg (‖x - T_opt ⟨t, ht⟩ x‖ - M₁ * |s|)]
  have hofReal_le : (transportCost 2 (μ ⟨t + s, hts⟩) σ).toReal ≤
      ∫ x : V, ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2 ∂(μ ⟨t, ht⟩ : Measure V) := by
    have heq_ofReal : (fun x : V => edist (Φ s t x) (T_opt ⟨t, ht⟩ x) ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal (‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2) := by
      funext x
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint_shift
      (Eventually.of_forall fun _ => sq_nonneg _)] at hcost_le
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_le
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at this
  let rem : V → V := fun x =>
    Φ s t x - (x + s • m_c (t, x) + (s ^ 2 / 2) • a_c (t, x))
  have hrem_bd : ∀ x : V, ‖rem x‖ ≤ M₃ * |s| ^ 3 := hΦ_bd s t
  have hrem2_bd : ∀ x : V, ‖Φ s t x - x - s • m_c (t, x)‖ ≤ M₂ * |s| ^ 2 := by
    intro x
    have hid : Φ s t x - x - s • m_c (t, x) = (s ^ 2 / 2) • a_c (t, x) + rem x := by
      simp [rem]; abel
    rw [hid]
    calc
      ‖(s ^ 2 / 2) • a_c (t, x) + rem x‖
        ≤ ‖(s ^ 2 / 2) • a_c (t, x)‖ + ‖rem x‖ := norm_add_le _ _
      _ ≤ (s ^ 2 / 2) * Ma + M₃ * |s| ^ 3 := by
          refine add_le_add ?_ (hrem_bd x)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hMa _) (by positivity)
      _ = (Ma / 2) * |s| ^ 2 + M₃ * |s| * |s| ^ 2 := by
          rw [← sq_abs s]; ring
      _ ≤ (Ma / 2) * |s| ^ 2 + M₃ * T * |s| ^ 2 := by gcongr
      _ = M₂ * |s| ^ 2 := by dsimp [M₂]; ring
  have hpoint_ineq : ∀ x : V,
      (1 / 2 : ℝ) * ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 +
        s * ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫ +
        (s ^ 2 / 2) * (‖m_c (t, x)‖ ^ 2 + ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) +
        (M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T) * |s| ^ 3 := by
    intro x
    let u := x - T_opt ⟨t, ht⟩ x
    let d_x := Φ s t x - x
    let tail := d_x - s • m_c (t, x)
    have hsplit_norm : ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * ⟪u, d_x⟫ + ‖d_x‖ ^ 2 := by
      rw [show Φ s t x - T_opt ⟨t, ht⟩ x = u + d_x by dsimp [u, d_x]; abel, norm_add_sq_real]
    have hinner_d : ⟪u, d_x⟫ =
        s * ⟪m_c (t, x), u⟫ + (s ^ 2 / 2) * ⟪a_c (t, x), u⟫ + ⟪u, rem x⟫ := by
      have hd_eq : d_x = s • m_c (t, x) + (s ^ 2 / 2) • a_c (t, x) + rem x := by
        dsimp [d_x, rem]; abel
      rw [hd_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm u (m_c (t, x)), real_inner_comm u (a_c (t, x))]
    have hnorm_d : ‖d_x‖ ^ 2 =
        s ^ 2 * ‖m_c (t, x)‖ ^ 2 + 2 * ⟪s • m_c (t, x), tail⟫ + ‖tail‖ ^ 2 := by
      have hd_eq : d_x = s • m_c (t, x) + tail := by dsimp [tail]; abel
      rw [hd_eq, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hrem_err : ⟪u, rem x⟫ ≤ ‖u‖ * (M₃ * |s| ^ 3) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hrem_bd x) (norm_nonneg _))
    have hcross_err : ⟪s • m_c (t, x), tail⟫ ≤ (Mm * M₂) * |s| ^ 3 := by
      calc ⟪s • m_c (t, x), tail⟫ ≤ ‖s • m_c (t, x)‖ * ‖tail‖ := real_inner_le_norm _ _
        _ ≤ (|s| * Mm) * (M₂ * |s| ^ 2) := by
            refine mul_le_mul ?_ (hrem2_bd x) (norm_nonneg _) (by positivity)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hMm _) (abs_nonneg _)
        _ = (Mm * M₂) * |s| ^ 3 := by ring
    have htail_sq : ‖tail‖ ^ 2 ≤ (M₂ ^ 2 * T) * |s| ^ 3 := by
      have h1 : ‖tail‖ ^ 2 ≤ (M₂ * |s| ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg tail, hrem2_bd x]) (hrem2_bd x)
      calc ‖tail‖ ^ 2 ≤ (M₂ * |s| ^ 2) ^ 2 := h1
        _ = M₂ ^ 2 * |s| ^ 4 := by ring
        _ = M₂ ^ 2 * |s| * |s| ^ 3 := by ring
        _ ≤ M₂ ^ 2 * T * |s| ^ 3 := by gcongr
    rw [hsplit_norm, hinner_d, hnorm_d]
    linarith
  have hint_m : Integrable (fun x : V => ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)
      (μ ⟨t, ht⟩ : Measure V) := by
    have hm_in : Measurable (fun x : V => ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) :=
      continuous_inner.measurable.comp
        ((hm_c.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
          (measurable_id.sub (hT_meas _)))
    refine (hdisp_int.const_mul Mm).mono' hm_in.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMm _) (norm_nonneg _))
  have hint_a : Integrable (fun x : V => ‖m_c (t, x)‖ ^ 2 +
      ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) (μ ⟨t, ht⟩ : Measure V) := by
    have hm1 : Integrable (fun x : V => ‖m_c (t, x)‖ ^ 2) (μ ⟨t, ht⟩ : Measure V) :=
      ((integrable_const (Mm ^ 2)).mono'
        ((hm_c.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [norm_nonneg (m_c (t, x)), hMm (t, x)]) (hMm _)))
    have hm2 : Integrable (fun x : V => ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)
        (μ ⟨t, ht⟩ : Measure V) := by
      have hm_in : Measurable (fun x : V => ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) :=
        continuous_inner.measurable.comp
          ((ha_c.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
            (measurable_id.sub (hT_meas _)))
      refine (hdisp_int.const_mul Ma).mono' hm_in.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMa _) (norm_nonneg _))
    exact hm1.add hm2
  have hint_err : Integrable (fun x : V =>
      (M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T) * |s| ^ 3)
      (μ ⟨t, ht⟩ : Measure V) :=
    (((hdisp_int.const_mul M₃).add (integrable_const _)).add (integrable_const _)).mul_const _
  have hint_12 : Integrable (fun x : V =>
      (1 / 2 : ℝ) * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 + s * ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)
      (μ ⟨t, ht⟩ : Measure V) :=
    (hsq_int.const_mul (1 / 2 : ℝ)).add (hint_m.const_mul s)
  have hint_123 : Integrable (fun x : V =>
      ((1 / 2 : ℝ) * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 + s * ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) +
      (s ^ 2 / 2) * (‖m_c (t, x)‖ ^ 2 + ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫))
      (μ ⟨t, ht⟩ : Measure V) :=
    hint_12.add (hint_a.const_mul (s ^ 2 / 2))
  have hint_rhs : Integrable (fun x : V =>
      (((1 / 2 : ℝ) * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 + s * ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) +
      (s ^ 2 / 2) * (‖m_c (t, x)‖ ^ 2 + ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)) +
      (M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T) * |s| ^ 3)
      (μ ⟨t, ht⟩ : Measure V) :=
    hint_123.add hint_err
  have hint_mono := integral_mono (hint_shift.const_mul (1 / 2 : ℝ)) hint_rhs (by
    intro x
    simpa only [add_assoc] using hpoint_ineq x)
  have hLHS_mul : (1 / 2 : ℝ) * (transportCost 2 (μ ⟨t + s, hts⟩) σ).toReal ≤
      ∫ x : V, (1 / 2 : ℝ) * ‖Φ s t x - T_opt ⟨t, ht⟩ x‖ ^ 2 ∂(μ ⟨t, ht⟩ : Measure V) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hofReal_le (by positivity)
  have hRHS_eq :
      (∫ x : V, (((1 / 2 : ℝ) * ‖x - T_opt ⟨t, ht⟩ x‖ ^ 2 +
        s * ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫) +
        (s ^ 2 / 2) * (‖m_c (t, x)‖ ^ 2 + ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)) +
        (M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T) * |s| ^ 3
        ∂(μ ⟨t, ht⟩ : Measure V)) ≤
      (1 / 2 : ℝ) * (transportCost 2 (μ ⟨t, ht⟩) σ).toReal +
      s * (∫ x : V, ⟪m_c (t, x), x - T_opt ⟨t, ht⟩ x⟫ ∂(μ ⟨t, ht⟩ : Measure V)) +
      (s ^ 2 / 2) * (∫ x : V, (‖m_c (t, x)‖ ^ 2 + ⟪a_c (t, x), x - T_opt ⟨t, ht⟩ x⟫)
        ∂(μ ⟨t, ht⟩ : Measure V)) +
      C₁ * |s| ^ 3 := by
    rw [integral_add hint_123 hint_err, integral_add hint_12 (hint_a.const_mul _),
      integral_add (hsq_int.const_mul _) (hint_m.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hsq_eq,
      integral_mul_const]
    have herr_le : (∫ x : V, (M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂ + (1 / 2 : ℝ) * M₂ ^ 2 * T)
        ∂(μ ⟨t, ht⟩ : Measure V)) * |s| ^ 3 ≤ C₁ * |s| ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg s) 3)
      have h_e1 : Integrable (fun x : V => M₃ * ‖x - T_opt ⟨t, ht⟩ x‖ + Mm * M₂)
          (μ ⟨t, ht⟩ : Measure V) := (hdisp_int.const_mul M₃).add (integrable_const _)
      rw [integral_add h_e1 (integrable_const _),
        integral_add (hdisp_int.const_mul M₃) (integrable_const _),
        integral_const_mul, integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      dsimp [C₁]
      nlinarith
    linarith
  exact hLHS_mul.trans (hint_mono.trans hRHS_eq)

end ContinuityAndBarrier

section AccelerationTheorem

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma tendsto_integral_second_diff_smooth {T : ℝ} (_hT : 0 < T)
    (D_ext : ℝ → ℝ) (hD_cont : Continuous D_ext)
    {η : ℝ → ℝ} (hη_c : ContDiff ℝ 2 η) (hη_supp : HasCompactSupport η)
    {a b δ : ℝ} (_ha : 0 < a) (hab : a ≤ b) (_hb : b < T) (hδ : 0 < δ)
    (haδ : 0 < a - δ) (hbδ : b + δ < T)
    (hη_tsupp : tsupport η ⊆ Ioo a b) :
    Tendsto (fun n : ℕ =>
      let h := min (δ / 2) (1 / (n + 1 : ℝ))
      ∫ t : ℝ, D_ext t * ((η (t - h) - 2 * η t + η (t + h)) / h ^ 2))
      atTop (𝓝 (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t)) := by
  let η' : ℝ → ℝ := deriv η
  let η'' : ℝ → ℝ := deriv η'
  have hη_diff : Differentiable ℝ η := hη_c.differentiable (by simp)
  have hη'_c : ContDiff ℝ 1 η' := by
    change ContDiff ℝ 1 (fun x : ℝ => fderiv ℝ η x 1)
    exact (hη_c.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hη'_diff : Differentiable ℝ η' := hη'_c.differentiable (by simp)
  have hη''_cont : Continuous η'' := by
    change Continuous (fun x : ℝ => fderiv ℝ η' x 1)
    exact ((hη'_c.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hη''_supp_sub : tsupport η'' ⊆ tsupport η := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport η)
    by_contra hmem
    have hη'0 : η' =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      have hev : ∀ᶠ y in 𝓝 x, η =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hmem] with y hy
        exact notMem_tsupport_iff_eventuallyEq.mp hy
      refine hev.mono fun y hy => ?_
      change deriv η y = 0
      rw [hy.deriv_eq]
      change deriv (fun _ : ℝ => (0 : ℝ)) y = 0
      rw [deriv_const']
    have hη''0 : η'' x = 0 := by
      change deriv η' x = 0
      rw [hη'0.deriv_eq]
      change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
      rw [deriv_const']
    exact hx hη''0
  have hη''_supp : HasCompactSupport η'' :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact
      (subset_tsupport _ |>.trans hη''_supp_sub)
  obtain ⟨M'', hM''⟩ : ∃ C : ℝ, ∀ x : ℝ, ‖η'' x‖ ≤ C :=
    hη''_cont.bounded_above_of_compact_support hη''_supp
  have hM''_nn : 0 ≤ M'' := (norm_nonneg _).trans (hM'' 0)
  have hdiff2_eq : ∀ t h : ℝ, 0 < h →
      η (t - h) - 2 * η t + η (t + h) =
        ∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), η'' v := by
    intro t h hh
    let F : ℝ → ℝ := fun u => η (t + u) + η (t - u) - 2 * η t
    have hF_deriv : ∀ u : ℝ, HasDerivAt F (η' (t + u) - η' (t - u)) u := by
      intro u
      have hd1 : HasDerivAt (fun r => η (t + r)) (η' (t + u)) u := by
        have h := (hη_diff (t + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add t)
        simpa only [Function.comp_def, smul_eq_mul, mul_one] using h
      have hd2 : HasDerivAt (fun r => η (t - r)) (η' (t - u) * (-1)) u := by
        have h := (hη_diff (t - u)).hasDerivAt.comp u ((hasDerivAt_const u t).sub (hasDerivAt_id u))
        simpa only [Function.comp_def, zero_sub, smul_eq_mul] using h
      have hd := (hd1.add hd2).sub_const (2 * η t)
      convert hd using 1
      ring
    have hF_cont : Continuous (fun u => η' (t + u) - η' (t - u)) :=
      (hη'_c.continuous.comp (continuous_const.add continuous_id)).sub
        (hη'_c.continuous.comp (continuous_const.sub continuous_id))
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hF_deriv u) (hF_cont.intervalIntegrable 0 h)
    calc
      η (t - h) - 2 * η t + η (t + h) = F h - F 0 := by simp only [F, add_zero, sub_zero]; ring
      _ = ∫ u in (0 : ℝ)..h, (η' (t + u) - η' (t - u)) := hftc1.symm
      _ = ∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), η'' v := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v _ => (hη'_diff v).hasDerivAt) (hη''_cont.intervalIntegrable (t - u) (t + u))).symm
  have hdiff2_bd : ∀ t h : ℝ, 0 < h →
      ‖(η (t - h) - 2 * η t + η (t + h)) / h ^ 2‖ ≤ M'' := by
    intro t h hh
    rw [hdiff2_eq t h hh, norm_div, Real.norm_of_nonneg (sq_nonneg h)]
    have hinner_bd : ∀ u ∈ Icc (0 : ℝ) h,
        ‖∫ v in (t - u)..(t + u), η'' v‖ ≤ 2 * M'' * u := by
      intro u hu
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - u) (b := t + u)
        (f := η'') (C := M'') fun v _ => hM'' v
      have hsub : |(t + u) - (t - u)| = 2 * u := by
        rw [show (t + u) - (t - u) = 2 * u by ring, abs_of_nonneg (by linarith [hu.1])]
      rw [hsub] at h1
      linarith
    have houter : ‖∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), η'' v‖ ≤ M'' * h ^ 2 := by
      have hint_in : IntervalIntegrable (fun u => ∫ v in (t - u)..(t + u), η'' v) volume 0 h := by
        have hcont_in : Continuous (fun u => η' (t + u) - η' (t - u)) :=
          (hη'_c.continuous.comp (continuous_const.add continuous_id)).sub
            (hη'_c.continuous.comp (continuous_const.sub continuous_id))
        have heq_in : (fun u => ∫ v in (t - u)..(t + u), η'' v) =
            fun u => η' (t + u) - η' (t - u) := funext fun u =>
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun v _ => (hη'_diff v).hasDerivAt) (hη''_cont.intervalIntegrable (t - u) (t + u))
        rw [heq_in]
        exact hcont_in.intervalIntegrable 0 h
      have hle_norm : ‖∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), η'' v‖ ≤
          ∫ u in (0 : ℝ)..h, ‖∫ v in (t - u)..(t + u), η'' v‖ :=
        intervalIntegral.norm_integral_le_integral_norm hh.le
      have hint_norm : IntervalIntegrable (fun u => ‖∫ v in (t - u)..(t + u), η'' v‖) volume 0 h :=
        hint_in.norm
      have hmono := intervalIntegral.integral_mono_on hh.le hint_norm
        ((continuous_const.mul continuous_id).intervalIntegrable 0 h) fun u hu => hinner_bd u hu
      have hid_int : (∫ u in (0 : ℝ)..h, 2 * M'' * u) = M'' * h ^ 2 := by
        rw [show (fun u : ℝ => 2 * M'' * u) = fun u => (2 * M'') * u from rfl,
          intervalIntegral.integral_const_mul, integral_id]
        ring
      exact hle_norm.trans (hmono.trans_eq hid_int)
    exact (div_le_div_of_nonneg_right houter (sq_nonneg h)).trans_eq (by
      have hh0 : h ≠ 0 := hh.ne'
      field_simp)
  have hdiff2_tend : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      let h := min (δ / 2) (1 / (n + 1 : ℝ))
      D_ext t * ((η (t - h) - 2 * η t + η (t + h)) / h ^ 2))
      atTop (𝓝 (D_ext t * η'' t)) := by
    intro t
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hη''_cont.continuousAt (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨N, fun n hn => ?_⟩
    let h := min (δ / 2) (1 / (n + 1 : ℝ))
    have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
    have hh_lt_r : h < r :=
      (min_le_right _ _).trans_lt (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN)
    have hdiff_eq : (η (t - h) - 2 * η t + η (t + h)) - h ^ 2 * η'' t =
        ∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), (η'' v - η'' t) := by
      rw [hdiff2_eq t h hh_pos]
      have hid_term : h ^ 2 * η'' t =
          ∫ u in (0 : ℝ)..h, ∫ _ in (t - u)..(t + u), η'' t := by
        have h1 : ∀ u : ℝ, (∫ _ in (t - u)..(t + u), η'' t) = (2 * u) * η'' t := by
          intro u; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [intervalIntegral.integral_congr (fun u _ => h1 u), intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul, integral_id]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        ring
      rw [hid_term]
      have hcont_l : Continuous (fun u => ∫ v in (t - u)..(t + u), η'' v) := by
        have heq : (fun u => ∫ v in (t - u)..(t + u), η'' v) =
            fun u => η' (t + u) - η' (t - u) := funext fun u =>
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun v _ => (hη'_diff v).hasDerivAt) (hη''_cont.intervalIntegrable (t - u) (t + u))
        rw [heq]
        exact (hη'_c.continuous.comp (continuous_const.add continuous_id)).sub
          (hη'_c.continuous.comp (continuous_const.sub continuous_id))
      have hcont_r : Continuous (fun u => ∫ _ in (t - u)..(t + u), η'' t) := by
        have heq : (fun u => ∫ _ in (t - u)..(t + u), η'' t) = fun u => (2 * u) * η'' t := by
          funext u; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [heq]; fun_prop
      rw [← intervalIntegral.integral_sub (hcont_l.intervalIntegrable 0 h) (hcont_r.intervalIntegrable 0 h)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_sub (hη''_cont.intervalIntegrable (t - u) (t + u))
        intervalIntegrable_const]
    have hinner_diff_bd : ∀ u ∈ Icc (0 : ℝ) h,
        ‖∫ v in (t - u)..(t + u), (η'' v - η'' t)‖ ≤ 2 * (ε / 2) * u := by
      intro u hu
      have hle_const : ∀ v ∈ Ι (t - u) (t + u), ‖η'' v - η'' t‖ ≤ ε / 2 := by
        intro v hv
        rw [uIoc_of_le (by linarith [hu.1])] at hv
        have hdist : dist v t < r := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.2]⟩
        exact (hr_ball hdist).le
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle_const
      have hsub : |(t + u) - (t - u)| = 2 * u := by
        rw [show (t + u) - (t - u) = 2 * u by ring, abs_of_nonneg (by linarith [hu.1])]
      rw [hsub] at h1
      linarith
    have houter_diff : ‖(η (t - h) - 2 * η t + η (t + h)) - h ^ 2 * η'' t‖ ≤ (ε / 2) * h ^ 2 := by
      rw [hdiff_eq]
      have hcont_diff : Continuous (fun u => ∫ v in (t - u)..(t + u), (η'' v - η'' t)) := by
        have heq : (fun u => ∫ v in (t - u)..(t + u), (η'' v - η'' t)) =
            fun u => (η' (t + u) - η' (t - u)) - (2 * u) * η'' t := by
          funext u
          rw [intervalIntegral.integral_sub (hη''_cont.intervalIntegrable (t - u) (t + u))
              intervalIntegrable_const,
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun v _ => (hη'_diff v).hasDerivAt) (hη''_cont.intervalIntegrable (t - u) (t + u)),
            intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [heq]
        exact ((hη'_c.continuous.comp (continuous_const.add continuous_id)).sub
          (hη'_c.continuous.comp (continuous_const.sub continuous_id))).sub
          ((continuous_const.mul continuous_id).mul continuous_const)
      have hle_norm : ‖∫ u in (0 : ℝ)..h, ∫ v in (t - u)..(t + u), (η'' v - η'' t)‖ ≤
          ∫ u in (0 : ℝ)..h, ‖∫ v in (t - u)..(t + u), (η'' v - η'' t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hh_pos.le
      have hmono := intervalIntegral.integral_mono_on hh_pos.le
        (hcont_diff.intervalIntegrable (μ := volume) 0 h).norm
        ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 h)
        fun u hu => hinner_diff_bd u hu
      have hid_int : (∫ u in (0 : ℝ)..h, 2 * (ε / 2) * u) = (ε / 2) * h ^ 2 := by
        rw [show (fun u : ℝ => 2 * (ε / 2) * u) = fun u => (2 * (ε / 2)) * u from rfl,
          intervalIntegral.integral_const_mul, integral_id]
        ring
      exact hle_norm.trans (hmono.trans_eq hid_int)
    rw [Real.dist_eq]
    have heq_sub : (η (t - h) - 2 * η t + η (t + h)) / h ^ 2 - η'' t =
        ((η (t - h) - 2 * η t + η (t + h)) - h ^ 2 * η'' t) / h ^ 2 := by
      have hh0 : h ≠ 0 := hh_pos.ne'
      field_simp
    rw [heq_sub, abs_div, abs_of_pos (sq_pos_of_pos hh_pos)]
    change ‖(η (t - h) - 2 * η t + η (t + h)) - h ^ 2 * η'' t‖ / h ^ 2 < ε
    calc
      ‖(η (t - h) - 2 * η t + η (t + h)) - h ^ 2 * η'' t‖ / h ^ 2
        ≤ ((ε / 2) * h ^ 2) / h ^ 2 := div_le_div_of_nonneg_right houter_diff (sq_nonneg h)
      _ = ε / 2 := by have hh0 : h ≠ 0 := hh_pos.ne'; field_simp
      _ < ε := half_lt_self hε
  obtain ⟨tmax, _, htmax⟩ := (isCompact_Icc (a := a - δ) (b := b + δ)).exists_isMaxOn
    ⟨a - δ, left_mem_Icc.mpr (by linarith)⟩ hD_cont.norm.continuousOn
  let K_D : ℝ := ‖D_ext tmax‖
  have hK_D_nn : 0 ≤ K_D := norm_nonneg _
  let bound : ℝ → ℝ := (Icc (a - δ) (b + δ)).indicator (fun _ => K_D * M'')
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hsupp_zero : ∀ t h : ℝ, 0 < h → h ≤ δ / 2 → t ∉ Icc (a - δ) (b + δ) →
      (η (t - h) - 2 * η t + η (t + h)) / h ^ 2 = 0 := by
    intro t h hh hh_le ht
    have hnot_in : ∀ u : ℝ, u ∉ Ioo a b → η u = 0 := by
      intro u hu
      have hnts : u ∉ tsupport η := fun hmem => hu (hη_tsupp hmem)
      exact image_eq_zero_of_notMem_tsupport hnts
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht_lo | ht_hi
    · have h1 : η (t - h) = 0 := hnot_in (t - h) fun hmem => by linarith [hmem.1]
      have h2 : η t = 0 := hnot_in t fun hmem => by linarith [hmem.1]
      have h3 : η (t + h) = 0 := hnot_in (t + h) fun hmem => by linarith [hmem.1, hh_le]
      simp [h1, h2, h3]
    · have h1 : η (t - h) = 0 := hnot_in (t - h) fun hmem => by linarith [hmem.2, hh_le]
      have h2 : η t = 0 := hnot_in t fun hmem => by linarith [hmem.2]
      have h3 : η (t + h) = 0 := hnot_in (t + h) fun hmem => by linarith [hmem.2]
      simp [h1, h2, h3]
  have hdct : Tendsto (fun n : ℕ =>
      ∫ t : ℝ, D_ext t *
        ((η (t - min (δ / 2) (1 / (n + 1 : ℝ))) - 2 * η t +
          η (t + min (δ / 2) (1 / (n + 1 : ℝ)))) /
          (min (δ / 2) (1 / (n + 1 : ℝ))) ^ 2))
      atTop (𝓝 (∫ t : ℝ, D_ext t * η'' t)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_
      (Eventually.of_forall hdiff2_tend)
    · intro n
      have hcont : Continuous (fun t : ℝ => D_ext t *
          ((η (t - min (δ / 2) (1 / (n + 1 : ℝ))) - 2 * η t +
            η (t + min (δ / 2) (1 / (n + 1 : ℝ)))) /
            (min (δ / 2) (1 / (n + 1 : ℝ))) ^ 2)) :=
        hD_cont.mul (((((hη_c.continuous.comp (continuous_id.sub continuous_const)).sub
          (continuous_const.mul hη_c.continuous)).add
          (hη_c.continuous.comp (continuous_id.add continuous_const)))).div_const _)
      exact hcont.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun t => ?_
      let h := min (δ / 2) (1 / (n + 1 : ℝ))
      have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
      have hh_le : h ≤ δ / 2 := min_le_left _ _
      by_cases ht : t ∈ Icc (a - δ) (b + δ)
      · simp only [bound, indicator_of_mem ht]
        rw [norm_mul]
        exact mul_le_mul (htmax ht) (hdiff2_bd t h hh_pos) (norm_nonneg _) hK_D_nn
      · simp only [bound, indicator_of_notMem ht]
        rw [hsupp_zero t h hh_pos hh_le ht, mul_zero, norm_zero]
  have heq_Ioo : (∫ t in Ioo 0 T, D_ext t * η'' t) = ∫ t : ℝ, D_ext t * η'' t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnts : t ∉ tsupport η'' := fun hmem =>
      ht (Ioo_subset_Ioo haδ.le hbδ.le (by
        have := hη_tsupp (hη''_supp_sub hmem)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩))
    simp [image_eq_zero_of_notMem_tsupport hnts]
  simpa only [← heq_Ioo] using hdct

private lemma acceleration_of_cubic_barrier {T : ℝ} (hT : 0 < T)
    (D C A : Icc 0 T → ℝ)
    (hD_cont : Continuous D) (hC_cont : Continuous C) (hA_cont : Continuous A)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hbarrier : ∀ t s : ℝ, ∀ ht : t ∈ Icc 0 T, ∀ hts : t + s ∈ Icc 0 T,
      D ⟨t + s, hts⟩ ≤ D ⟨t, ht⟩ + s * C ⟨t, ht⟩ + (s ^ 2 / 2) * A ⟨t, ht⟩ + C₁ * |s| ^ 3) :
    let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    let A_ext : ℝ → ℝ := fun t => A (projIcc 0 T hT.le t)
    (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
    (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t ≤ ∫ t in Ioo 0 T, A_ext t * η t) ∧
      (- ∫ t in Ioo 0 T, C_ext t * deriv η t ≤ ∫ t in Ioo 0 T, A_ext t * η t)) := by
  intro D_ext C_ext A_ext
  have hD_ext_cont : Continuous D_ext := hD_cont.comp continuous_projIcc
  have hC_ext_cont : Continuous C_ext := hC_cont.comp continuous_projIcc
  have hA_ext_cont : Continuous A_ext := hA_cont.comp continuous_projIcc
  obtain ⟨tamax, _, htamax⟩ := (isCompact_univ : IsCompact (univ : Set (Icc 0 T))).exists_isMaxOn
    ⟨⟨0, le_rfl, hT.le⟩, mem_univ _⟩ hA_cont.norm.continuousOn
  let M_A : ℝ := ‖A tamax‖
  have hM_A_nn : 0 ≤ M_A := norm_nonneg _
  have hA_ext_bd : ∀ t : ℝ, ‖A_ext t‖ ≤ M_A := fun t => htamax (mem_univ _)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t := by
    intro t ht
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.mp hC_ext_cont.continuousAt (ε / 2)
      (by positivity)
    let δ₂ : ℝ := min t (T - t)
    have hδ₂_pos : 0 < δ₂ := lt_min ht.1 (sub_pos.mpr ht.2)
    let δ₃ : ℝ := min (min δ₁ δ₂) (min 1 ((ε / 2) / (M_A / 2 + C₁ + 1)))
    have hδ₃_pos : 0 < δ₃ := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min one_pos (by positivity))
    refine ⟨δ₃, hδ₃_pos, fun {y} hy hdist => ?_⟩
    have hy_ne : y ≠ t := hy
    have hdist_lt_δ₁ : dist y t < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdist_lt_δ₂ : dist y t < δ₂ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hy_Ioo : y ∈ Ioo 0 T := by
      rw [Real.dist_eq, abs_lt] at hdist_lt_δ₂
      exact ⟨by linarith [hdist_lt_δ₂.1, min_le_left t (T - t)],
        by linarith [hdist_lt_δ₂.2, min_le_right t (T - t)]⟩
    let s : ℝ := y - t
    have hs_ne : s ≠ 0 := sub_ne_zero.mpr hy_ne
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hy_icc : t + s ∈ Icc 0 T := by simpa [s] using Ioo_subset_Icc_self hy_Ioo
    have hts_back : (t + s) + (-s) ∈ Icc 0 T := by simpa only [add_neg_cancel_right] using ht_icc
    have h1 := hbarrier t s ht_icc hy_icc
    have h2 := hbarrier (t + s) (-s) hy_icc hts_back
    have hD_back : D ⟨(t + s) + (-s), hts_back⟩ = D ⟨t, ht_icc⟩ := by
      congr 1; exact Subtype.ext (by ring)
    have hD_t : D_ext t = D ⟨t, ht_icc⟩ := by simp [D_ext, projIcc_of_mem _ ht_icc]
    have hD_y : D_ext y = D ⟨t + s, hy_icc⟩ := by
      dsimp only [D_ext]
      rw [show y = t + s by dsimp [s]; ring, projIcc_of_mem _ hy_icc]
    have hC_t : C_ext t = C ⟨t, ht_icc⟩ := by simp [C_ext, projIcc_of_mem _ ht_icc]
    have hC_y : C_ext y = C ⟨t + s, hy_icc⟩ := by
      dsimp only [C_ext]
      rw [show y = t + s by dsimp [s]; ring, projIcc_of_mem _ hy_icc]
    have hA_t : A_ext t = A ⟨t, ht_icc⟩ := by simp [A_ext, projIcc_of_mem _ ht_icc]
    have hA_y : A_ext y = A ⟨t + s, hy_icc⟩ := by
      dsimp only [A_ext]
      rw [show y = t + s by dsimp [s]; ring, projIcc_of_mem _ hy_icc]
    have hub : D_ext y - D_ext t - s * C_ext t ≤ (s ^ 2 / 2) * A_ext t + C₁ * |s| ^ 3 := by
      rw [hD_t, hD_y, hC_t, hA_t]
      linarith
    have hlb : D_ext y - D_ext t - s * C_ext t ≥
        s * (C_ext y - C_ext t) - (s ^ 2 / 2) * A_ext y - C₁ * |s| ^ 3 := by
      rw [hD_back] at h2
      rw [hD_t, hD_y, hC_y, hA_y]
      have hsq : (-s) ^ 2 = s ^ 2 := by ring
      have habs : |-s| = |s| := abs_neg s
      rw [hsq, habs] at h2
      linarith
    have hA_t_bd : (s ^ 2 / 2) * A_ext t ≤ (M_A / 2) * |s| ^ 2 := by
      have hle : A_ext t ≤ M_A := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA_ext_bd t)
      calc (s ^ 2 / 2) * A_ext t ≤ (s ^ 2 / 2) * M_A := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (M_A / 2) * |s| ^ 2 := by rw [sq_abs]; ring
    have hA_y_bd : (s ^ 2 / 2) * A_ext y ≤ (M_A / 2) * |s| ^ 2 := by
      have hle : A_ext y ≤ M_A := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using hA_ext_bd y)
      calc (s ^ 2 / 2) * A_ext y ≤ (s ^ 2 / 2) * M_A := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (M_A / 2) * |s| ^ 2 := by rw [sq_abs]; ring
    have hcross_bd : - (s * (C_ext y - C_ext t)) ≤ |s| * |C_ext y - C_ext t| :=
      (neg_le_abs _).trans_eq (abs_mul _ _)
    have hcross_nn : 0 ≤ |s| * |C_ext y - C_ext t| := mul_nonneg (abs_nonneg s) (abs_nonneg _)
    have habs_diff : |D_ext y - D_ext t - s * C_ext t| ≤
        |s| * |C_ext y - C_ext t| + (M_A / 2) * |s| ^ 2 + C₁ * |s| ^ 3 := by
      rw [abs_le]
      constructor <;> linarith
    have hslope_eq : slope D_ext t y - C_ext t =
        (D_ext y - D_ext t - s * C_ext t) / s := by
      rw [slope_def_field]
      change (D_ext y - D_ext t) / s - C_ext t = _
      field_simp
    rw [Real.dist_eq, hslope_eq, abs_div]
    have hdiv_le : |D_ext y - D_ext t - s * C_ext t| / |s| ≤
        |C_ext y - C_ext t| + (M_A / 2) * |s| + C₁ * |s| ^ 2 := by
      calc |D_ext y - D_ext t - s * C_ext t| / |s|
          ≤ (|s| * |C_ext y - C_ext t| + (M_A / 2) * |s| ^ 2 + C₁ * |s| ^ 3) / |s| :=
            div_le_div_of_nonneg_right habs_diff (abs_nonneg s)
        _ = |C_ext y - C_ext t| + (M_A / 2) * |s| + C₁ * |s| ^ 2 := by
            have habs_ne : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
            field_simp
    have hC_lt : |C_ext y - C_ext t| < ε / 2 := by
      simpa [Real.dist_eq] using hδ₁_cont hdist_lt_δ₁
    have hs_lt_1 : |s| < 1 := by
      have : |s| < δ₃ := by simpa [s, Real.dist_eq] using hdist
      exact this.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs_lt_err : |s| < (ε / 2) / (M_A / 2 + C₁ + 1) := by
      have : |s| < δ₃ := by simpa [s, Real.dist_eq] using hdist
      exact this.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have htail_lt : (M_A / 2) * |s| + C₁ * |s| ^ 2 < ε / 2 := by
      calc (M_A / 2) * |s| + C₁ * |s| ^ 2
          ≤ (M_A / 2) * |s| + C₁ * |s| := by
            gcongr
            nlinarith [abs_nonneg s]
        _ ≤ (M_A / 2 + C₁ + 1) * |s| := by linarith [abs_nonneg s]
        _ < (M_A / 2 + C₁ + 1) * ((ε / 2) / (M_A / 2 + C₁ + 1)) := by gcongr
        _ = ε / 2 := by
            have hpos : (0 : ℝ) < M_A / 2 + C₁ + 1 := by positivity
            field_simp
    linarith
  have hftc : ∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r := by
    have hle_case : ∀ a b : Icc 0 T, a.1 ≤ b.1 → D b - D a = ∫ r in a.1..b.1, C_ext r := by
      intro a b hab
      have hDa : D_ext a.1 = D a := by simp [D_ext, projIcc_of_mem _ a.2]
      have hDb : D_ext b.1 = D b := by simp [D_ext, projIcc_of_mem _ b.2]
      rw [← hDa, ← hDb]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hD_ext_cont.continuousOn
        (fun r hr => hderiv r ⟨by linarith [a.2.1, hr.1], by linarith [b.2.2, hr.2]⟩)
        (hC_ext_cont.intervalIntegrable a.1 b.1)).symm
    intro s t
    rcases le_total s.1 t.1 with hst | hts
    · exact hle_case s t hst
    · rw [intervalIntegral.integral_symm, ← hle_case t s hts]
      ring
  refine ⟨hderiv, hftc, fun η hη_c hη_supp hη_tsupp hη_nn => ?_⟩
  by_cases hne : (tsupport η).Nonempty
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hη_supp.isCompact.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hη_supp.isCompact.exists_isMaxOn hne continuous_id.continuousOn
    have ha₀_Ioo : a₀ ∈ Ioo 0 T := hη_tsupp ha₀_mem
    have hb₀_Ioo : b₀ ∈ Ioo 0 T := hη_tsupp hb₀_mem
    have ha₀_le_b₀ : a₀ ≤ b₀ := ha₀_min hb₀_mem
    let a : ℝ := a₀ / 2
    let b : ℝ := (b₀ + T) / 2
    let δ : ℝ := min (a / 2) ((T - b) / 2)
    have ha : 0 < a := by dsimp [a]; linarith [ha₀_Ioo.1]
    have hb : b < T := by dsimp [b]; linarith [hb₀_Ioo.2]
    have hab : a ≤ b := by dsimp [a, b]; linarith [ha₀_Ioo.1, ha₀_le_b₀, hb₀_Ioo.2]
    have hδ : 0 < δ := lt_min (by positivity) (by dsimp [b]; linarith [hb₀_Ioo.2])
    have haδ : 0 < a - δ := by
      have : δ ≤ a / 2 := min_le_left _ _
      linarith
    have hbδ : b + δ < T := by
      have : δ ≤ (T - b) / 2 := min_le_right _ _
      linarith
    have hη_sub : tsupport η ⊆ Ioo a b := fun t ht =>
      have h1 : a₀ ≤ t := ha₀_min ht
      have h2 : t ≤ b₀ := hb₀_max ht
      ⟨by dsimp [a]; linarith [ha₀_Ioo.1, h1], by dsimp [b]; linarith [hb₀_Ioo.2, h2]⟩
    have hsecond : ∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t ≤ ∫ t in Ioo 0 T, A_ext t * η t := by
      have htend_lhs := tendsto_integral_second_diff_smooth hT D_ext hD_ext_cont hη_c hη_supp
        ha hab hb hδ haδ hbδ hη_sub
      have htend_rhs : Tendsto (fun n : ℕ =>
          let h := min (δ / 2) (1 / (n + 1 : ℝ))
          (∫ t in Ioo 0 T, A_ext t * η t) + (2 * C₁ * h) * (∫ t in Ioo 0 T, η t))
          atTop (𝓝 (∫ t in Ioo 0 T, A_ext t * η t)) := by
        have hh_tend : Tendsto (fun n : ℕ => min (δ / 2) (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
          (tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat).trans_eq
            (by simp [min_eq_right (by positivity : (0 : ℝ) ≤ δ / 2)])
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hh_tend).mul tendsto_const_nhds)
      refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun n => ?_)
      let h := min (δ / 2) (1 / (n + 1 : ℝ))
      have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
      have hh_le : h ≤ δ / 2 := min_le_left _ _
      have hint_point : ∀ t : ℝ,
          ((D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2) * η t ≤
            (A_ext t + 2 * C₁ * h) * η t := by
        intro t
        by_cases ht : t ∈ Ioo a b
        · have ht_icc : t ∈ Icc 0 T := ⟨by linarith [ha, ht.1], by linarith [hb, ht.2]⟩
          have hth_icc : t + h ∈ Icc 0 T :=
            ⟨by linarith [ha, ht.1, hh_pos], by linarith [ht.2, hh_le, hbδ]⟩
          have htm_icc : t + (-h) ∈ Icc 0 T :=
            ⟨by linarith [ht.1, hh_le, haδ], by linarith [hb, ht.2, hh_pos]⟩
          have hp := hbarrier t h ht_icc hth_icc
          have hm_bar := hbarrier t (-h) ht_icc htm_icc
          have hsum : D_ext (t + h) - 2 * D_ext t + D_ext (t - h) ≤ h ^ 2 * A_ext t + 2 * C₁ * h ^ 3 := by
            have hd0 : D_ext t = D ⟨t, ht_icc⟩ := by simp [D_ext, projIcc_of_mem _ ht_icc]
            have hdp : D_ext (t + h) = D ⟨t + h, hth_icc⟩ := by simp [D_ext, projIcc_of_mem _ hth_icc]
            have hdm : D_ext (t - h) = D ⟨t + (-h), htm_icc⟩ := by
              rw [show t - h = t + (-h) by ring]
              simp [D_ext, projIcc_of_mem _ htm_icc]
            have ha0 : A_ext t = A ⟨t, ht_icc⟩ := by simp [A_ext, projIcc_of_mem _ ht_icc]
            rw [abs_of_pos hh_pos] at hp
            rw [show (-h) ^ 2 = h ^ 2 by ring, abs_neg, abs_of_pos hh_pos] at hm_bar
            rw [hd0, hdp, hdm, ha0]
            linarith
          have hdiv : (D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2 ≤ A_ext t + 2 * C₁ * h := by
            rw [div_le_iff₀ (sq_pos_of_pos hh_pos)]
            linarith
          exact mul_le_mul_of_nonneg_right hdiv (hη_nn t)
        · have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun hmem => ht (hη_sub hmem)
          simp [hη0]
      have hsupp_comp : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun t => f t * η t) volume :=
        fun f hf => (hf.mul hη_c.continuous).integrable_of_hasCompactSupport hη_supp.mul_left
      have hI1 : Integrable (fun t => D_ext (t + h) * η t) volume :=
        hsupp_comp (fun t => D_ext (t + h)) (hD_ext_cont.comp (continuous_id.add continuous_const))
      have hI2 : Integrable (fun t => D_ext t * η t) volume := hsupp_comp D_ext hD_ext_cont
      have hI3 : Integrable (fun t => D_ext (t - h) * η t) volume :=
        hsupp_comp (fun t => D_ext (t - h)) (hD_ext_cont.comp (continuous_id.sub continuous_const))
      have hI_lhs : Integrable (fun t =>
          ((D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2) * η t) volume :=
        hsupp_comp (fun t => (D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2)
          ((((hD_ext_cont.comp (continuous_id.add continuous_const)).sub
            (continuous_const.mul hD_ext_cont)).add
            (hD_ext_cont.comp (continuous_id.sub continuous_const))).div_const _)
      have hI_rhs : Integrable (fun t => (A_ext t + 2 * C₁ * h) * η t) volume :=
        hsupp_comp (fun t => A_ext t + 2 * C₁ * h) (hA_ext_cont.add continuous_const)
      have hmono := integral_mono hI_lhs hI_rhs hint_point
      have hshift_p : (∫ t : ℝ, D_ext (t + h) * η t) = ∫ t : ℝ, D_ext t * η (t - h) := by
        have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ => D_ext t * η (t - h)) h
        simpa [sub_eq_add_neg, add_assoc] using hshift
      have hshift_m : (∫ t : ℝ, D_ext (t - h) * η t) = ∫ t : ℝ, D_ext t * η (t + h) := by
        have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ => D_ext t * η (t + h)) (-h)
        simpa [sub_eq_add_neg, add_assoc] using hshift
      have hLHS_rew : (∫ t : ℝ, ((D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2) * η t) =
          ∫ t : ℝ, D_ext t * ((η (t - h) - 2 * η t + η (t + h)) / h ^ 2) := by
        have hstep1 : (fun t : ℝ => ((D_ext (t + h) - 2 * D_ext t + D_ext (t - h)) / h ^ 2) * η t) =
            fun t => (1 / h ^ 2) * ((D_ext (t + h) * η t - 2 * (D_ext t * η t)) + D_ext (t - h) * η t) := by
          funext t; ring
        have hstep2 : (fun t : ℝ => D_ext t * ((η (t - h) - 2 * η t + η (t + h)) / h ^ 2)) =
            fun t => (1 / h ^ 2) * ((D_ext t * η (t - h) - 2 * (D_ext t * η t)) + D_ext t * η (t + h)) := by
          funext t; ring
        rw [hstep1, hstep2, integral_const_mul, integral_const_mul]
        congr 1
        have hI1' : Integrable (fun t => D_ext t * η (t - h)) volume := by
          refine (hD_ext_cont.mul (hη_c.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - δ) (b := b + δ)) fun t ht => ?_)
          change D_ext t * η (t - h) ≠ 0 at ht
          have hne0 : η (t - h) ≠ 0 := fun h0 => ht (by rw [h0, mul_zero])
          have hmem : t - h ∈ Ioo a b := hη_sub (subset_tsupport _ hne0)
          exact ⟨by linarith [hmem.1, hh_pos, hδ], by linarith [hmem.2, hh_le, hδ]⟩
        have hI3' : Integrable (fun t => D_ext t * η (t + h)) volume := by
          refine (hD_ext_cont.mul (hη_c.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - δ) (b := b + δ)) fun t ht => ?_)
          change D_ext t * η (t + h) ≠ 0 at ht
          have hne0 : η (t + h) ≠ 0 := fun h0 => ht (by rw [h0, mul_zero])
          have hmem : t + h ∈ Ioo a b := hη_sub (subset_tsupport _ hne0)
          exact ⟨by linarith [hmem.1, hh_le, hδ], by linarith [hmem.2, hh_pos, hδ]⟩
        have hI12 : Integrable (fun t => D_ext (t + h) * η t - 2 * (D_ext t * η t)) volume :=
          hI1.sub (hI2.const_mul 2)
        have hI12' : Integrable (fun t => D_ext t * η (t - h) - 2 * (D_ext t * η t)) volume :=
          hI1'.sub (hI2.const_mul 2)
        rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2),
          integral_add hI12' hI3', integral_sub hI1' (hI2.const_mul 2),
          hshift_p, hshift_m]
      have hRHS_rew : (∫ t : ℝ, (A_ext t + 2 * C₁ * h) * η t) =
          (∫ t in Ioo 0 T, A_ext t * η t) + (2 * C₁ * h) * (∫ t in Ioo 0 T, η t) := by
        have hsplit : (fun t : ℝ => (A_ext t + 2 * C₁ * h) * η t) =
            fun t => A_ext t * η t + (2 * C₁ * h) * η t := by funext t; ring
        have hIA : Integrable (fun t => A_ext t * η t) volume := hsupp_comp A_ext hA_ext_cont
        have hIη : Integrable η volume := hη_c.continuous.integrable_of_hasCompactSupport hη_supp
        rw [hsplit, integral_add hIA (hIη.const_mul _), integral_const_mul]
        congr 1
        · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport fun hm => ht (hη_tsupp hm)]
        · congr 1
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
          exact image_eq_zero_of_notMem_tsupport fun hm => ht (hη_tsupp hm)
      dsimp only
      rw [← hLHS_rew, ← hRHS_rew]
      exact hmono
    have hη'_c : ContDiff ℝ 1 (deriv η) := by
      change ContDiff ℝ 1 (fun x : ℝ => fderiv ℝ η x 1)
      exact (hη_c.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hη'_diff : Differentiable ℝ (deriv η) := hη'_c.differentiable (by simp)
    have hη''_cont : Continuous (deriv (deriv η)) := by
      change Continuous (fun x : ℝ => fderiv ℝ (deriv η) x 1)
      exact ((hη'_c.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    have hη'_supp_sub : tsupport (deriv η) ⊆ tsupport η := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport η)
      by_contra hmem
      have h0 : deriv η x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hmem).deriv_eq]
        change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
        rw [deriv_const']
      exact hx h0
    have hη''_supp_sub : tsupport (deriv (deriv η)) ⊆ tsupport η := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport η)
      by_contra hmem
      have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      have hev : deriv η =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hmem] with y hy
        rw [(notMem_tsupport_iff_eventuallyEq.mp hy).deriv_eq]
        change deriv (fun _ : ℝ => (0 : ℝ)) y = 0
        rw [deriv_const']
      have h0 : deriv (deriv η) x = 0 := by
        rw [hev.deriv_eq]
        change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
        rw [deriv_const']
      exact hx h0
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (u := D_ext) (u' := C_ext) (v := deriv η) (v' := deriv (deriv η))
      (fun t ht => hderiv t ⟨by
        rw [uIcc_of_le hab] at ht; linarith [ha, ht.1], by
        rw [uIcc_of_le hab] at ht; linarith [hb, ht.2]⟩)
      (fun t _ => (hη'_diff t).hasDerivAt)
      (hC_ext_cont.intervalIntegrable a b) (hη''_cont.intervalIntegrable a b)
    have ha_zero : deriv η a = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => (hη_sub (hη'_supp_sub hm)).1.ne rfl
    have hb_zero : deriv η b = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => (hη_sub (hη'_supp_sub hm)).2.ne rfl
    rw [ha_zero, hb_zero, mul_zero, mul_zero, sub_zero] at hibp
    have hI1_eq : (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) =
        ∫ t in a..b, D_ext t * deriv (deriv η) t := by
      have h1 : (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) =
          ∫ t : ℝ, D_ext t * deriv (deriv η) t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          have hnts : t ∉ tsupport (deriv (deriv η)) := fun hm => ht (hη_tsupp (hη''_supp_sub hm))
          simp [image_eq_zero_of_notMem_tsupport hnts]
      have h2 : (∫ t in a..b, D_ext t * deriv (deriv η) t) =
          ∫ t : ℝ, D_ext t * deriv (deriv η) t := by
        rw [intervalIntegral.integral_of_le hab]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have hnts : t ∉ tsupport (deriv (deriv η)) := fun hm => by
          have ht_ab := hη_sub (hη''_supp_sub hm)
          exact ht ⟨ht_ab.1, ht_ab.2.le⟩
        simp [image_eq_zero_of_notMem_tsupport hnts]
      exact h1.trans h2.symm
    have hI2_eq : (∫ t in Ioo 0 T, C_ext t * deriv η t) =
        ∫ t in a..b, C_ext t * deriv η t := by
      have h1 : (∫ t in Ioo 0 T, C_ext t * deriv η t) =
          ∫ t : ℝ, C_ext t * deriv η t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          have hnts : t ∉ tsupport (deriv η) := fun hm => ht (hη_tsupp (hη'_supp_sub hm))
          simp [image_eq_zero_of_notMem_tsupport hnts]
      have h2 : (∫ t in a..b, C_ext t * deriv η t) =
          ∫ t : ℝ, C_ext t * deriv η t := by
        rw [intervalIntegral.integral_of_le hab]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have hnts : t ∉ tsupport (deriv η) := fun hm => by
          have ht_ab := hη_sub (hη'_supp_sub hm)
          exact ht ⟨ht_ab.1, ht_ab.2.le⟩
        simp [image_eq_zero_of_notMem_tsupport hnts]
      exact h1.trans h2.symm
    have hsum_eq : - ∫ t in Ioo 0 T, C_ext t * deriv η t =
        ∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t := by
      rw [hI1_eq, hI2_eq]
      linarith
    exact ⟨hsecond, by rw [hsum_eq]; exact hsecond⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hη0 : ∀ t, η t = 0 := fun t => image_eq_zero_of_notMem_tsupport (by simp [hne])
    have hη'0 : ∀ t, deriv η t = 0 := fun t => by rw [show η = 0 from funext hη0]; simp
    have hη''0 : ∀ t, deriv (deriv η) t = 0 := fun t => by rw [show deriv η = 0 from funext hη'0]; simp
    simp [hη0, hη'0, hη''0]

/-- Smooth-flow Wasserstein first-variation and second-derivative acceleration inequality (`eq:weak-acceleration`). -/
theorem wasserstein_acceleration_of_smooth_continuity {T : ℝ} (hT : 0 < T)
    (μ : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
    (hμ2 : ∀ t : Icc 0 T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖x‖ₑ ^ (2 : ℝ)
        ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hμ_ac : ∀ t : Icc 0 T, (μ t : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    {σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hσ2 : (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖y‖ₑ ^ (2 : ℝ)
      ∂(σ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    {m : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hm : ContDiff ℝ ∞ m)
    (hR_supp : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), R < ‖x‖ → m (t, x) = 0)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT.le μ) m)
    (T_opt : Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T,
      (μ t : Measure (EuclideanSpace ℝ (Fin d))).map (T_opt t) =
        (σ : Measure (EuclideanSpace ℝ (Fin d))))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x (T_opt t x) ^ (2 : ℝ)
        ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))) = transportCost 2 (μ t) σ) :
    let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ t) σ).toReal
    let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
    let C : Icc 0 T → ℝ := fun t =>
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪m (t.1, x), x - T_opt t x⟫
        ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    Continuous D ∧
    Continuous C ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
    (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      IntegrableOn (fun t : ℝ =>
        (∫ x : EuclideanSpace ℝ (Fin d), (‖m (t, x)‖ ^ 2 +
          ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
          ∂(μ (projIcc 0 T hT.le t) : Measure (EuclideanSpace ℝ (Fin d)))) * η t)
        (Ioo 0 T) volume ∧
      ∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t ≤
        ∫ t in Ioo 0 T,
          (∫ x : EuclideanSpace ℝ (Fin d), (‖m (t, x)‖ ^ 2 +
            ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
            ∂(μ (projIcc 0 T hT.le t) : Measure (EuclideanSpace ℝ (Fin d)))) * η t ∧
      - ∫ t in Ioo 0 T, C_ext t * deriv η t ≤
        ∫ t in Ioo 0 T,
          (∫ x : EuclideanSpace ℝ (Fin d), (‖m (t, x)‖ ^ 2 +
            ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
            ∂(μ (projIcc 0 T hT.le t) : Measure (EuclideanSpace ℝ (Fin d)))) * η t) := by
  intro D D_ext C C_ext
  obtain ⟨R, hR, hm_supp⟩ := hR_supp
  obtain ⟨m_c, hm_c, hm_c_supp, hm_eq, hm_ev⟩ := exists_compact_field_extension hT.le hm hR hm_supp
  have hweak_c : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set V), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT.le μ) m_c := by
    refine hweak.congr_ae ?_
    change ∀ᵐ z ∂(occupationMeasure hT.le μ).restrict (Ioo 0 T ×ˢ (univ : Set V)), m z = m_c z
    rw [ae_restrict_iff' (isOpen_Ioo.prod isOpen_univ).measurableSet]
    exact Eventually.of_forall fun z hz => (hm_eq z.1 (Ioo_subset_Icc_self hz.1) z.2).symm
  obtain ⟨Φ, M₁, M₃, hM₁, hM₃, hΦ_props, hΦ_push, hΦ_lip, hΦ_bd⟩ :=
    smooth_flow_and_taylor hT.le μ hm_c hm_c_supp hweak_c
  have hΦ0 : ∀ t x, Φ 0 t x = x := fun t x => (hΦ_props 0 t x).1
  have hΦ_cont_x : ∀ s t, Continuous (Φ s t) := fun s t => (hΦ_props s t 0).2.1
  have hΦ_cont_s : ∀ t x, Continuous (fun r => Φ r t x) := fun t x => (hΦ_props 0 t x).2.2
  have hD_cont : Continuous D :=
    continuous_D hT.le μ hμ2 hσ2 hM₁ hΦ_cont_x hΦ_push hΦ_lip
  let C_c : Icc 0 T → ℝ := fun t => ∫ x : V, ⟪m_c (t.1, x), x - T_opt t x⟫ ∂(μ t : Measure V)
  have hC_c_cont : Continuous C_c :=
    continuous_transport_pairing hT.le μ hμ2 hμ_ac hσ2 hM₁ hΦ_cont_x hΦ_push hΦ_lip hm_c
      hm_c_supp T_opt hT_meas hT_push hT_opt
  have hC_eq_Cc : C = C_c := by
    funext t
    dsimp [C, C_c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hm_eq t.1 t.2 x]
  have hC_cont : Continuous C := by rw [hC_eq_Cc]; exact hC_c_cont
  let a_c : ℝ × V → V := fun z => fderiv ℝ m_c z (1, m_c z)
  obtain ⟨ha_c, ha_supp_fn⟩ := hasFDerivAt_acc_comp hm_c
  have ha_supp : HasCompactSupport a_c := ha_supp_fn hm_c_supp
  let A_1 : Icc 0 T → ℝ := fun t => ∫ x : V, ‖m_c (t.1, x)‖ ^ 2 ∂(μ t : Measure V)
  let A_2 : Icc 0 T → ℝ := fun t => ∫ x : V, ⟪a_c (t.1, x), x - T_opt t x⟫ ∂(μ t : Measure V)
  let A_c : Icc 0 T → ℝ := fun t =>
    ∫ x : V, (‖m_c (t.1, x)‖ ^ 2 + ⟪a_c (t.1, x), x - T_opt t x⟫) ∂(μ t : Measure V)
  have hA_1_cont : Continuous A_1 :=
    continuous_norm_sq_pushforward hT.le μ hΦ0 hΦ_cont_x hΦ_cont_s hΦ_push hm_c hm_c_supp
  have hA_2_cont : Continuous A_2 :=
    continuous_transport_pairing hT.le μ hμ2 hμ_ac hσ2 hM₁ hΦ_cont_x hΦ_push hΦ_lip ha_c
      ha_supp T_opt hT_meas hT_push hT_opt
  obtain ⟨Mm, hMm⟩ : ∃ B : ℝ, ∀ z : ℝ × V, ‖m_c z‖ ≤ B :=
    hm_c.continuous.bounded_above_of_compact_support hm_c_supp
  obtain ⟨Ma, hMa⟩ : ∃ B : ℝ, ∀ z : ℝ × V, ‖a_c z‖ ≤ B :=
    ha_c.continuous.bounded_above_of_compact_support ha_supp
  have hA_c_eq : A_c = fun t => A_1 t + A_2 t := by
    funext t
    obtain ⟨_, hsq_int, _⟩ := lintegral_enorm_sq_optimal_eq (hμ2 t) hσ2 (hT_meas t) (hT_push t)
      (hT_opt t)
    have hdisp_int : Integrable (fun x : V => ‖x - T_opt t x‖) (μ t : Measure V) := by
      refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
        ((continuous_id.measurable.sub (hT_meas t)).norm).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change ‖x - T_opt t x‖ ≤ 1 + ‖x - T_opt t x‖ ^ 2
      nlinarith [sq_nonneg (‖x - T_opt t x‖ - 1), norm_nonneg (x - T_opt t x)]
    have hm1 : Integrable (fun x : V => ‖m_c (t.1, x)‖ ^ 2) (μ t : Measure V) :=
      ((integrable_const (Mm ^ 2)).mono'
        ((hm_c.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [norm_nonneg (m_c (t.1, x)), hMm (t.1, x)]) (hMm _)))
    have hm2 : Integrable (fun x : V => ⟪a_c (t.1, x), x - T_opt t x⟫) (μ t : Measure V) := by
      have hm_in : Measurable (fun x : V => ⟪a_c (t.1, x), x - T_opt t x⟫) :=
        continuous_inner.measurable.comp
          ((ha_c.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
            (measurable_id.sub (hT_meas t)))
      refine (hdisp_int.const_mul Ma).mono' hm_in.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMa _) (norm_nonneg _))
    exact integral_add hm1 hm2
  have hA_c_cont : Continuous A_c := by rw [hA_c_eq]; exact hA_1_cont.add hA_2_cont
  obtain ⟨C₁, hC₁_nn, hbarrier⟩ :=
    quadratic_cost_upper_barrier hT.le μ hμ2 hσ2 hM₁ hM₃ hΦ_cont_x hΦ_push hm_c hm_c_supp
      hΦ_bd hΦ_lip T_opt hT_meas hT_push hT_opt hD_cont
  let A_ext : ℝ → ℝ := fun t => A_c (projIcc 0 T hT.le t)
  have hA_ext_cont : Continuous A_ext := hA_c_cont.comp continuous_projIcc
  obtain ⟨hderiv_c, hftc_c, hboth_c⟩ :=
    acceleration_of_cubic_barrier hT D C_c A_c hD_cont hC_c_cont hA_c_cont hC₁_nn hbarrier
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t := by
    intro t ht
    simpa only [C_ext, hC_eq_Cc] using hderiv_c t ht
  have hftc : ∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r := by
    intro s t
    simpa only [C_ext, hC_eq_Cc] using hftc_c s t
  refine ⟨hD_cont, hC_cont, hderiv, hftc, ?_⟩
  intro η hη_c hη_supp hη_tsupp hη_nn
  have hA_match : ∀ t ∈ Ioo 0 T,
      (∫ x : V, (‖m (t, x)‖ ^ 2 +
        ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
        ∂(μ (projIcc 0 T hT.le t) : Measure V)) * η t = A_ext t * η t := by
    intro t ht
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hm_loc : m_c (t, x) = m (t, x) := hm_eq t (Ioo_subset_Icc_self ht) x
    have hfd_loc : fderiv ℝ m_c (t, x) = fderiv ℝ m (t, x) := (hm_ev t ht x).fderiv_eq
    have ht_val : (projIcc 0 T hT.le t).1 = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    dsimp only [A_ext, A_c, a_c]
    rw [ht_val, hm_loc, hfd_loc]
  have hA_int : IntegrableOn (fun t : ℝ => A_ext t * η t) (Ioo 0 T) volume :=
    ((hA_ext_cont.mul hη_c.continuous).integrableOn_Icc (a := 0) (b := T)).mono_set
      Ioo_subset_Icc_self
  have hm_int : IntegrableOn (fun t : ℝ =>
      (∫ x : V, (‖m (t, x)‖ ^ 2 +
        ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
        ∂(μ (projIcc 0 T hT.le t) : Measure V)) * η t) (Ioo 0 T) volume :=
    hA_int.congr_fun (fun t ht => (hA_match t ht).symm) measurableSet_Ioo
  have hRHS_eq : (∫ t in Ioo 0 T,
      (∫ x : V, (‖m (t, x)‖ ^ 2 +
        ⟪fderiv ℝ m (t, x) (1, m (t, x)), x - T_opt (projIcc 0 T hT.le t) x⟫)
        ∂(μ (projIcc 0 T hT.le t) : Measure V)) * η t) = ∫ t in Ioo 0 T, A_ext t * η t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => hA_match t ht
  obtain ⟨h1, h2⟩ := hboth_c η hη_c hη_supp hη_tsupp hη_nn
  refine ⟨hm_int, ?_, ?_⟩
  · rwa [hRHS_eq]
  · rw [hRHS_eq]
    simpa only [C_ext, hC_eq_Cc] using h2

end AccelerationTheorem

end SpaceTimeHWI.Transport

end
