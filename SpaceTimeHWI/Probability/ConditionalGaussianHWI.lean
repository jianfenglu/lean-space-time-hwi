/-
Conditional Gaussian HWI, conditional Gaussian LSI, score-mean identity,
and velocity-slice weak gradients (Li--Lu, arXiv:2611.04831v2, Sections 2 and 4).
-/
module

public import SpaceTimeHWI.Probability.GaussianHWI
public import SpaceTimeHWI.Probability.ConditionalEntropy
public import SpaceTimeHWI.Probability.ConditionalGaussian
public import SpaceTimeHWI.Probability.Gibbs
public import SpaceTimeHWI.Probability.VelocityFisher
public import SpaceTimeHWI.Transport.CouplingStability
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import MathlibExt.MeasureTheory.OptimalTransport.Existence
import SpaceTimeHWI.Analysis.StandardMollifier
import SpaceTimeHWI.Analysis.WeakConvolution
import SpaceTimeHWI.Probability.EntropyMoment
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Gaussian HWI, LSI, and Velocity-Slice Weak Gradients

This module establishes the measurable and functional-analytic bridge from the
unconditional Gaussian inequalities (`GaussianHWI.lean`) to the conditional
velocity fibers over a Gibbs spatial base:

1. `lowerSemicontinuous_transportCost_two_left`, `separableSpace_probabilityMeasure`,
   `opensMeasurableSpace_probabilityMeasure`, `measurable_transportCost_two_left`,
   `measurable_wasserstein_two_left`, and `measurable_probabilityMeasure_withDensity`:
   measurability of conditional laws into `ProbabilityMeasure V` and of the
   quadratic Wasserstein distance on Borel probability measures.
2. `ae_hasWeakGradientAlong_velocity_slice`: disintegrated velocity-slice weak
   gradients for `HasWeakGradientAlong ⊤ (inr ℝ V V) u G`.
3. `conditional_gaussian_lsi`, `conditional_gaussian_hwi`,
   `ae_conditional_score_mean`, and `integral_velocity_score_inner_spatial_eq`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Metric TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace
  Convolution ContDiff Distributions

namespace SpaceTimeHWI.Probability

open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.Existence
open SpaceTimeHWI.Analysis
open SpaceTimeHWI.Transport

section WassersteinMeasurability

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- `μ ↦ transportCost 2 μ ν` is lower semicontinuous in the weak topology on `ProbabilityMeasure V`. -/
theorem lowerSemicontinuous_transportCost_two_left (ν : ProbabilityMeasure V) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure V => transportCost 2 μ ν) := by
  intro μ₀ y hy
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨μs, hμs, hle⟩ := frequently_iff_seq_forall.1 hcon
  have hopt (n : ℕ) : ∃ π : ProbabilityMeasure (V × V),
      IsCoupling (μs n) ν π ∧
        (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) =
          transportCost 2 (μs n) ν :=
    exists_isCoupling_lintegral_eq_transportCost 2 (μs n) ν
  choose πs hπs_cpl hπs_eq using hopt
  obtain ⟨π, v, hv, hπ_cpl, hπ_tend⟩ := exists_subsequence_tendsto_coupling
    hμs tendsto_const_nhds hπs_cpl strictMono_id
  have hc : Continuous (fun z : V × V => edist z.1 z.2 ^ (2 : ℝ)) :=
    (ENNReal.continuous_rpow_const).comp continuous_edist
  have hlsc := lowerSemicontinuous_lintegral hc
  have hlim_sub : Tendsto (fun n => πs (v n)) atTop (𝓝 π) := by
    simpa only [Function.comp_def, id_eq] using hπ_tend
  have hsub_le : ∀ n : ℕ,
      (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂(πs (v n) : Measure (V × V))) ≤ y := by
    intro n
    rw [hπs_eq (v n)]
    exact not_lt.mp (hle (v n))
  have hpi_le : (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (V × V))) ≤ y := by
    by_contra hgt
    rw [not_le] at hgt
    have hev : ∀ᶠ (q : ProbabilityMeasure (V × V)) in 𝓝 π,
        y < ∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂(q : Measure (V × V)) :=
      hlsc π y hgt
    obtain ⟨n, hn⟩ := (hlim_sub.eventually hev).exists
    exact (not_lt_of_ge (hsub_le n)) hn
  have hcost_le := (transportCost_le_of_isCoupling hπ_cpl).trans hpi_le
  exact absurd hcost_le (not_le_of_gt hy)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [ha, ih]

/-- `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` is separable in the weak topology
(for every `d : ℕ`, including `d = 0`). -/
theorem separableSpace_probabilityMeasure : SeparableSpace (ProbabilityMeasure V) := by
  let S : (k : ℕ) × (Fin (k + 1) → ℕ) → ProbabilityMeasure V := fun ⟨k, idx⟩ =>
    ⟨((k : ℝ≥0) + 1)⁻¹ • ∑ i : Fin (k + 1), Measure.dirac (denseSeq V (idx i)), by
      rw [isProbabilityMeasure_iff]
      simp only [FunLike.coe_smul, Pi.smul_apply, measure_finset_sum_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by positivity : (k : ℝ≥0) + 1 ≠ 0)]
      have hne : ((k : ℝ≥0) + 1 : ℝ≥0∞) ≠ 0 := by positivity
      have hnt : ((k : ℝ≥0) + 1 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      rw [show (((k + 1 : ℕ) : ℝ≥0∞)) = (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) by push_cast; ring]
      exact ENNReal.inv_mul_cancel hne hnt⟩
  have hdense_lp : ∀ (x : LevyProkhorov (ProbabilityMeasure V)) {δ : ℝ}, 0 < δ →
      ∃ p : (k : ℕ) × (Fin (k + 1) → ℕ), dist x (LevyProkhorov.ofMeasure (S p)) < δ := by
    intro x δ hδ
    classical
    let μ : ProbabilityMeasure V := x.toMeasure
    let ε : ℝ := min δ 1 / 4
    have hε_pos : 0 < ε := by positivity
    have htight : IsTightMeasureSet {(μ : Measure V)} := isTightMeasureSet_singleton
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    obtain ⟨K, hK, hμK⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε_pos)
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : V)
    let R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right R₀ 0
    have hK_sub : K ⊆ closedBall (0 : V) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
    have hμR_compl : (μ : Measure V) (closedBall (0 : V) R)ᶜ ≤ ENNReal.ofReal ε :=
      (measure_mono (compl_subset_compl.mpr hK_sub)).trans (hμK _ rfl)
    obtain ⟨J₀, _, hJ₀_cov⟩ := (isCompact_closedBall (0 : V) R).elim_nhds_subcover
      (fun y => ball y ε) (fun y _ => ball_mem_nhds y hε_pos)
    have h0_mem : (0 : V) ∈ closedBall (0 : V) R := mem_closedBall_self hR_nn
    obtain ⟨y₀, hy₀_mem, _⟩ := mem_iUnion₂.mp (hJ₀_cov h0_mem)
    have hdense (y : V) : ∃ j : ℕ, dist (denseSeq V j) y < ε := by
      obtain ⟨p, hp, hdp⟩ := Metric.mem_closure_iff.mp
        ((TopologicalSpace.denseRange_denseSeq V).closure_eq ▸ mem_univ y) ε hε_pos
      rcases hp with ⟨j, rfl⟩
      exact ⟨j, by rwa [dist_comm]⟩
    choose j_of hj_of using fun y : J₀ => hdense y.1
    let centers : Finset ℕ := Finset.univ.image j_of
    have hcenters_ne : centers.Nonempty := by
      rw [Finset.image_nonempty]
      exact ⟨⟨y₀, hy₀_mem⟩, Finset.mem_univ _⟩
    let m : ℕ := centers.card
    have hm_pos : 0 < m := hcenters_ne.card_pos
    let cIdx : Fin m → ℕ := fun i => (centers.equivFin.symm i).1
    let ball_of : Fin m → Set V := fun i => ball (denseSeq V (cIdx i)) (2 * ε)
    have hcov_balls : closedBall (0 : V) R ⊆ ⋃ i : Fin m, ball_of i := by
      intro y hy
      obtain ⟨y', hy'_mem, hy_ball⟩ := mem_iUnion₂.mp (hJ₀_cov hy)
      let j : ℕ := j_of ⟨y', hy'_mem⟩
      have hj_mem : j ∈ centers := Finset.mem_image.mpr ⟨⟨y', hy'_mem⟩, Finset.mem_univ _, rfl⟩
      let i : Fin m := centers.equivFin ⟨j, hj_mem⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      have hc_eq : cIdx i = j := by simp [cIdx, i]
      have hd1 : dist y y' < ε := hy_ball
      have hd2 : dist (denseSeq V j) y' < ε := hj_of ⟨y', hy'_mem⟩
      calc
        dist y (denseSeq V (cIdx i)) ≤ dist y y' + dist y' (denseSeq V j) := by
          rw [hc_eq]; exact dist_triangle y y' (denseSeq V j)
        _ < ε + ε := add_lt_add hd1 (by rwa [dist_comm])
        _ = 2 * ε := by ring
    let A : Fin m → Set V := fun i => ball_of i \ ⋃ (k : Fin m) (_ : k < i), ball_of k
    have hA_meas : ∀ i : Fin m, MeasurableSet (A i) := fun i =>
      isOpen_ball.measurableSet.diff
        (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => isOpen_ball.measurableSet)
    have hA_sub (i : Fin m) : A i ⊆ ball_of i := sdiff_subset
    have hA_disj : Pairwise (Function.onFun Disjoint A) := by
      intro i₁ i₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hy₂.2 (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨hlt, hA_sub i₁ hy₁⟩⟩)
      · exact hy₁.2 (mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨hlt, hA_sub i₂ hy₂⟩⟩)
    have hcov_A : closedBall (0 : V) R ⊆ ⋃ i : Fin m, A i := by
      intro y hy
      have hne : (Finset.univ.filter (fun i : Fin m => y ∈ ball_of i)).Nonempty := by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov_balls hy)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ : Fin m := (Finset.univ.filter (fun i : Fin m => y ∈ ball_of i)).min' hne
      have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      refine mem_iUnion.mpr ⟨i₀, hi₀_mem.2, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro k hk hky
      have hk_le : i₀ ≤ k := Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky⟩)
      exact not_le_of_gt hk hk_le
    have hU_compl : (μ : Measure V) (⋃ i : Fin m, A i)ᶜ ≤ ENNReal.ofReal ε :=
      (measure_mono (compl_subset_compl.mpr hcov_A)).trans hμR_compl
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((m : ℝ) / ε)
    let M₀ : ℕ := max M₁ 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hm_div_M₀ : (m : ℝ) / (M₀ : ℝ) < ε := by
      have h1 : (m : ℝ) / ε < (M₀ : ℝ) := lt_of_lt_of_le hM₁ (Nat.cast_le.mpr (le_max_left _ _))
      rw [div_lt_iff₀ hε_pos] at h1
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM₀_pos)]
      linarith
    let k : ℕ := M₀ - 1
    have hk_add : k + 1 = M₀ := Nat.sub_add_cancel hM₀_pos
    let cnt : Fin m → ℕ := fun i => Nat.floor ((M₀ : ℝ) * ((μ : Measure V) (A i)).toReal)
    have hsum_A_le_one : (∑ i : Fin m, ((μ : Measure V) (A i)).toReal) ≤ 1 := by
      have hsum_enn : (∑ i : Fin m, (μ : Measure V) (A i)) ≤ 1 := by
        rw [← measure_biUnion_finset (fun i _ j _ hij => hA_disj hij) (fun i _ => hA_meas i)]
        exact prob_le_one
      have hsum_toReal : ∑ i : Fin m, ((μ : Measure V) (A i)).toReal =
          (∑ i : Fin m, (μ : Measure V) (A i)).toReal := by
        rw [← ENNReal.toReal_sum]
        intro i _
        exact measure_ne_top _ _
      rw [hsum_toReal]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_enn)
    have hsum_cnt_le : ∑ i : Fin m, cnt i ≤ M₀ := by
      have hle_real : ((∑ i : Fin m, cnt i : ℕ) : ℝ) ≤ (M₀ : ℝ) := by
        calc
          ((∑ i : Fin m, cnt i : ℕ) : ℝ) = ∑ i : Fin m, (cnt i : ℝ) := by push_cast; rfl
          _ ≤ ∑ i : Fin m, (M₀ : ℝ) * ((μ : Measure V) (A i)).toReal :=
            Finset.sum_le_sum fun i _ =>
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
          _ = (M₀ : ℝ) * ∑ i : Fin m, ((μ : Measure V) (A i)).toReal := by rw [← Finset.mul_sum]
          _ ≤ (M₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_A_le_one (Nat.cast_nonneg _)
          _ = (M₀ : ℝ) := mul_one _
      exact_mod_cast hle_real
    let rem : ℕ := M₀ - ∑ i : Fin m, cnt i
    let L : List ℕ :=
      (List.finRange m).flatMap (fun i => List.replicate (cnt i) (cIdx i)) ++
        List.replicate rem (cIdx ⟨0, hm_pos⟩)
    have hL_len : L.length = k + 1 := by
      rw [show L = (List.finRange m).flatMap (fun i => List.replicate (cnt i) (cIdx i)) ++
          List.replicate rem (cIdx ⟨0, hm_pos⟩) from rfl,
        List.length_append, List.length_flatMap, List.length_replicate]
      have hsum : (List.map (fun i => (List.replicate (cnt i) (cIdx i)).length) (List.finRange m)).sum =
          ∑ i : Fin m, cnt i := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        simp [List.length_replicate]
      rw [hsum]
      omega
    let idx : Fin (k + 1) → ℕ := fun t => L[t.1]'(t.2.trans_eq hL_len.symm)
    let ν : ProbabilityMeasure V := S ⟨k, idx⟩
    have hcount_in (T : Set V) :
        ((∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0 : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun t : Fin (k + 1) => denseSeq V (idx t) ∈ T)).card : ℝ) := by
      classical
      let w : ℕ → ℕ := fun j => if denseSeq V j ∈ T then 1 else 0
      have hsum_L : (L.map w).sum =
          (Finset.univ.filter (fun t : Fin (k + 1) => denseSeq V (idx t) ∈ T)).card := by
        have hfin_eq : (L.map w).sum = ∑ t : Fin L.length, w (L[t.1]) := by
          simp
        rw [hfin_eq]
        have hcast : ∑ t : Fin L.length, w (L[t.1]) = ∑ t : Fin (k + 1), w (idx t) :=
          Fintype.sum_equiv (Fin.castOrderIso hL_len).toEquiv _ _ fun _ => rfl
        rw [hcast, Finset.card_filter]
      have hsum_L_ge : (∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0) ≤ (L.map w).sum := by
        have hmap_fm : ∀ (l : List (Fin m)) (f : Fin m → List ℕ),
            ((l.flatMap f).map w).sum = (l.map (fun i => ((f i).map w).sum)).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a t ih => simp [ih, List.sum_append]
        rw [show L = (List.finRange m).flatMap (fun i => List.replicate (cnt i) (cIdx i)) ++
            List.replicate rem (cIdx ⟨0, hm_pos⟩) from rfl,
          List.map_append, List.sum_append, hmap_fm]
        have hsub : (List.map (fun z => (List.map w (List.replicate (cnt z) (cIdx z))).sum)
            (List.finRange m)).sum =
            ∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0 := by
          have h1 : ∀ i : Fin m, (List.map w (List.replicate (cnt i) (cIdx i))).sum =
              if denseSeq V (cIdx i) ∈ T then cnt i else 0 := fun i => by
            rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
            dsimp only [w]
            split_ifs <;> simp
          simp_rw [h1]
          rw [← List.ofFn_eq_map, List.sum_ofFn]
        omega
      exact_mod_cast hsum_L_ge.trans_eq hsum_L
    have hlp : levyProkhorovDist (μ : Measure V) (ν : Measure V) ≤ 3 * ε := by
      refine levyProkhorovDist_le_of_forall_le (μ : Measure V) (ν : Measure V)
        (by positivity) fun η B hη hB => ?_
      let I_B : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (A i ∩ B).Nonempty)
      have hB_cov : B ⊆ (⋃ i ∈ I_B, A i) ∪ (⋃ i : Fin m, A i)ᶜ := by
        intro y hy
        by_cases hyU : y ∈ ⋃ i : Fin m, A i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hyU
          exact Or.inl (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hi, hy⟩⟩) hi)
        · exact Or.inr hyU
      have hμB_le : (μ : Measure V) B ≤ (∑ i ∈ I_B, (μ : Measure V) (A i)) + ENNReal.ofReal ε := by
        calc
          (μ : Measure V) B ≤ (μ : Measure V) ((⋃ i ∈ I_B, A i) ∪ (⋃ i : Fin m, A i)ᶜ) :=
            measure_mono hB_cov
          _ ≤ (μ : Measure V) (⋃ i ∈ I_B, A i) + (μ : Measure V) (⋃ i : Fin m, A i)ᶜ :=
            measure_union_le _ _
          _ ≤ (∑ i ∈ I_B, (μ : Measure V) (A i)) + ENNReal.ofReal ε :=
            add_le_add (measure_biUnion_finset_le I_B A) hU_compl
      have hc_in_thick : ∀ i ∈ I_B, denseSeq V (cIdx i) ∈ Metric.thickening η B := by
        intro i hi
        obtain ⟨y, hyA, hyB⟩ := (Finset.mem_filter.mp hi).2
        have hdy : dist (denseSeq V (cIdx i)) y < 2 * ε := by
          simpa only [ball_of, mem_ball, dist_comm] using hA_sub i hyA
        exact mem_thickening_iff.mpr ⟨y, hyB, hdy.trans (by linarith)⟩
      have hν_thick : (∑ i ∈ I_B, ENNReal.ofReal ((cnt i : ℝ) / (M₀ : ℝ))) ≤
          (ν : Measure V) (Metric.thickening η B) := by
        let T : Set V := Metric.thickening η B
        have hT_meas : MeasurableSet T := isOpen_thickening.measurableSet
        have hν_apply : (ν : Measure V) T =
            ENNReal.ofReal (((Finset.univ.filter (fun t : Fin (k + 1) => denseSeq V (idx t) ∈ T)).card : ℝ) /
              (M₀ : ℝ)) := by
          have hM₀_coe : (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (M₀ : ℝ) := by
            rw [ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, ← hk_add]
            push_cast
            rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
              ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          change (((k : ℝ≥0) + 1)⁻¹ • ∑ t : Fin (k + 1), Measure.dirac (denseSeq V (idx t))) T = _
          simp only [FunLike.coe_smul, Pi.smul_apply, measure_finset_sum_apply,
            Measure.dirac_apply' _ hT_meas]
          rw [ENNReal.smul_def, smul_eq_mul,
            ENNReal.coe_inv (by positivity : (k : ℝ≥0) + 1 ≠ 0), hM₀_coe]
          have hsum_ind : (∑ t : Fin (k + 1), T.indicator (1 : V → ℝ≥0∞) (denseSeq V (idx t))) =
              ((Finset.univ.filter (fun t : Fin (k + 1) => denseSeq V (idx t) ∈ T)).card : ℝ≥0∞) := by
            classical
            have hitem : ∀ t : Fin (k + 1), T.indicator (1 : V → ℝ≥0∞) (denseSeq V (idx t)) =
                if denseSeq V (idx t) ∈ T then 1 else 0 := fun t => by simp [Set.indicator_apply]
            simp_rw [hitem, Finset.sum_boole]
          rw [hsum_ind]
          have hM₀_pos_r : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
          rw [ENNReal.ofReal_div_of_pos hM₀_pos_r]
          simp only [ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
        have hcnt_le_card : (∑ i ∈ I_B, (cnt i : ℝ)) / (M₀ : ℝ) ≤
            ((Finset.univ.filter (fun t : Fin (k + 1) => denseSeq V (idx t) ∈ T)).card : ℝ) / (M₀ : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hle_all : (∑ i ∈ I_B, cnt i) ≤ ∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0 := by
            calc
              (∑ i ∈ I_B, cnt i) = ∑ i ∈ I_B, (if denseSeq V (cIdx i) ∈ T then cnt i else 0) :=
                Finset.sum_congr rfl fun i hi => by
                  split_ifs with h
                  · rfl
                  · exact absurd (hc_in_thick i hi) h
              _ ≤ ∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hle_r : ((∑ i ∈ I_B, cnt i : ℕ) : ℝ) ≤
              ((∑ i : Fin m, if denseSeq V (cIdx i) ∈ T then cnt i else 0 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hle_all
          simpa only [Nat.cast_sum] using hle_r.trans (hcount_in T)
        rw [hν_apply, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div]
        exact ENNReal.ofReal_le_ofReal hcnt_le_card
      have hsum_real_le : (∑ i ∈ I_B, (μ : Measure V) (A i)) ≤
          (∑ i ∈ I_B, ENNReal.ofReal ((cnt i : ℝ) / (M₀ : ℝ))) + ENNReal.ofReal ε := by
        have hpt (i : Fin m) : ((μ : Measure V) (A i)).toReal ≤ (cnt i : ℝ) / (M₀ : ℝ) + 1 / (M₀ : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((M₀ : ℝ) * ((μ : Measure V) (A i)).toReal)
          have hM₀_r : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
          exact le_of_lt (by
            rw [← add_div, lt_div_iff₀ hM₀_r, mul_comm (((μ : Measure V) (A i)).toReal) _]
            exact hfl)
        have hcard_le : (I_B.card : ℝ) / (M₀ : ℝ) ≤ ε :=
          (div_le_div_of_nonneg_right
            (by exact_mod_cast I_B.card_le_univ.trans_eq (Fintype.card_fin m))
            (Nat.cast_nonneg _)).trans hm_div_M₀.le
        have hsum_r : (∑ i ∈ I_B, ((μ : Measure V) (A i)).toReal) ≤
            (∑ i ∈ I_B, (cnt i : ℝ) / (M₀ : ℝ)) + ε := by
          calc
            (∑ i ∈ I_B, ((μ : Measure V) (A i)).toReal)
                ≤ ∑ i ∈ I_B, ((cnt i : ℝ) / (M₀ : ℝ) + 1 / (M₀ : ℝ)) :=
              Finset.sum_le_sum fun i _ => hpt i
            _ = (∑ i ∈ I_B, (cnt i : ℝ) / (M₀ : ℝ)) + (I_B.card : ℝ) / (M₀ : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ (∑ i ∈ I_B, (cnt i : ℝ) / (M₀ : ℝ)) + ε := add_le_add le_rfl hcard_le
        have hl_eq : ∑ i ∈ I_B, (μ : Measure V) (A i) =
            ENNReal.ofReal (∑ i ∈ I_B, ((μ : Measure V) (A i)).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [hl_eq]
        calc
          ENNReal.ofReal (∑ i ∈ I_B, ((μ : Measure V) (A i)).toReal)
              ≤ ENNReal.ofReal ((∑ i ∈ I_B, (cnt i : ℝ) / (M₀ : ℝ)) + ε) :=
            ENNReal.ofReal_le_ofReal hsum_r
          _ = ENNReal.ofReal (∑ i ∈ I_B, (cnt i : ℝ) / (M₀ : ℝ)) + ENNReal.ofReal ε :=
            ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity) hε_pos.le
          _ = (∑ i ∈ I_B, ENNReal.ofReal ((cnt i : ℝ) / (M₀ : ℝ))) + ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      calc
        (μ : Measure V) B ≤ (∑ i ∈ I_B, (μ : Measure V) (A i)) + ENNReal.ofReal ε := hμB_le
        _ ≤ (∑ i ∈ I_B, ENNReal.ofReal ((cnt i : ℝ) / (M₀ : ℝ))) + ENNReal.ofReal ε + ENNReal.ofReal ε :=
          add_le_add hsum_real_le le_rfl
        _ ≤ (ν : Measure V) (Metric.thickening η B) + ENNReal.ofReal (2 * ε) := by
          rw [add_assoc, ← ENNReal.ofReal_add hε_pos.le hε_pos.le, show ε + ε = 2 * ε by ring]
          exact add_le_add hν_thick le_rfl
        _ ≤ (ν : Measure V) (Metric.thickening η B) + ENNReal.ofReal η :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    refine ⟨⟨k, idx⟩, ?_⟩
    have hd : dist x (LevyProkhorov.ofMeasure ν) =
        levyProkhorovDist (μ : Measure V) (ν : Measure V) := by
      simpa only using LevyProkhorov.dist_probabilityMeasure_def x (LevyProkhorov.ofMeasure ν)
    rw [hd]
    have hε4 : ε ≤ δ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    exact hlp.trans_lt (by linarith)
  refine ⟨range S, countable_range S, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hU_ne
  obtain ⟨μ₀, hμ₀⟩ := hU_ne
  let h := LevyProkhorov.probabilityMeasureHomeomorph (Ω := V)
  have hU'_open : IsOpen (h.symm ⁻¹' U) := hU.preimage h.continuous_invFun
  have hμ₀' : h μ₀ ∈ h.symm ⁻¹' U := by simpa [h] using hμ₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU'_open (h μ₀) hμ₀'
  obtain ⟨p, hp⟩ := hdense_lp (h μ₀) hδ_pos
  have hp_mem : S p ∈ U := by
    have : LevyProkhorov.ofMeasure (S p) ∈ Metric.ball (h μ₀) δ := by
      rwa [Metric.mem_ball, dist_comm]
    exact hδ_sub this
  exact ⟨S p, hp_mem, mem_range_self p⟩

/-- The Giry measurable space on `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` contains every
weakly open set (for every `d : ℕ`, including `d = 0`). -/
theorem opensMeasurableSpace_probabilityMeasure : OpensMeasurableSpace (ProbabilityMeasure V) := by
  refine ⟨MeasurableSpace.generateFrom_le fun U hU => ?_⟩
  let _ : MetricSpace (ProbabilityMeasure V) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure V)
  have _ : SeparableSpace (ProbabilityMeasure V) := separableSpace_probabilityMeasure
  have _ : SecondCountableTopology (ProbabilityMeasure V) :=
    UniformSpace.secondCountable_of_separable (ProbabilityMeasure V)
  let T : (V →ᵇ ℝ≥0) → ProbabilityMeasure V → ℝ≥0 := fun f μ =>
    μ.toFiniteMeasure.testAgainstNN f
  have hT_cont (f : V →ᵇ ℝ≥0) : Continuous (T f) :=
    ProbabilityMeasure.continuous_testAgainstNN_eval f
  have hT_meas (f : V →ᵇ ℝ≥0) : Measurable (T f) := by
    have hl : Measurable (fun μ : ProbabilityMeasure V => ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure V)) :=
      (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        measurable_subtype_coe
    exact hl.ennreal_toNNReal
  let IsBasic (B : Set (ProbabilityMeasure V)) : Prop :=
    ∃ (S : Finset (V →ᵇ ℝ≥0)) (O : (V →ᵇ ℝ≥0) → Set ℝ≥0),
      (∀ f ∈ S, IsOpen (O f)) ∧ B = ⋂ f ∈ S, T f ⁻¹' O f
  have hB_open {B : Set (ProbabilityMeasure V)} (hB : IsBasic B) : IsOpen B := by
    rcases hB with ⟨S, O, hO, rfl⟩
    exact isOpen_biInter_finset fun f hf => (hO f hf).preimage (hT_cont f)
  have hB_meas {B : Set (ProbabilityMeasure V)} (hB : IsBasic B) : MeasurableSet B := by
    rcases hB with ⟨S, O, hO, rfl⟩
    exact Finset.measurableSet_biInter S fun f hf =>
      (hO f hf).measurableSet.preimage (hT_meas f)
  let Cov : Set (Set (ProbabilityMeasure V)) := {B | IsBasic B ∧ B ⊆ U}
  have hCov_eq : ⋃₀ Cov = U := by
    refine Subset.antisymm (sUnion_subset fun _ h => h.2) fun μ hμU => ?_
    let F : Filter (ProbabilityMeasure V) :=
      ⨅ f : V →ᵇ ℝ≥0, Filter.comap (T f) (𝓝 (T f μ))
    have hF_tend : Tendsto id F (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
      intro f
      have htf : Tendsto (T f) F (𝓝 (T f μ)) := tendsto_iInf' f tendsto_comap
      have heq (ν : ProbabilityMeasure V) :
          (T f ν : ℝ≥0∞) = ∫⁻ y, (f y : ℝ≥0∞) ∂(ν : Measure V) := by
        change ((∫⁻ y, (f y : ℝ≥0∞) ∂(ν : Measure V)).toNNReal : ℝ≥0∞) = _
        exact ENNReal.coe_toNNReal (f.lintegral_lt_top_of_nnreal (ν : Measure V)).ne
      have hcoe : Tendsto (fun a => (T f a : ℝ≥0∞)) F (𝓝 (T f μ : ℝ≥0∞)) :=
        (ENNReal.tendsto_coe (a := T f μ)).mpr htf
      simpa only [heq, id_eq] using hcoe
    have hUF : U ∈ F := hF_tend (hU.mem_nhds hμU)
    rw [Filter.mem_iInf] at hUF
    rcases hUF with ⟨I, hI_fin, Vset, hVset, hsub⟩
    let S : Finset (V →ᵇ ℝ≥0) := hI_fin.toFinset
    have hO_ex : ∀ f : V →ᵇ ℝ≥0, ∃ O : Set ℝ≥0,
        (∀ hf : f ∈ S, IsOpen O ∧ T f μ ∈ O ∧ T f ⁻¹' O ⊆ Vset ⟨f, hI_fin.mem_toFinset.mp hf⟩) := by
      intro f
      by_cases hf : f ∈ S
      · have hfI : f ∈ I := hI_fin.mem_toFinset.mp hf
        obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp (hVset ⟨f, hfI⟩)
        obtain ⟨O, hO_sub, hO_open, hO_mem⟩ := _root_.mem_nhds_iff.mp hW_nhds
        exact ⟨O, fun _ => ⟨hO_open, hO_mem, (preimage_mono hO_sub).trans hW_sub⟩⟩
      · exact ⟨univ, fun h => False.elim (hf h)⟩
    choose O hO using hO_ex
    let B : Set (ProbabilityMeasure V) := ⋂ f ∈ S, T f ⁻¹' O f
    refine ⟨B, ⟨⟨S, O, fun f hf => (hO f hf).1, rfl⟩, ?_⟩, ?_⟩
    · refine Subset.trans (subset_iInter fun ⟨f, hfI⟩ => ?_) hsub.symm.subset
      exact (iInter₂_subset f (hI_fin.mem_toFinset.mpr hfI)).trans
        (hO f (hI_fin.mem_toFinset.mpr hfI)).2.2
    · exact mem_iInter₂.mpr fun f hf => (hO f hf).2.1
  obtain ⟨Tc, hTc_count, hTc_sub, hTc_eq⟩ := isOpen_sUnion_countable Cov fun _ h => hB_open h.1
  rw [← hCov_eq, ← hTc_eq]
  exact MeasurableSet.sUnion hTc_count fun B hB => hB_meas (hTc_sub hB).1

/-- `μ ↦ transportCost 2 μ ν` is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure V`. -/
theorem measurable_transportCost_two_left (ν : ProbabilityMeasure V) :
    Measurable (fun μ : ProbabilityMeasure V => transportCost 2 μ ν) := by
  have _ : OpensMeasurableSpace (ProbabilityMeasure V) := opensMeasurableSpace_probabilityMeasure
  exact (lowerSemicontinuous_transportCost_two_left ν).measurable

/-- `μ ↦ wasserstein 2 μ ν` is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure V`. -/
theorem measurable_wasserstein_two_left (ν : ProbabilityMeasure V) :
    Measurable (fun μ : ProbabilityMeasure V => wasserstein 2 μ ν) :=
  (measurable_transportCost_two_left ν).pow_const (1 / 2 : ℝ)

/-- Measurability of a kernel of `withDensity` probability measures into `ProbabilityMeasure V`. -/
theorem measurable_probabilityMeasure_withDensity {α : Type*} [MeasurableSpace α]
    {κ : Measure V} [SFinite κ] {h : α × V → ℝ} (hh : Measurable h)
    (hprob : ∀ x : α, IsProbabilityMeasure (κ.withDensity (fun v => ENNReal.ofReal (h (x, v))))) :
    Measurable (fun x : α =>
      (⟨κ.withDensity (fun v => ENNReal.ofReal (h (x, v))), hprob x⟩ : ProbabilityMeasure V)) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun x : α => (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) s) =
      fun x => ∫⁻ v, s.indicator (fun y => ENNReal.ofReal (h (x, y))) v ∂κ := by
    funext x
    rw [withDensity_apply _ hs, lintegral_indicator hs]
  rw [heq]
  have hind : Measurable (fun p : α × V => s.indicator (fun y => ENNReal.ofReal (h (p.1, y))) p.2) := by
    have hprod_eq : (fun p : α × V => s.indicator (fun y => ENNReal.ofReal (h (p.1, y))) p.2) =
        (univ ×ˢ s).indicator (fun p : α × V => ENNReal.ofReal (h p)) := by
      funext ⟨x, v⟩
      by_cases hv : v ∈ s <;> simp [hv]
    rw [hprod_eq]
    exact hh.ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  exact hind.lintegral_prod_right'

end WassersteinMeasurability

section SliceWeakGradient

attribute [local instance] phaseVolume_isAddHaarMeasure

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private def dyadicBox (k : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, (z i : ℝ) / (2 : ℝ) ^ k ≤ y i ∧ y i < ((z i : ℝ) + 1) / (2 : ℝ) ^ k}

private lemma measurableSet_dyadicBox (k : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (dyadicBox k z : Set V) := by
  have heq : (dyadicBox k z : Set V) = ⋂ i : Fin d,
      ({y : V | (z i : ℝ) / (2 : ℝ) ^ k ≤ y.ofLp i} ∩
        {y : V | y.ofLp i < ((z i : ℝ) + 1) / (2 : ℝ) ^ k}) := by
    ext y; simp [dyadicBox]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i).measurable
  · exact measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const

private noncomputable def dyadicCorner (k : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => (z i : ℝ) / (2 : ℝ) ^ k)

private lemma mem_dyadicBox_corner (k : ℕ) (z : Fin d → ℤ) :
    (dyadicCorner k z : V) ∈ (dyadicBox k z : Set V) := by
  intro i
  simp only [dyadicCorner]
  constructor
  · exact le_rfl
  · refine div_lt_div_of_pos_right ?_ (by positivity)
    linarith

private lemma dist_dyadicBox_le {k : ℕ} {z : Fin d → ℤ} {y : V}
    (hy : y ∈ (dyadicBox k z : Set V)) :
    ‖y - dyadicCorner k z‖ ≤ Real.sqrt d / (2 : ℝ) ^ k := by
  have hsq : ‖y - dyadicCorner k z‖ ^ 2 ≤ (d : ℝ) * (1 / (2 : ℝ) ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖(y - dyadicCorner k z) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / (2 : ℝ) ^ k) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hy i
        have hcoord : (y - dyadicCorner k z) i = y i - (z i : ℝ) / (2 : ℝ) ^ k := rfl
        rw [hcoord, Real.norm_eq_abs]
        have h0 : 0 ≤ y i - (z i : ℝ) / (2 : ℝ) ^ k := sub_nonneg.mpr hi.1
        have hlt : y i - (z i : ℝ) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k := by
          rw [add_div] at hi
          linarith [hi.2]
        rw [abs_of_nonneg h0]
        nlinarith
      _ = (d : ℝ) * (1 / (2 : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhs : (Real.sqrt d / (2 : ℝ) ^ k) ^ 2 = (d : ℝ) * (1 / (2 : ℝ) ^ k) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  rw [← hrhs] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma exists_dyadicBox_mem (k : ℕ) (y : V) :
    ∃ z : Fin d → ℤ, y ∈ (dyadicBox k z : Set V) := by
  refine ⟨fun i => Int.floor (y i * (2 : ℝ) ^ k), fun i => ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  constructor
  · rw [div_le_iff₀ h2]
    exact Int.floor_le (y i * (2 : ℝ) ^ k)
  · rw [lt_div_iff₀ h2]
    exact Int.lt_floor_add_one (y i * (2 : ℝ) ^ k)

private noncomputable def dyadicStep (k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) (y : V) : ℝ :=
  ∑ z ∈ c.support, (c z : ℝ) * (dyadicBox k z : Set V).indicator (fun _ => (1 : ℝ)) y

private lemma measurable_dyadicStep (k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) :
    Measurable (dyadicStep k c : V → ℝ) :=
  Finset.measurable_sum _ fun z _ =>
    measurable_const.mul (measurable_const.indicator (measurableSet_dyadicBox k z))

private lemma hasCompactSupport_dyadicStep (k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) :
    HasCompactSupport (dyadicStep k c : V → ℝ) := by
  let f : (Fin d → ℤ) → ℝ := fun z => ‖(dyadicCorner k z : V)‖ + Real.sqrt d / (2 : ℝ) ^ k
  let R : ℝ := ∑ z ∈ c.support, f z
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) R) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  rw [not_le] at hlt
  apply hy
  dsimp only [dyadicStep]
  refine Finset.sum_eq_zero fun z hz => ?_
  have hnot : y ∉ (dyadicBox k z : Set V) := by
    intro hmem
    have hbd : ‖y‖ ≤ ‖y - dyadicCorner k z‖ + ‖(dyadicCorner k z : V)‖ := norm_le_norm_sub_add _ _
    have hd := dist_dyadicBox_le hmem
    have hterm_le : f z ≤ R :=
      Finset.single_le_sum (f := f) (fun _ _ => by dsimp [f]; positivity) hz
    dsimp [f] at hterm_le
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma integrable_dyadicStep (k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) :
    Integrable (dyadicStep k c : V → ℝ) (volume : Measure V) := by
  let R : ℝ := ∑ z ∈ c.support, (‖(dyadicCorner k z : V)‖ + Real.sqrt d / (2 : ℝ) ^ k)
  let C : ℝ := ∑ z ∈ c.support, |(c z : ℝ)|
  have hsupp : Function.support (dyadicStep k c : V → ℝ) ⊆ closedBall (0 : V) R := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    rw [not_le] at hlt
    apply hy
    dsimp only [dyadicStep]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hnot : y ∉ (dyadicBox k z : Set V) := by
      intro hmem
      have hbd : ‖y‖ ≤ ‖y - dyadicCorner k z‖ + ‖(dyadicCorner k z : V)‖ := norm_le_norm_sub_add _ _
      have hd := dist_dyadicBox_le hmem
      have hterm_le : ‖(dyadicCorner k z : V)‖ + Real.sqrt d / (2 : ℝ) ^ k ≤ R :=
        Finset.single_le_sum (f := fun w => ‖(dyadicCorner k w : V)‖ + Real.sqrt d / (2 : ℝ) ^ k)
          (fun _ _ => by positivity) hz
      linarith
    simp [Set.indicator_of_notMem hnot]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine ((integrableOn_const (C := C) (hs := measure_closedBall_lt_top.ne)) :
      IntegrableOn (fun _ : V => C) (closedBall (0 : V) R) volume).mono'
    (measurable_dyadicStep k c).aestronglyMeasurable.restrict ?_
  refine Eventually.of_forall fun y => ?_
  dsimp only [dyadicStep]
  calc
    ‖∑ z ∈ c.support, (c z : ℝ) * (dyadicBox k z : Set V).indicator (fun _ => (1 : ℝ)) y‖
        ≤ ∑ z ∈ c.support, ‖(c z : ℝ) * (dyadicBox k z : Set V).indicator (fun _ => (1 : ℝ)) y‖ :=
      norm_sum_le _ _
    _ ≤ C := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [norm_mul, Real.norm_eq_abs]
      by_cases hy : y ∈ (dyadicBox k z : Set V) <;> simp [hy]

private noncomputable def dyadicTest (m k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) (v : V) : ℝ :=
  (stdMollifier d (1 / ((m : ℝ) + 1)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (dyadicStep k c : V → ℝ)) v

private lemma hasCompactSupport_stdMollifier {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (stdMollifier d ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ε) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  rw [not_le] at hlt
  exact hy (stdMollifier_eq_zero_of_norm_ge hε hlt.le)

private lemma dyadicTest_contDiff (m k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) :
    ContDiff ℝ ∞ (dyadicTest m k c : V → ℝ) := by
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hρ_hc : HasCompactSupport (stdMollifier d (1 / ((m : ℝ) + 1))) :=
    hasCompactSupport_stdMollifier hm_pos
  exact hρ_hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (stdMollifier_contDiff (d := d) (1 / ((m : ℝ) + 1)))
    (integrable_dyadicStep k c).locallyIntegrable

private lemma dyadicTest_hasCompactSupport (m k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) :
    HasCompactSupport (dyadicTest m k c : V → ℝ) := by
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact (hasCompactSupport_stdMollifier hm_pos).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_dyadicStep k c)

private lemma tsupport_convolution_lsmul_subset {f g : V → ℝ} {R₁ R₂ : ℝ}
    (hf : ∀ x, R₁ < ‖x‖ → f x = 0) (hg : ∀ x, R₂ < ‖x‖ → g x = 0) :
    ∀ v : V, R₁ + R₂ < ‖v‖ →
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) v = 0 := by
  intro v hv
  have hzero : (fun y : V => ContinuousLinearMap.lsmul ℝ ℝ (f y) (g (v - y))) = 0 := by
    funext y
    by_cases hy : R₁ < ‖y‖
    · simp [hf y hy]
    · rw [not_lt] at hy
      have hvy : R₂ < ‖v - y‖ := by
        have htri : ‖v‖ ≤ ‖v - y‖ + ‖y‖ := norm_le_norm_sub_add v y
        linarith
      simp [hg (v - y) hvy]
  change (∫ y : V, ContinuousLinearMap.lsmul ℝ ℝ (f y) (g (v - y))) = 0
  rw [hzero]
  exact integral_zero V ℝ

private lemma norm_convolution_lsmul_le_norm_sub {k : V → ℝ} {f g : V → ℝ}
    (hk_nn : ∀ y, 0 ≤ k y) (hk_int : Integrable k) (hk_mass : ∫ y : V, k y = 1)
    (hf : Continuous f) (hg : Continuous g) (hcf : HasCompactSupport k)
    (_hf_hc : HasCompactSupport f) (_hg_hc : HasCompactSupport g)
    {δ : ℝ} (hδ : ∀ y : V, |f y - g y| ≤ δ) (v : V) :
    |(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) v - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) v| ≤ δ := by
  have hint_f : Integrable (fun y => k y * f (v - y)) :=
    (hcf.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hk_int.locallyIntegrable hf v).integrable.congr (Eventually.of_forall fun _ => rfl)
  have hint_g : Integrable (fun y => k y * g (v - y)) :=
    (hcf.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hk_int.locallyIntegrable hg v).integrable.congr (Eventually.of_forall fun _ => rfl)
  have hsub_eq : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) v - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) v =
      ∫ y : V, k y * (f (v - y) - g (v - y)) := by
    change (∫ y : V, k y * f (v - y)) - (∫ y : V, k y * g (v - y)) = _
    rw [← integral_sub hint_f hint_g]
    congr 1; funext y; ring
  rw [hsub_eq]
  calc
    |∫ y : V, k y * (f (v - y) - g (v - y))|
        ≤ ∫ y : V, |k y * (f (v - y) - g (v - y))| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : V => k y * (f (v - y) - g (v - y)))
    _ ≤ ∫ y : V, k y * δ := by
      refine integral_mono ((hint_f.sub hint_g).congr (Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring) |>.norm) (hk_int.mul_const δ) fun y => ?_
      rw [abs_mul, abs_of_nonneg (hk_nn y)]
      exact mul_le_mul_of_nonneg_left (hδ _) (hk_nn y)
    _ = δ := by rw [integral_mul_const, hk_mass, one_mul]

private lemma norm_convolution_lsmul_step_sub_le {k : V → ℝ} {s : V → ℝ} {g : V → ℝ}
    (hk_nn : ∀ y, 0 ≤ k y) (hk_int : Integrable k) (hk_mass : ∫ y : V, k y = 1)
    (hs_meas : Measurable s) (hs_bd : ∃ C, ∀ y, |s y| ≤ C)
    (hg : Continuous g) (hcf : HasCompactSupport k)
    {δ : ℝ} (hδ : ∀ y : V, |s y - g y| ≤ δ) (v : V) :
    |(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] s) v - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) v| ≤ δ := by
  obtain ⟨Cs, hCs⟩ := hs_bd
  have hint_s : Integrable (fun y => k y * s (v - y)) := by
    refine (hk_int.norm.const_mul (max Cs 0)).mono' ?_ ?_
    · exact hk_int.aestronglyMeasurable.mul
        ((hs_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hCs (v - y)).trans (le_max_left _ _)) (abs_nonneg (k y))
  have hint_g : Integrable (fun y => k y * g (v - y)) :=
    (hcf.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hk_int.locallyIntegrable hg v).integrable.congr (Eventually.of_forall fun _ => rfl)
  have hsub_eq : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] s) v - (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) v =
      ∫ y : V, k y * (s (v - y) - g (v - y)) := by
    change (∫ y : V, k y * s (v - y)) - (∫ y : V, k y * g (v - y)) = _
    rw [← integral_sub hint_s hint_g]
    congr 1; funext y; ring
  rw [hsub_eq]
  calc
    |∫ y : V, k y * (s (v - y) - g (v - y))|
        ≤ ∫ y : V, |k y * (s (v - y) - g (v - y))| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : V => k y * (s (v - y) - g (v - y)))
    _ ≤ ∫ y : V, k y * δ := by
      refine integral_mono ((hint_s.sub hint_g).congr (Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring) |>.norm) (hk_int.mul_const δ) fun y => ?_
      rw [abs_mul, abs_of_nonneg (hk_nn y)]
      exact mul_le_mul_of_nonneg_left (hδ _) (hk_nn y)
    _ = δ := by rw [integral_mul_const, hk_mass, one_mul]

private lemma ae_slice_locallyIntegrable
    {u : P → ℝ} {G : P → V}
    (hu_loc : LocallyIntegrable u volume) (hG_loc : LocallyIntegrable G volume) :
    ∀ᵐ x : V ∂volume,
      LocallyIntegrableOn (fun v => u (x, v)) (⊤ : Opens V) volume ∧
        LocallyIntegrableOn (fun v => G (x, v)) (⊤ : Opens V) volume := by
  have hae_int (R : ℕ) : ∀ᵐ x : V ∂volume, x ∈ closedBall (0 : V) R →
      IntegrableOn (fun v => u (x, v)) (closedBall (0 : V) R) volume ∧
        IntegrableOn (fun v => G (x, v)) (closedBall (0 : V) R) volume := by
    have hcomp : IsCompact (closedBall (0 : V) R ×ˢ closedBall (0 : V) R) :=
      (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
    have hu_int : Integrable u ((volume.restrict (closedBall (0 : V) R)).prod
        (volume.restrict (closedBall (0 : V) R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hu_loc.integrableOn_isCompact hcomp
    have hG_int : Integrable G ((volume.restrict (closedBall (0 : V) R)).prod
        (volume.restrict (closedBall (0 : V) R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG_loc.integrableOn_isCompact hcomp
    have hu_sl := hu_int.prod_right_ae
    have hG_sl := hG_int.prod_right_ae
    rw [ae_restrict_iff' measurableSet_closedBall] at hu_sl hG_sl
    filter_upwards [hu_sl, hG_sl] with x hxu hxG hx_mem
    exact ⟨hxu hx_mem, hxG hx_mem⟩
  filter_upwards [ae_all_iff.mpr hae_int] with x hx
  have hloc_of : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E),
      (∀ R : ℕ, x ∈ closedBall (0 : V) R → IntegrableOn f (closedBall (0 : V) R) volume) →
      LocallyIntegrableOn f (⊤ : Opens V) volume := by
    intro E _ _ f hf
    rw [Opens.coe_top, locallyIntegrableOn_univ]
    intro y
    let R : ℕ := max (Nat.ceil ‖x‖) (Nat.ceil (‖y‖ + 1))
    have hxR : x ∈ closedBall (0 : V) R := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr (le_max_left _ _))
    have hnb : closedBall (0 : V) R ∈ 𝓝 y := by
      refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun z hz => ?_⟩
      rw [mem_closedBall_zero_iff]
      have htri : ‖z‖ ≤ ‖y‖ + 1 := by
        linarith [norm_le_norm_sub_add z y, dist_eq_norm z y, mem_ball.mp hz]
      exact htri.trans ((Nat.le_ceil (‖y‖ + 1)).trans (Nat.cast_le.mpr (le_max_right _ _)))
    exact ⟨closedBall (0 : V) R, hnb, hf R hxR⟩
  exact ⟨hloc_of (fun v => u (x, v)) (fun R hR => (hx R hR).1),
    hloc_of (fun v => G (x, v)) (fun R hR => (hx R hR).2)⟩

private lemma ae_slice_weakGradient_dyadic
    {u : P → ℝ} {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V) u G)
    (m k : ℕ) (c : (Fin d → ℤ) →₀ ℚ) (i : Fin d) :
    ∀ᵐ x : V ∂volume,
      (∫ v : V, u (x, v) * fderiv ℝ (dyadicTest m k c : V → ℝ) v (EuclideanSpace.basisFun (Fin d) ℝ i)) =
        -(∫ v : V, (dyadicTest m k c : V → ℝ) v *
          ⟪G (x, v), EuclideanSpace.basisFun (Fin d) ℝ i⟫) := by
  have hu_loc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp hG.1
  have hG_loc : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp hG.2.1
  let Φ : V → ℝ := dyadicTest m k c
  have hΦ_cd : ContDiff ℝ ∞ Φ := dyadicTest_contDiff m k c
  have hΦ_hc : HasCompactSupport Φ := dyadicTest_hasCompactSupport m k c
  let e : V := EuclideanSpace.basisFun (Fin d) ℝ i
  have hF : LocallyIntegrable
      (fun x : V => (∫ v : V, u (x, v) * fderiv ℝ Φ v e) + ∫ v : V, Φ v * ⟪G (x, v), e⟫)
      volume := by
    intro x₀
    obtain ⟨R₀, hR₀⟩ := hΦ_hc.isCompact.isBounded.subset_closedBall (0 : V)
    let R : ℝ := max (‖x₀‖ + 1) R₀
    have hnb : closedBall (0 : V) R ∈ 𝓝 x₀ := by
      refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun z hz => ?_⟩
      rw [mem_closedBall_zero_iff]
      have htri : ‖z‖ ≤ ‖x₀‖ + 1 := by
        linarith [norm_le_norm_sub_add z x₀, dist_eq_norm z x₀, mem_ball.mp hz]
      exact htri.trans (le_max_left _ _)
    refine ⟨closedBall (0 : V) R, hnb, ?_⟩
    obtain ⟨M₁, hM₁⟩ := hΦ_hc.isCompact.bddAbove_image
      ((hΦ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
    obtain ⟨M₂, hM₂⟩ := hΦ_hc.isCompact.bddAbove_image hΦ_cd.continuous.norm.continuousOn
    have hcomp_prod : IsCompact (closedBall (0 : V) R ×ˢ closedBall (0 : V) (max R₀ 0)) :=
      (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 (max R₀ 0))
    have hu_p : IntegrableOn (fun p : P => u p * fderiv ℝ Φ p.2 e)
        (closedBall (0 : V) R ×ˢ closedBall (0 : V) (max R₀ 0)) volume := by
      refine ((hu_loc.integrableOn_isCompact hcomp_prod).norm.const_mul (max M₁ 0)).mono' ?_ ?_
      · exact ((hu_loc.integrableOn_isCompact hcomp_prod).aestronglyMeasurable.mul
          ((((hΦ_cd.continuous_fderiv (by simp)).clm_apply
            continuous_const).comp continuous_snd).measurable.aestronglyMeasurable))
      · refine Eventually.of_forall fun p => ?_
        rw [norm_mul]
        have hfd_le : ‖fderiv ℝ Φ p.2 e‖ ≤ max M₁ 0 := by
          by_cases hp2 : p.2 ∈ tsupport Φ
          · exact (hM₁ ⟨p.2, hp2, rfl⟩).trans (le_max_left _ _)
          · have hloc : Φ =ᶠ[𝓝 p.2] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport Φ)ᶜ, (isClosed_tsupport Φ).isOpen_compl.mem_nhds hp2,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
            have hz0 : fderiv ℝ Φ p.2 = 0 := by simpa using hloc.fderiv_eq
            rw [hz0, zero_apply, norm_zero]
            exact le_max_right _ _
        calc
          ‖u p‖ * ‖fderiv ℝ Φ p.2 e‖ ≤ ‖u p‖ * max M₁ 0 :=
            mul_le_mul_of_nonneg_left hfd_le (norm_nonneg _)
          _ = max M₁ 0 * ‖u p‖ := mul_comm _ _
    have hG_p : IntegrableOn (fun p : P => Φ p.2 * ⟪G p, e⟫)
        (closedBall (0 : V) R ×ˢ closedBall (0 : V) (max R₀ 0)) volume := by
      refine ((hG_loc.integrableOn_isCompact hcomp_prod).norm.const_mul (max M₂ 0 * ‖e‖)).mono' ?_ ?_
      · exact ((hΦ_cd.continuous.comp continuous_snd).measurable.aestronglyMeasurable.mul
          ((hG_loc.integrableOn_isCompact hcomp_prod).aestronglyMeasurable.inner
            aestronglyMeasurable_const))
      · refine Eventually.of_forall fun p => ?_
        rw [norm_mul]
        have hφ_le : ‖Φ p.2‖ ≤ max M₂ 0 := by
          by_cases hp2 : p.2 ∈ tsupport Φ
          · exact (hM₂ ⟨p.2, hp2, rfl⟩).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hp2, norm_zero]
            exact le_max_right _ _
        have hin_le : ‖⟪G p, e⟫‖ ≤ ‖G p‖ * ‖e‖ := norm_inner_le_norm _ _
        calc
          ‖Φ p.2‖ * ‖⟪G p, e⟫‖ ≤ max M₂ 0 * (‖G p‖ * ‖e‖) :=
            mul_le_mul hφ_le hin_le (norm_nonneg _) (le_max_right M₂ 0)
          _ = max M₂ 0 * ‖e‖ * ‖G p‖ := by ring
    have hu_prod : Integrable (fun p : P => u p * fderiv ℝ Φ p.2 e)
        ((volume.restrict (closedBall (0 : V) R)).prod
          (volume.restrict (closedBall (0 : V) (max R₀ 0)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hu_p
    have hG_prod : Integrable (fun p : P => Φ p.2 * ⟪G p, e⟫)
        ((volume.restrict (closedBall (0 : V) R)).prod
          (volume.restrict (closedBall (0 : V) (max R₀ 0)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG_p
    have hu_x : Integrable (fun x : V => ∫ v in closedBall (0 : V) (max R₀ 0), u (x, v) * fderiv ℝ Φ v e)
        (volume.restrict (closedBall (0 : V) R)) := hu_prod.integral_prod_left
    have hG_x : Integrable (fun x : V => ∫ v in closedBall (0 : V) (max R₀ 0), Φ v * ⟪G (x, v), e⟫)
        (volume.restrict (closedBall (0 : V) R)) := hG_prod.integral_prod_left
    have hsub_u (x : V) :
        (∫ v in closedBall (0 : V) (max R₀ 0), u (x, v) * fderiv ℝ Φ v e) =
          ∫ v : V, u (x, v) * fderiv ℝ Φ v e := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      have hv_not : v ∉ tsupport Φ := fun hmem =>
        hv (closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hmem))
      have hloc : Φ =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport Φ)ᶜ, (isClosed_tsupport Φ).isOpen_compl.mem_nhds hv_not,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have hz0 : fderiv ℝ Φ v = 0 := by simpa using hloc.fderiv_eq
      simp [hz0]
    have hsub_G (x : V) :
        (∫ v in closedBall (0 : V) (max R₀ 0), Φ v * ⟪G (x, v), e⟫) =
          ∫ v : V, Φ v * ⟪G (x, v), e⟫ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      have hv_not : v ∉ tsupport Φ := fun hmem =>
        hv (closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hmem))
      simp [image_eq_zero_of_notMem_tsupport hv_not]
    exact (hu_x.congr (Eventually.of_forall hsub_u)).add (hG_x.congr (Eventually.of_forall hsub_G))
  have hzero : ∀ᵐ x : V ∂volume, x ∈ (⊤ : Opens V) →
      (∫ v : V, u (x, v) * fderiv ℝ Φ v e) + ∫ v : V, Φ v * ⟪G (x, v), e⟫ = 0 := by
    refine (⊤ : Opens V).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.locallyIntegrableOn _) ?_
    intro ψ hψ_cd hψ_hc _
    let Θ : P → ℝ := fun p => ψ p.1 * Φ p.2
    have hΘ_cd : ContDiff ℝ ∞ Θ := (hψ_cd.comp contDiff_fst).mul (hΦ_cd.comp contDiff_snd)
    have hΘ_hc : HasCompactSupport Θ := by
      obtain ⟨R₁, hR₁⟩ := hψ_hc.isCompact.isBounded.subset_closedBall (0 : V)
      obtain ⟨R₂, hR₂⟩ := hΦ_hc.isCompact.isBounded.subset_closedBall (0 : V)
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : V) R₁).prod (isCompact_closedBall (0 : V) R₂)) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have h1 : ψ p.1 ≠ 0 := fun h0 => hp (by simp [Θ, h0])
      have h2 : Φ p.2 ≠ 0 := fun h0 => hp (by simp [Θ, h0])
      exact ⟨hR₁ (subset_tsupport _ h1), hR₂ (subset_tsupport _ h2)⟩
    let θ_test : 𝓓((⊤ : Opens P), ℝ) := ⟨Θ, hΘ_cd, hΘ_hc, subset_univ _⟩
    have hfd (x v : V) : fderiv ℝ Θ (x, v) (ContinuousLinearMap.inr ℝ V V e) =
        ψ x * fderiv ℝ Φ v e := by
      have hslice : HasFDerivAt (fun y : V => Θ (x, y))
          ((fderiv ℝ Θ (x, v)).comp (ContinuousLinearMap.inr ℝ V V)) v :=
        (hΘ_cd.differentiable (by simp) (x, v)).hasFDerivAt.comp v
          ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
      have hslice2 : HasFDerivAt (fun y : V => ψ x * Φ y)
          (ψ x • fderiv ℝ Φ v) v :=
        (hΦ_cd.differentiable (by simp) v).hasFDerivAt.const_mul (ψ x)
      have heq_fn : (fun y : V => Θ (x, y)) = (fun y : V => ψ x * Φ y) := rfl
      rw [heq_fn] at hslice
      have hcon := hslice.unique hslice2
      simpa only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
        using congrFun (congrArg DFunLike.coe hcon) e
    have ht_int := hG.test_integrable θ_test e
    have hweak := hG.2.2 θ_test e
    simp only [Opens.coe_top, Measure.restrict_univ, integrableOn_univ] at ht_int hweak
    have ht1 : Integrable (fun p : P => u p * (ψ p.1 * fderiv ℝ Φ p.2 e))
        ((volume : Measure V).prod (volume : Measure V)) := by
      rw [← Measure.volume_eq_prod]
      exact ht_int.1.congr (Eventually.of_forall fun ⟨x, v⟩ => by
        change u (x, v) * fderiv ℝ Θ (x, v) (ContinuousLinearMap.inr ℝ V V e) = _
        rw [hfd x v])
    have ht2 : Integrable (fun p : P => (ψ p.1 * Φ p.2) * ⟪G p, e⟫)
        ((volume : Measure V).prod (volume : Measure V)) := by
      rw [← Measure.volume_eq_prod]
      exact ht_int.2
    have hsum_eq : (∫ p : P, u p * (ψ p.1 * fderiv ℝ Φ p.2 e) + (ψ p.1 * Φ p.2) * ⟪G p, e⟫) = 0 := by
      have h1 : (∫ p : P, u p * fderiv ℝ θ_test p (ContinuousLinearMap.inr ℝ V V e)) =
          ∫ p : P, u p * (ψ p.1 * fderiv ℝ Φ p.2 e) :=
        integral_congr_ae (Eventually.of_forall fun ⟨x, v⟩ => by
          change u (x, v) * fderiv ℝ Θ (x, v) (ContinuousLinearMap.inr ℝ V V e) = _
          rw [hfd x v])
      rw [h1] at hweak
      rw [integral_add (by rwa [Measure.volume_eq_prod]) (by rwa [Measure.volume_eq_prod])]
      change _ + ∫ p : P, θ_test p * ⟪G p, e⟫ = 0
      rw [hweak]
      ring
    have hadd_int : Integrable (fun p : P => u p * (ψ p.1 * fderiv ℝ Φ p.2 e) + (ψ p.1 * Φ p.2) * ⟪G p, e⟫)
        ((volume : Measure V).prod (volume : Measure V)) :=
      ht1.add ht2
    rw [Measure.volume_eq_prod, integral_prod _ hadd_int] at hsum_eq
    rw [← hsum_eq]
    refine integral_congr_ae ?_
    filter_upwards [ht1.prod_right_ae, ht2.prod_right_ae] with x hx1 hx2
    rw [smul_eq_mul]
    by_cases hψx : ψ x = 0
    · simp [hψx]
    · have hx1' : Integrable (fun v : V => u (x, v) * fderiv ℝ Φ v e) volume := by
        have := hx1.const_mul (ψ x)⁻¹
        refine this.congr (Eventually.of_forall fun v => ?_)
        dsimp only; field_simp [hψx]
      have hx2' : Integrable (fun v : V => Φ v * ⟪G (x, v), e⟫) volume := by
        have := hx2.const_mul (ψ x)⁻¹
        refine this.congr (Eventually.of_forall fun v => ?_)
        dsimp only; field_simp [hψx]
      rw [mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only; ring
      · exact hx1'.const_mul (ψ x)
      · exact hx2'.const_mul (ψ x)
  filter_upwards [hzero] with x hx
  exact add_eq_zero_iff_eq_neg.mp (hx (mem_univ x))

private lemma approx_testFunction_by_dyadicTest
    (φ : 𝓓((⊤ : Opens V), ℝ)) {R : ℝ} (hR_nn : 0 ≤ R)
    (hφ_supp : tsupport (φ : V → ℝ) ⊆ closedBall (0 : V) R)
    (i : Fin d) (n : ℕ) :
    ∃ (m k : ℕ) (c : (Fin d → ℤ) →₀ ℚ),
      (∀ v : V, max (Real.sqrt d * (R + 4) + 1) (R + 1) + 1 < ‖v‖ →
        (dyadicTest m k c : V → ℝ) v = 0) ∧
      (∀ v : V, |(dyadicTest m k c : V → ℝ) v - φ v| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ v : V, |fderiv ℝ (dyadicTest m k c : V → ℝ) v (EuclideanSpace.basisFun (Fin d) ℝ i) -
        fderiv ℝ φ v (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤ 1 / ((n : ℝ) + 1)) := by
  let e : V := EuclideanSpace.basisFun (Fin d) ℝ i
  let B₀ : ℝ := max (Real.sqrt d * (R + 4) + 1) (R + 1)
  let B_R : ℝ := B₀ + 1
  have hB₀_nn : 0 ≤ B₀ := le_trans (by linarith) (le_max_right _ _)
  have hR1_le : R + 1 ≤ B₀ := le_max_right _ _
  have hsq_le : Real.sqrt d * (R + 4) + 1 ≤ B₀ := le_max_left _ _
  have hφ_uc : UniformContinuousOn (φ : V → ℝ) (closedBall (0 : V) (B_R + 1)) :=
    (isCompact_closedBall (0 : V) (B_R + 1)).uniformContinuousOn_of_continuous
      φ.contDiff.continuous.continuousOn
  have hfd_cont : Continuous (fun v : V => fderiv ℝ φ v e) :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hfd_uc : UniformContinuousOn (fun v : V => fderiv ℝ φ v e) (closedBall (0 : V) (B_R + 1)) :=
    (isCompact_closedBall (0 : V) (B_R + 1)).uniformContinuousOn_of_continuous
      hfd_cont.continuousOn
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  rw [Metric.uniformContinuousOn_iff] at hφ_uc hfd_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hφ_uc (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hfd_uc (ε / 2) (by linarith)
  let η : ℝ := min 1 (min δ₁ δ₂)
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη_pos
  let rm : ℝ := 1 / ((m : ℝ) + 1)
  have hrm_pos : 0 < rm := by positivity
  have hrm_lt : rm < η := hm
  have hrm_le1 : rm ≤ 1 := hrm_lt.le.trans (min_le_left _ _)
  let ρ : V → ℝ := stdMollifier d rm
  have hρ_nn : ∀ y, 0 ≤ ρ y := stdMollifier_nonneg hrm_pos
  have hρ_int : Integrable ρ := integrable_stdMollifier hrm_pos
  have hρ_mass : ∫ y : V, ρ y = 1 := integral_stdMollifier_eq_one hrm_pos
  have hρ_hc : HasCompactSupport ρ := hasCompactSupport_stdMollifier hrm_pos
  have hρ_cd : ContDiff ℝ ∞ ρ := stdMollifier_contDiff rm
  have hρ_supp : ∀ y : V, rm < ‖y‖ → ρ y = 0 := fun y hy =>
    stdMollifier_eq_zero_of_norm_ge hrm_pos hy.le
  have hφ_cd1 : ContDiff ℝ 1 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_int : Integrable (φ : V → ℝ) :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hmoll_bd (v : V) : |(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v - φ v| ≤ ε / 2 := by
    have h1 : Integrable (fun y : V => ρ y * φ (v - y)) :=
      (hρ_hc.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hρ_int.locallyIntegrable φ.contDiff.continuous v).integrable.congr
        (Eventually.of_forall fun _ => rfl)
    have hint : Integrable (fun y : V => ρ y * (φ (v - y) - φ v)) :=
      (h1.sub (hρ_int.mul_const (φ v))).congr
        (Eventually.of_forall fun y => by dsimp only [Pi.sub_apply]; ring)
    have heq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v - φ v =
        ∫ y : V, ρ y * (φ (v - y) - φ v) := by
      have h1' : (∫ y : V, ρ y * φ (v - y)) - φ v =
          (∫ y : V, ρ y * φ (v - y)) - ∫ y : V, ρ y * φ v := by
        rw [integral_mul_const, hρ_mass, one_mul]
      change (∫ y : V, ρ y * φ (v - y)) - φ v = _
      rw [h1', ← integral_sub h1 (hρ_int.mul_const (φ v))]
      congr 1; funext y; ring
    rw [heq]
    calc
      |∫ y : V, ρ y * (φ (v - y) - φ v)|
          ≤ ∫ y : V, |ρ y * (φ (v - y) - φ v)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : V => ρ y * (φ (v - y) - φ v))
      _ ≤ ∫ y : V, ρ y * (ε / 2) := by
        refine integral_mono hint.norm (hρ_int.mul_const (ε / 2)) fun y => ?_
        rw [abs_mul, abs_of_nonneg (hρ_nn y)]
        by_cases hy : rm < ‖y‖
        · simp [hρ_supp y hy]
        · rw [not_lt] at hy
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
          by_cases hv : ‖v‖ ≤ B_R
          · have hv_mem : v ∈ closedBall (0 : V) (B_R + 1) := by
              rw [mem_closedBall_zero_iff]; linarith
            have hvy_mem : v - y ∈ closedBall (0 : V) (B_R + 1) := by
              rw [mem_closedBall_zero_iff]
              have htri : ‖v - y‖ ≤ ‖v‖ + ‖y‖ := norm_sub_le v y
              linarith
            have hdist : dist (v - y) v < δ₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_lt (hrm_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            exact (hδ₁ (v - y) hvy_mem v hv_mem hdist).le
          · rw [not_le] at hv
            have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm =>
              (not_le_of_gt (by linarith [hR1_le])) (mem_closedBall_zero_iff.mp (hφ_supp hm))
            have hvy_not : v - y ∉ tsupport (φ : V → ℝ) := fun hm => by
              have h1' : ‖v - y‖ ≤ R := mem_closedBall_zero_iff.mp (hφ_supp hm)
              have h2' : ‖v‖ ≤ ‖v - y‖ + ‖y‖ := norm_le_norm_sub_add v y
              linarith [hR1_le]
            rw [image_eq_zero_of_notMem_tsupport hvy_not,
              image_eq_zero_of_notMem_tsupport hv_not, sub_zero, abs_zero]
            linarith
      _ = ε / 2 := by rw [integral_mul_const, hρ_mass, one_mul]
  have hmoll_fd_bd (v : V) :
      |fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v e - fderiv ℝ φ v e| ≤ ε / 2 := by
    have hd := φ.hasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ_int.locallyIntegrable hφ_cd1 v
    rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ_int.locallyIntegrable (φ.hasCompactSupport.fderiv ℝ)
      (hφ_cd1.continuous_fderiv one_ne_zero) v e, convolution_lsmul]
    have hint_1 : Integrable (fun y : V => ρ y * fderiv ℝ φ (v - y) e) :=
      (hρ_hc.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hρ_int.locallyIntegrable hfd_cont v).integrable.congr (Eventually.of_forall fun _ => rfl)
    have hint : Integrable (fun y : V => ρ y * (fderiv ℝ φ (v - y) e - fderiv ℝ φ v e)) :=
      (hint_1.sub (hρ_int.mul_const _)).congr
        (Eventually.of_forall fun y => by dsimp only [Pi.sub_apply]; ring)
    have heq : (∫ y : V, ρ y * fderiv ℝ φ (v - y) e) - fderiv ℝ φ v e =
        ∫ y : V, ρ y * (fderiv ℝ φ (v - y) e - fderiv ℝ φ v e) := by
      have h1 : (∫ y : V, ρ y * fderiv ℝ φ (v - y) e) - fderiv ℝ φ v e =
          (∫ y : V, ρ y * fderiv ℝ φ (v - y) e) - ∫ y : V, ρ y * fderiv ℝ φ v e := by
        rw [integral_mul_const, hρ_mass, one_mul]
      rw [h1, ← integral_sub hint_1 (hρ_int.mul_const _)]
      congr 1; funext y; ring
    change |(∫ y : V, ρ y * fderiv ℝ φ (v - y) e) - fderiv ℝ φ v e| ≤ ε / 2
    rw [heq]
    calc
      |∫ y : V, ρ y * (fderiv ℝ φ (v - y) e - fderiv ℝ φ v e)|
          ≤ ∫ y : V, |ρ y * (fderiv ℝ φ (v - y) e - fderiv ℝ φ v e)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : V => ρ y * (fderiv ℝ φ (v - y) e - fderiv ℝ φ v e))
      _ ≤ ∫ y : V, ρ y * (ε / 2) := by
        refine integral_mono hint.norm (hρ_int.mul_const (ε / 2)) fun y => ?_
        rw [abs_mul, abs_of_nonneg (hρ_nn y)]
        by_cases hy : rm < ‖y‖
        · simp [hρ_supp y hy]
        · rw [not_lt] at hy
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
          by_cases hv : ‖v‖ ≤ B_R
          · have hv_mem : v ∈ closedBall (0 : V) (B_R + 1) := by
              rw [mem_closedBall_zero_iff]; linarith
            have hvy_mem : v - y ∈ closedBall (0 : V) (B_R + 1) := by
              rw [mem_closedBall_zero_iff]
              have htri : ‖v - y‖ ≤ ‖v‖ + ‖y‖ := norm_sub_le v y
              linarith
            have hdist : dist (v - y) v < δ₂ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_lt (hrm_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            exact (hδ₂ (v - y) hvy_mem v hv_mem hdist).le
          · rw [not_le] at hv
            have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm =>
              (not_le_of_gt (by linarith [hR1_le])) (mem_closedBall_zero_iff.mp (hφ_supp hm))
            have hvy_not : v - y ∉ tsupport (φ : V → ℝ) := fun hm => by
              have h1' : ‖v - y‖ ≤ R := mem_closedBall_zero_iff.mp (hφ_supp hm)
              have h2' : ‖v‖ ≤ ‖v - y‖ + ‖y‖ := norm_le_norm_sub_add v y
              linarith [hR1_le]
            have hloc1 : (φ : V → ℝ) =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (φ : V → ℝ))ᶜ,
                (isClosed_tsupport (φ : V → ℝ)).isOpen_compl.mem_nhds hv_not,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
            have hloc2 : (φ : V → ℝ) =ᶠ[𝓝 (v - y)] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (φ : V → ℝ))ᶜ,
                (isClosed_tsupport (φ : V → ℝ)).isOpen_compl.mem_nhds hvy_not,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
            have hf1 : fderiv ℝ φ v = 0 := by simpa using hloc1.fderiv_eq
            have hf2 : fderiv ℝ φ (v - y) = 0 := by simpa using hloc2.fderiv_eq
            rw [hf1, hf2]
            simp only [zero_apply, sub_zero, abs_zero]
            linarith
      _ = ε / 2 := by rw [integral_mul_const, hρ_mass, one_mul]
  have hfdρ_int : Integrable (fun y : V => ‖fderiv ℝ ρ y‖) :=
    (hρ_cd.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      ((hρ_hc.fderiv ℝ).norm)
  let C_m : ℝ := ∫ y : V, ‖fderiv ℝ ρ y‖
  have hC_m_nn : 0 ≤ C_m := integral_nonneg fun _ => norm_nonneg _
  let δ : ℝ := ε / (2 * (1 + C_m))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ ε / 2 := by
    rw [div_le_div_iff_of_pos_left hε_pos (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δs, hδs_pos, hδs⟩ := hφ_uc (δ / 2) (by linarith)
  let ηs : ℝ := min 1 δs
  have hηs_pos : 0 < ηs := lt_min zero_lt_one hδs_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ηs / (Real.sqrt d + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hstep_lt : Real.sqrt d / (2 : ℝ) ^ k < ηs := by
    rw [one_div_pow, one_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
    rw [div_lt_iff₀ (by positivity)]
    have h1 : Real.sqrt d < ηs * (2 : ℝ) ^ k := by
      have ha : Real.sqrt d + 1 < ηs * (2 : ℝ) ^ k := by nlinarith
      linarith
    exact h1
  have hstep_lt_δs : Real.sqrt d / (2 : ℝ) ^ k < δs := hstep_lt.trans_le (min_le_right _ _)
  let N : ℤ := (Nat.ceil ((R + 1) * (2 : ℝ) ^ k) + 1 : ℕ)
  let Z_k : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)
  have hrat (z : Fin d → ℤ) : ∃ q : ℚ, |φ (dyadicCorner k z) - (q : ℝ)| < δ / 2 := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show φ (dyadicCorner k z) - δ / 2 <
      φ (dyadicCorner k z) + δ / 2 by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q_of hq_of using hrat
  let c : (Fin d → ℤ) →₀ ℚ := Finsupp.onFinset Z_k (fun z => if z ∈ Z_k then q_of z else 0)
    (fun z hz => by
      by_cases h : z ∈ Z_k
      · exact h
      · simp [h] at hz)
  have hN_ub : (N : ℝ) ≤ (R + 3) * (2 : ℝ) ^ k := by
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (R + 1) * (2 : ℝ) ^ k by positivity)
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hN_eq : (N : ℝ) = (Nat.ceil ((R + 1) * (2 : ℝ) ^ k) : ℝ) + 1 := by push_cast [N]; rfl
    nlinarith
  have hZ_bound {z : Fin d → ℤ} (hz : z ∈ Z_k) {y : V} (hy : y ∈ (dyadicBox k z : Set V)) :
      ‖y‖ ≤ B₀ := by
    have hcoord_bd (j : Fin d) : |y j| ≤ R + 4 := by
      have hj_mem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz j)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hz_lo : -(R + 3) * (2 : ℝ) ^ k ≤ (z j : ℝ) := by
        have h1 : -(N : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hj_mem.1
        linarith
      have hz_hi : (z j : ℝ) ≤ (R + 3) * (2 : ℝ) ^ k := by
        have h1 : (z j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj_mem.2
        linarith
      have hyj := hy j
      have hlow : -(R + 3) ≤ y j := by
        calc
          -(R + 3) = (-(R + 3) * (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by field_simp
          _ ≤ (z j : ℝ) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hz_lo h2.le
          _ ≤ y j := hyj.1
      have hhigh : y j ≤ R + 4 := by
        have h1div : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀
          (one_le_pow₀ (by norm_num)) (by positivity)
        calc
          y j ≤ ((z j : ℝ) + 1) / (2 : ℝ) ^ k := hyj.2.le
          _ = (z j : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by ring
          _ ≤ ((R + 3) * (2 : ℝ) ^ k) / (2 : ℝ) ^ k + 1 := by gcongr
          _ = R + 4 := by field_simp; ring
      exact abs_le.mpr ⟨by linarith, hhigh⟩
    have hnsq : ‖y‖ ^ 2 ≤ (Real.sqrt d * (R + 4)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin d, ‖y j‖ ^ 2 ≤ ∑ _j : Fin d, (R + 4) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg (show 0 ≤ R + 4 by linarith)]
          exact hcoord_bd j
        _ = (d : ℝ) * (R + 4) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Real.sqrt d * (R + 4)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hn := (abs_le_of_sq_le_sq' hnsq (by positivity)).2
    exact hn.trans (le_trans (by linarith) hsq_le)
  have hc_supp_sub : c.support ⊆ Z_k := Finsupp.support_onFinset_subset
  have hs_supp : ∀ y : V, B₀ < ‖y‖ → (dyadicStep k c : V → ℝ) y = 0 := by
    intro y hy
    dsimp only [dyadicStep]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hnot : y ∉ (dyadicBox k z : Set V) := fun hmem =>
      (not_le_of_gt hy) (hZ_bound (hc_supp_sub hz) hmem)
    simp [Set.indicator_of_notMem hnot]
  have hs_err (y : V) : |(dyadicStep k c : V → ℝ) y - φ y| ≤ δ := by
    obtain ⟨z, hz_mem⟩ := exists_dyadicBox_mem (d := d) k y
    have hstep_at_z : (dyadicStep k c : V → ℝ) y = if z ∈ c.support then (c z : ℝ) else 0 := by
      dsimp only [dyadicStep]
      rw [Finset.sum_eq_single z]
      · split_ifs with hc_mem
        · simp [hz_mem]
        · simp [Finsupp.notMem_support_iff.mp hc_mem]
      · intro w _ hne
        have hnot : y ∉ (dyadicBox k w : Set V) := by
          intro hw_mem
          apply hne
          funext j
          have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hlt1 : (w j : ℝ) < (z j : ℝ) + 1 := by
            have := (div_lt_div_iff_of_pos_right h2).mp ((hw_mem j).1.trans_lt (hz_mem j).2)
            linarith
          have hlt2 : (z j : ℝ) < (w j : ℝ) + 1 := by
            have := (div_lt_div_iff_of_pos_right h2).mp ((hz_mem j).1.trans_lt (hw_mem j).2)
            linarith
          have hwz : w j ≤ z j := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
          have hzw : z j ≤ w j := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
          exact le_antisymm hwz hzw
        simp [Set.indicator_of_notMem hnot]
      · intro hz_not
        simp [Finsupp.notMem_support_iff.mp hz_not]
    by_cases hzZ : z ∈ Z_k
    · have hy_B₀ : y ∈ closedBall (0 : V) (B_R + 1) := by
        rw [mem_closedBall_zero_iff]
        exact (hZ_bound hzZ hz_mem).trans (by dsimp [B_R]; linarith)
      have hpt_B₀ : (dyadicCorner k z : V) ∈ closedBall (0 : V) (B_R + 1) := by
        rw [mem_closedBall_zero_iff]
        exact (hZ_bound hzZ (mem_dyadicBox_corner k z)).trans (by dsimp [B_R]; linarith)
      have hdist : dist (dyadicCorner k z : V) y < δs := by
        rw [dist_comm, dist_eq_norm]
        exact (dist_dyadicBox_le hz_mem).trans_lt hstep_lt_δs
      have hφ_pt : |φ (dyadicCorner k z) - φ y| < δ / 2 :=
        hδs (dyadicCorner k z) hpt_B₀ y hy_B₀ hdist
      have hc_val : (if z ∈ c.support then (c z : ℝ) else 0) = (q_of z : ℝ) := by
        split_ifs with hz_c
        · simp [c, Finsupp.onFinset_apply, hzZ]
        · have hc0 : c z = 0 := Finsupp.notMem_support_iff.mp hz_c
          have hq0 : q_of z = 0 := by simpa [c, Finsupp.onFinset_apply, hzZ] using hc0
          simp [hq0]
      rw [hstep_at_z, hc_val]
      have h1 := hq_of z
      linarith [abs_sub_le (q_of z : ℝ) (φ (dyadicCorner k z)) (φ y),
        abs_sub_comm (q_of z : ℝ) (φ (dyadicCorner k z))]
    · have hyR : R < ‖y‖ := by
        by_contra hy_le
        rw [not_lt] at hy_le
        apply hzZ
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_Icc]
        have hyj_abs : |y j| ≤ R := by
          have hsq : ‖y j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun l => ‖y l‖ ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
          have hcoord : |y j| ≤ ‖y‖ := (abs_le_of_sq_le_sq' (by
            simpa only [Real.norm_eq_abs, sq_abs] using hsq) (norm_nonneg _)).2
          exact hcoord.trans hy_le
        have hyj_bounds := abs_le.mp hyj_abs
        have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h2k_ge : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hN_ge : (R + 1) * (2 : ℝ) ^ k + 1 ≤ (N : ℝ) := by
          have := Nat.le_ceil ((R + 1) * (2 : ℝ) ^ k)
          push_cast [N]; linarith
        have hz_upper : (z j : ℝ) ≤ (N : ℝ) := by
          have h1 : (z j : ℝ) / (2 : ℝ) ^ k ≤ R := (hz_mem j).1.trans hyj_bounds.2
          have h2' : (z j : ℝ) ≤ R * (2 : ℝ) ^ k := (div_le_iff₀ h2).mp h1
          nlinarith
        have hz_lower : -(N : ℝ) ≤ (z j : ℝ) := by
          have h1 : -R < ((z j : ℝ) + 1) / (2 : ℝ) ^ k := hyj_bounds.1.trans_lt (hz_mem j).2
          have h2' : -R * (2 : ℝ) ^ k - 1 < (z j : ℝ) := by
            have := (lt_div_iff₀ h2).mp h1
            linarith
          nlinarith
        exact ⟨by exact_mod_cast hz_lower, by exact_mod_cast hz_upper⟩
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        (not_le_of_gt hyR) (mem_closedBall_zero_iff.mp (hφ_supp hm))
      have hz_not_c : z ∉ c.support := fun hm => hzZ (hc_supp_sub hm)
      rw [hstep_at_z, ite_eq_right_iff.mpr (fun h => absurd h hz_not_c), hφ0, sub_zero, abs_zero]
      exact hδ_pos.le
  refine ⟨m, k, c, ?_, ?_, ?_⟩
  · intro v hv
    exact tsupport_convolution_lsmul_subset (fun y hy => hρ_supp y (lt_of_le_of_lt hrm_le1 hy))
      hs_supp v (by dsimp [B_R, B₀] at *; linarith)
  · intro v
    have hstep1 := norm_convolution_lsmul_step_sub_le hρ_nn hρ_int hρ_mass
      (measurable_dyadicStep k c) ⟨∑ z ∈ c.support, |(c z : ℝ)|, fun y => by
        dsimp only [dyadicStep]
        rw [← Real.norm_eq_abs]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        by_cases hz : y ∈ (dyadicBox k z : Set V) <;> simp [hz]⟩
      φ.contDiff.continuous hρ_hc hs_err v
    have hstep2 := hmoll_bd v
    dsimp only [dyadicTest]
    exact (abs_sub_le ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (dyadicStep k c : V → ℝ)) v)
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v) (φ v)).trans
      (by linarith [hstep1, hstep2])
  · intro v
    have hd1 := fderiv_convolution_apply_eq_integral (hρ_cd.of_le (by simp)) hρ_hc
      (integrable_dyadicStep k c).locallyIntegrable v e
    have hd2 := fderiv_convolution_apply_eq_integral (hρ_cd.of_le (by simp)) hρ_hc
      hφ_int.locallyIntegrable v e
    have hd_diff : |fderiv ℝ (dyadicTest m k c : V → ℝ) v e -
        fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v e| ≤ ε / 2 := by
      rw [show (dyadicTest m k c : V → ℝ) =
        ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (dyadicStep k c : V → ℝ) from rfl, hd1, hd2]
      have hker_cont : Continuous (fun y : V => fderiv ℝ ρ (v - y) e) :=
        (((hρ_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const)
      have hker_hc : HasCompactSupport (fun y : V => fderiv ℝ ρ (v - y) e) := by
        refine ((hρ_hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft v)).mono ?_
        intro y hy
        rw [Function.mem_support] at hy ⊢
        intro h0
        have h0' : fderiv ℝ ρ (v - y) = 0 := h0
        exact hy (by simp [h0'])
      have hker_int : Integrable (fun y : V => fderiv ℝ ρ (v - y) e) :=
        hker_cont.integrable_of_hasCompactSupport hker_hc
      have hi_s : Integrable (fun y : V => (dyadicStep k c : V → ℝ) y * fderiv ℝ ρ (v - y) e) := by
        refine (hker_int.norm.const_mul (∑ z ∈ c.support, |(c z : ℝ)|)).mono' ?_ ?_
        · exact (measurable_dyadicStep k c).aestronglyMeasurable.mul
            hker_cont.measurable.aestronglyMeasurable
        · refine Eventually.of_forall fun y => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp only [dyadicStep]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [norm_mul, Real.norm_eq_abs]
          by_cases hz : y ∈ (dyadicBox k z : Set V) <;> simp [hz]
      have hi_φ : Integrable (fun y : V => φ y * fderiv ℝ ρ (v - y) e) := by
        obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.isCompact.bddAbove_image
          φ.contDiff.continuous.norm.continuousOn
        refine (hker_int.norm.const_mul (max Mφ 0)).mono' ?_ ?_
        · exact φ.contDiff.continuous.measurable.aestronglyMeasurable.mul
            hker_cont.measurable.aestronglyMeasurable
        · refine Eventually.of_forall fun y => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hy : y ∈ tsupport (φ : V → ℝ)
          · exact (hMφ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
            exact le_max_right _ _
      have hsub_eq : (∫ y : V, (dyadicStep k c : V → ℝ) y * fderiv ℝ ρ (v - y) e) -
          (∫ y : V, φ y * fderiv ℝ ρ (v - y) e) =
          ∫ y : V, ((dyadicStep k c : V → ℝ) y - φ y) * fderiv ℝ ρ (v - y) e := by
        rw [← integral_sub hi_s hi_φ]
        congr 1; funext y; ring
      rw [hsub_eq]
      have he_norm1 : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
      have hfd_sub : Integrable (fun y : V => ‖fderiv ℝ ρ (v - y)‖) := by
        simpa only [Function.comp_def] using
          ((measurePreserving_sub_left_euclidean v).integrable_comp_emb
            (Homeomorph.subLeft v).measurableEmbedding).mpr hfdρ_int
      calc
        |∫ y : V, ((dyadicStep k c : V → ℝ) y - φ y) * fderiv ℝ ρ (v - y) e|
            ≤ ∫ y : V, |((dyadicStep k c : V → ℝ) y - φ y) * fderiv ℝ ρ (v - y) e| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun y : V => ((dyadicStep k c : V → ℝ) y - φ y) * fderiv ℝ ρ (v - y) e)
        _ ≤ ∫ y : V, δ * ‖fderiv ℝ ρ (v - y)‖ := by
          refine integral_mono
            (((hi_s.sub hi_φ).congr (Eventually.of_forall fun y => by
              change (dyadicStep k c : V → ℝ) y * fderiv ℝ ρ (v - y) e -
                  φ y * fderiv ℝ ρ (v - y) e =
                ((dyadicStep k c : V → ℝ) y - φ y) * fderiv ℝ ρ (v - y) e
              ring)).norm.congr (Eventually.of_forall fun y => Real.norm_eq_abs _))
            (hfd_sub.const_mul δ) fun y => ?_
          rw [abs_mul]
          refine mul_le_mul (hs_err y) ?_ (abs_nonneg _) hδ_pos.le
          have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ ρ (v - y)) e
          rw [he_norm1, mul_one] at hle
          exact (Real.norm_eq_abs _).symm.trans_le hle
        _ = δ * C_m := by
          rw [integral_const_mul, integral_sub_left_euclidean v (fun z : V => ‖fderiv ℝ ρ z‖)]
        _ ≤ ε / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [hε_pos, hC_m_nn]
    exact (abs_sub_le (fderiv ℝ (dyadicTest m k c : V → ℝ) v e)
      (fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (φ : V → ℝ)) v e) (fderiv ℝ φ v e)).trans
      (by linarith [hd_diff, hmoll_fd_bd v])

/-- Disintegrated velocity-slice weak gradients for a phase-space function admitting a
weak velocity gradient along `ContinuousLinearMap.inr ℝ V V`. Holds in every dimension
`d : ℕ`, including `d = 0`. -/
theorem ae_hasWeakGradientAlong_velocity_slice
    {u : P → ℝ} {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V) u G) :
    ∀ᵐ x : V ∂volume,
      HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
        (fun v => u (x, v)) (fun v => G (x, v)) := by
  have hae_loc := ae_slice_locallyIntegrable (locallyIntegrableOn_univ.mp hG.1)
    (locallyIntegrableOn_univ.mp hG.2.1)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let ι := ℕ × ℕ × ((Fin d → ℤ) →₀ ℚ) × Fin d
  have hae_test : ∀ᵐ x : V ∂volume, ∀ a : ι,
      (∫ v : V, u (x, v) * fderiv ℝ (dyadicTest a.1 a.2.1 a.2.2.1 : V → ℝ) v (b a.2.2.2)) =
        -(∫ v : V, (dyadicTest a.1 a.2.1 a.2.2.1 : V → ℝ) v * ⟪G (x, v), b a.2.2.2⟫) :=
    ae_all_iff.mpr fun a => ae_slice_weakGradient_dyadic hG a.1 a.2.1 a.2.2.1 a.2.2.2
  filter_upwards [hae_loc, hae_test] with x ⟨hu_x, hG_x⟩ hid_x
  refine ⟨hu_x, hG_x, ?_⟩
  intro φ w
  simp only [Opens.coe_top, Measure.restrict_univ, ContinuousLinearMap.id_apply]
  have hbasis (i : Fin d) :
      (∫ v : V, u (x, v) * fderiv ℝ φ v (b i)) = -(∫ v : V, φ v * ⟪G (x, v), b i⟫) := by
    let e : V := b i
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
    let R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right _ _
    have hφ_supp : tsupport (φ : V → ℝ) ⊆ closedBall (0 : V) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    let B₀ : ℝ := max (Real.sqrt d * (R + 4) + 1) (R + 1)
    let B_R : ℝ := B₀ + 1
    have hR_lt_B_R : R ≤ B_R :=
      (le_add_of_nonneg_right zero_le_one).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    have hfd_cont : Continuous (fun v : V => fderiv ℝ φ v e) :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    choose mn kn cn hΦ_supp hΦ_err hΦ_fd_err using
      fun n : ℕ => approx_testFunction_by_dyadicTest φ hR_nn hφ_supp i n
    let Φn : ℕ → V → ℝ := fun n => dyadicTest (mn n) (kn n) (cn n)
    have hΦ_test (n : ℕ) : (∫ v : V, u (x, v) * fderiv ℝ (Φn n) v e) =
        -(∫ v : V, Φn n v * ⟪G (x, v), e⟫) := hid_x (mn n, kn n, cn n, i)
    have hbd_u : IntegrableOn (fun v : V => ‖u (x, v)‖ * (‖fderiv ℝ φ v e‖ + 1))
        (closedBall (0 : V) B_R) volume := by
      have hu_cb : IntegrableOn (fun v : V => u (x, v)) (closedBall (0 : V) B_R) volume :=
        (locallyIntegrableOn_univ.mp hu_x).integrableOn_isCompact (isCompact_closedBall 0 B_R)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) B_R).bddAbove_image hfd_cont.norm.continuousOn
      refine ((hu_cb.norm.const_mul (max M 0 + 1))).mono' ?_ ?_
      · exact hu_cb.aestronglyMeasurable.norm.mul
          ((hfd_cont.norm.add continuous_const).measurable.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
        have hM_v : ‖fderiv ℝ φ v e‖ ≤ max M 0 :=
          (hM ⟨v, hv, rfl⟩).trans (le_max_left _ _)
        calc
          ‖u (x, v)‖ * (‖fderiv ℝ φ v e‖ + 1) ≤ ‖u (x, v)‖ * (max M 0 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ = (max M 0 + 1) * ‖u (x, v)‖ := mul_comm _ _
    have hbd_G : IntegrableOn (fun v : V => (‖φ v‖ + 1) * ‖G (x, v)‖)
        (closedBall (0 : V) B_R) volume := by
      have hG_cb : IntegrableOn (fun v : V => G (x, v)) (closedBall (0 : V) B_R) volume :=
        (locallyIntegrableOn_univ.mp hG_x).integrableOn_isCompact (isCompact_closedBall 0 B_R)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) B_R).bddAbove_image
        φ.contDiff.continuous.norm.continuousOn
      refine ((hG_cb.norm.const_mul (max M 0 + 1))).mono' ?_ ?_
      · exact ((φ.contDiff.continuous.norm.add continuous_const).measurable.aestronglyMeasurable).mul
          hG_cb.aestronglyMeasurable.norm
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        have hM_v : ‖φ v‖ ≤ max M 0 := (hM ⟨v, hv, rfl⟩).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlhs_tend : Tendsto (fun n : ℕ => ∫ v : V, u (x, v) * fderiv ℝ (Φn n) v e)
        atTop (𝓝 (∫ v : V, u (x, v) * fderiv ℝ φ v e)) := by
      have hset (n : ℕ) : (∫ v : V, u (x, v) * fderiv ℝ (Φn n) v e) =
          ∫ v in closedBall (0 : V) B_R, u (x, v) * fderiv ℝ (Φn n) v e := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
        have hloc : Φn n =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(closedBall (0 : V) B_R)ᶜ, isClosed_closedBall.isOpen_compl.mem_nhds hv,
            fun z hz => hΦ_supp n z (by simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz)⟩
        have hfd0 : fderiv ℝ (Φn n) v = 0 := by simpa using hloc.fderiv_eq
        simp [hfd0]
      have hset_lim : (∫ v : V, u (x, v) * fderiv ℝ φ v e) =
          ∫ v in closedBall (0 : V) B_R, u (x, v) * fderiv ℝ φ v e := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
        have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm =>
          hv (closedBall_subset_closedBall hR_lt_B_R (hφ_supp hm))
        have hloc : (φ : V → ℝ) =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (φ : V → ℝ))ᶜ,
            (isClosed_tsupport (φ : V → ℝ)).isOpen_compl.mem_nhds hv_not,
            fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        have hfd0 : fderiv ℝ φ v = 0 := by simpa using hloc.fderiv_eq
        simp [hfd0]
      simp_rw [hset]
      rw [hset_lim]
      refine tendsto_integral_of_dominated_convergence
        (fun v : V => ‖u (x, v)‖ * (‖fderiv ℝ φ v e‖ + 1)) (fun n => ?_) hbd_u
        (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
      · have hu_cb := (locallyIntegrableOn_univ.mp hu_x).integrableOn_isCompact
          (isCompact_closedBall (0 : V) B_R)
        exact hu_cb.aestronglyMeasurable.mul
          (((dyadicTest_contDiff (mn n) (kn n) (cn n)).continuous_fderiv (by simp)).clm_apply
            continuous_const).measurable.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (u (x, v)))
        have h1 : |fderiv ℝ (Φn n) v e| ≤ |fderiv ℝ φ v e| + 1 := by
          have hfd_err : |fderiv ℝ (Φn n) v e - fderiv ℝ φ v e| ≤ 1 / ((n : ℝ) + 1) := hΦ_fd_err n v
          have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          have htri := abs_sub_le (fderiv ℝ (Φn n) v e) (fderiv ℝ φ v e) 0
          rw [sub_zero, sub_zero] at htri
          linarith
        simpa only [Real.norm_eq_abs] using h1
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using h0.const_mul ‖u (x, v)‖) (fun _ => norm_nonneg _)
          (fun n => ?_)
        rw [← mul_sub, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hΦ_fd_err n v) (abs_nonneg (u (x, v)))
    have hrhs_tend : Tendsto (fun n : ℕ => -(∫ v : V, Φn n v * ⟪G (x, v), e⟫))
        atTop (𝓝 (-(∫ v : V, φ v * ⟪G (x, v), e⟫))) := by
      have hset (n : ℕ) : (∫ v : V, Φn n v * ⟪G (x, v), e⟫) =
          ∫ v in closedBall (0 : V) B_R, Φn n v * ⟪G (x, v), e⟫ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
        have hv_lt : B_R < ‖v‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hv
        rw [show Φn n v = 0 from hΦ_supp n v hv_lt, zero_mul]
      have hset_lim : (∫ v : V, φ v * ⟪G (x, v), e⟫) =
          ∫ v in closedBall (0 : V) B_R, φ v * ⟪G (x, v), e⟫ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
        have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm =>
          hv (closedBall_subset_closedBall hR_lt_B_R (hφ_supp hm))
        simp [image_eq_zero_of_notMem_tsupport hv_not]
      simp_rw [hset]
      rw [hset_lim]
      refine Tendsto.neg ?_
      refine tendsto_integral_of_dominated_convergence
        (fun v : V => (‖φ v‖ + 1) * ‖G (x, v)‖) (fun n => ?_) hbd_G
        (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
      · have hG_cb := (locallyIntegrableOn_univ.mp hG_x).integrableOn_isCompact
          (isCompact_closedBall (0 : V) B_R)
        exact ((dyadicTest_contDiff (mn n) (kn n) (cn n)).continuous.measurable.aestronglyMeasurable).mul
          (hG_cb.aestronglyMeasurable.inner aestronglyMeasurable_const)
      · rw [norm_mul, Real.norm_eq_abs]
        have h1 : |Φn n v| ≤ ‖φ v‖ + 1 := by
          have h1_err : |Φn n v - φ v| ≤ 1 / ((n : ℝ) + 1) := hΦ_err n v
          have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          rw [Real.norm_eq_abs]
          have htri := abs_sub_le (Φn n v) (φ v) 0
          rw [sub_zero, sub_zero] at htri
          linarith
        have h2 : ‖⟪G (x, v), e⟫‖ ≤ ‖G (x, v)‖ := by
          calc
            ‖⟪G (x, v), e⟫‖ ≤ ‖G (x, v)‖ * ‖e‖ := norm_inner_le_norm _ _
            _ = ‖G (x, v)‖ * 1 := by rw [b.orthonormal.norm_eq_one i]
            _ = ‖G (x, v)‖ := mul_one _
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_mul] using (h0.mul_const ‖G (x, v)‖)) (fun _ => norm_nonneg _)
          (fun n => ?_)
        rw [← sub_mul, norm_mul, Real.norm_eq_abs]
        have h2 : ‖⟪G (x, v), e⟫‖ ≤ ‖G (x, v)‖ := by
          calc
            ‖⟪G (x, v), e⟫‖ ≤ ‖G (x, v)‖ * ‖e‖ := norm_inner_le_norm _ _
            _ = ‖G (x, v)‖ * 1 := by rw [b.orthonormal.norm_eq_one i]
            _ = ‖G (x, v)‖ := mul_one _
        exact mul_le_mul (hΦ_err n v) h2 (norm_nonneg _) (by positivity)
    exact tendsto_nhds_unique (hlhs_tend.congr hΦ_test) hrhs_tend
  have hw_repr : w = ∑ i : Fin d, w i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr w).symm
  rw [hw_repr]
  simp only [map_sum, map_smul, smul_eq_mul, inner_sum, inner_smul_right]
  have hint_u (i : Fin d) : Integrable (fun v : V => u (x, v) * fderiv ℝ φ v (b i)) volume := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
    have hfd_cont : Continuous (fun v : V => fderiv ℝ φ v (b i)) :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.bddAbove_image hfd_cont.norm.continuousOn
    have hu_cb : IntegrableOn (fun v : V => u (x, v)) (closedBall (0 : V) R) volume :=
      (locallyIntegrableOn_univ.mp hu_x).integrableOn_isCompact (isCompact_closedBall 0 R)
    have hsupp_u : Function.support (fun v : V => u (x, v) * fderiv ℝ φ v (b i)) ⊆
        closedBall (0 : V) R := by
      intro v hv
      by_contra hv_not_ball
      have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm => hv_not_ball (hR hm)
      have hloc : (φ : V → ℝ) =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (φ : V → ℝ))ᶜ, (isClosed_tsupport (φ : V → ℝ)).isOpen_compl.mem_nhds hv_not,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have h0 : fderiv ℝ φ v = 0 := by simpa using hloc.fderiv_eq
      exact hv (by simp [h0])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp_u]
    refine (hu_cb.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact hu_cb.aestronglyMeasurable.mul hfd_cont.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with v _
      rw [norm_mul]
      have hle : ‖fderiv ℝ φ v (b i)‖ ≤ max M 0 := by
        by_cases hv : v ∈ tsupport (φ : V → ℝ)
        · exact (hM ⟨v, hv, rfl⟩).trans (le_max_left _ _)
        · have hloc : (φ : V → ℝ) =ᶠ[𝓝 v] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport (φ : V → ℝ))ᶜ, (isClosed_tsupport (φ : V → ℝ)).isOpen_compl.mem_nhds hv,
              fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          have h0 : fderiv ℝ φ v = 0 := by simpa using hloc.fderiv_eq
          rw [h0, zero_apply, norm_zero]
          exact le_max_right _ _
      calc
        ‖u (x, v)‖ * ‖fderiv ℝ φ v (b i)‖ ≤ ‖u (x, v)‖ * max M 0 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = max M 0 * ‖u (x, v)‖ := mul_comm _ _
  have hint_G (i : Fin d) : Integrable (fun v : V => φ v * ⟪G (x, v), b i⟫) volume := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.bddAbove_image φ.contDiff.continuous.norm.continuousOn
    have hG_cb : IntegrableOn (fun v : V => G (x, v)) (closedBall (0 : V) R) volume :=
      (locallyIntegrableOn_univ.mp hG_x).integrableOn_isCompact (isCompact_closedBall 0 R)
    have hsupp_G : Function.support (fun v : V => φ v * ⟪G (x, v), b i⟫) ⊆ closedBall (0 : V) R := by
      intro v hv
      by_contra hv_not_ball
      have hv_not : v ∉ tsupport (φ : V → ℝ) := fun hm => hv_not_ball (hR hm)
      exact hv (by simp [image_eq_zero_of_notMem_tsupport hv_not])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp_G]
    refine (hG_cb.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact φ.contDiff.continuous.measurable.aestronglyMeasurable.mul
        (hG_cb.aestronglyMeasurable.inner aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with v _
      rw [norm_mul]
      have hle1 : ‖φ v‖ ≤ max M 0 := by
        by_cases hv : v ∈ tsupport (φ : V → ℝ)
        · exact (hM ⟨v, hv, rfl⟩).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hv, norm_zero]
          exact le_max_right _ _
      have hle2 : ‖⟪G (x, v), b i⟫‖ ≤ ‖G (x, v)‖ := by
        simpa only [b.orthonormal.norm_eq_one i, mul_one] using
          norm_inner_le_norm (𝕜 := ℝ) (G (x, v)) (b i)
      exact mul_le_mul hle1 hle2 (norm_nonneg _) (le_max_right M 0)
  have heq_l : (∫ v : V, u (x, v) * ∑ i : Fin d, w i * fderiv ℝ φ v (b i)) =
      ∑ i : Fin d, w i * ∫ v : V, u (x, v) * fderiv ℝ φ v (b i) := by
    have heq_f : (fun v : V => u (x, v) * ∑ i : Fin d, w i * fderiv ℝ φ v (b i)) =
        fun v : V => ∑ i : Fin d, w i * (u (x, v) * fderiv ℝ φ v (b i)) := by
      funext v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq_f, integral_finsetSum _ fun i _ => (hint_u i).const_mul (w i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul (w i) _
  have heq_r : -(∫ v : V, φ v * ∑ i : Fin d, w i * ⟪G (x, v), b i⟫) =
      ∑ i : Fin d, w i * -(∫ v : V, φ v * ⟪G (x, v), b i⟫) := by
    have heq_f : (fun v : V => φ v * ∑ i : Fin d, w i * ⟪G (x, v), b i⟫) =
        fun v : V => ∑ i : Fin d, w i * (φ v * ⟪G (x, v), b i⟫) := by
      funext v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq_f, integral_finsetSum _ fun i _ => (hint_G i).const_mul (w i), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  rw [heq_l, heq_r]
  exact Finset.sum_congr rfl fun i _ => by rw [hbasis i]

end SliceWeakGradient

section ConditionalGaussianInequalities

attribute [local instance] phaseVolume_isAddHaarMeasure

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma integrable_exp_quarter_norm_sq_stdGaussian :
    Integrable (fun v : V => Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2)) (stdGaussian V) := by
  have hexp : Integrable (fun v : V => Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
    refine h.re.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [zero_mul, add_zero, RCLike.re_to_complex,
      show (-(1 / 4 : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) = ((-(1 / 4 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_ofReal_re]
  have h_univ : IntegrableOn (fun v : V => Real.exp ((1 / 4 : ℝ) * ‖v‖ ^ 2)) univ (stdGaussian V) := by
    rw [integrableOn_stdGaussian_iff (ι := Fin d) MeasurableSet.univ]
    let c : ℝ := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹
    refine ((hexp.const_mul c).integrableOn).congr (Eventually.of_forall fun v => ?_)
    have hpdf : MetaMathlibExt.stdGaussianPDFReal v = c * Real.exp (-(‖v‖ ^ 2) / 2) := rfl
    dsimp only
    rw [smul_eq_mul, hpdf, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [integrableOn_univ] at h_univ

private lemma ae_conditional_fiber_setup
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (_hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := gibbsMeasure volume U hZ
    let κ := stdGaussian V
    let q : V → ℝ := fun x => ∫ v, g (x, v) ∂κ
    let h : P → ℝ := fun p => if q p.1 = 0 then 1 else g p / q p.1
    let H : P → V := fun p => if q p.1 = 0 then 0 else (Real.sqrt (q p.1))⁻¹ • G p
    ∀ᵐ x ∂μ,
      Integrable (fun v => g (x, v)) κ ∧
      Integrable (fun v => ‖G (x, v)‖ ^ 2) κ ∧
      HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
        (fun v => Real.sqrt (h (x, v))) (fun v => H (x, v)) ∧
      MemLp (fun v => H (x, v)) 2 κ ∧
      q x * (∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ) ≤ ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ := by
  intro μ κ q h H
  let π := μ.prod κ
  have hg_int : Integrable g π := integrable_of_integral_eq_one hmass
  have hG_sq_int : Integrable (fun p : P => ‖G p‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq hG_mem.norm.aestronglyMeasurable).mp hG_mem.norm
  let G₀ := hG_mem.aestronglyMeasurable.mk G
  have hG₀_sm : StronglyMeasurable G₀ := hG_mem.aestronglyMeasurable.stronglyMeasurable_mk
  have hG_eq : G =ᵐ[π] G₀ := hG_mem.aestronglyMeasurable.ae_eq_mk
  have hG_slice_eq : ∀ᵐ x ∂μ, (fun v => G (x, v)) =ᵐ[κ] (fun v => G₀ (x, v)) :=
    Measure.ae_ae_of_ae_prod hG_eq
  have hwg_slice : ∀ᵐ x ∂μ, HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
      (fun v => Real.sqrt (g (x, v))) (fun v => G (x, v)) :=
    (gibbsMeasure_absolutelyContinuous hZ).ae_le (ae_hasWeakGradientAlong_velocity_slice hG)
  filter_upwards [hg_int.prod_right_ae, hG_sq_int.prod_right_ae, hG_slice_eq, hwg_slice] with
    x hgx hG_sq_x hGx_eq hwg_x
  have hGx_sm : AEStronglyMeasurable (fun v => G (x, v)) κ :=
    (hG₀_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      hGx_eq.symm
  have hGx_mem : MemLp (fun v => G (x, v)) 2 κ := by
    have hnorm_mem : MemLp (fun v => ‖G (x, v)‖) 2 κ :=
      (memLp_two_iff_integrable_sq hGx_sm.norm).mpr hG_sq_x
    exact hnorm_mem.mono' hGx_sm (Eventually.of_forall fun _ => le_rfl)
  refine ⟨hgx, hG_sq_x, ?_⟩
  by_cases hq : q x = 0
  · have hh_one : (fun v : V => Real.sqrt (h (x, v))) = fun _ => 1 := by
      funext v
      dsimp only [h]
      rw [ite_eq_left_iff.mpr (fun hne => absurd hq hne), Real.sqrt_one]
    have hH_zero : (fun v : V => H (x, v)) = fun _ => (0 : V) := by
      funext v
      dsimp only [H]
      exact ite_eq_left_iff.mpr (fun hne => absurd hq hne)
    rw [hh_one, hH_zero]
    refine ⟨hasWeakGradientAlong_of_contDiff contDiff_const continuous_const fun _ _ => by simp,
      memLp_const 0, ?_⟩
    rw [hq, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  · have hq_nn : 0 ≤ q x := integral_nonneg fun v => hg0 (x, v)
    have hq_pos : 0 < q x := lt_of_le_of_ne hq_nn (Ne.symm hq)
    let c : ℝ := (Real.sqrt (q x))⁻¹
    have hsqrt_eq (v : V) : Real.sqrt (h (x, v)) = c * Real.sqrt (g (x, v)) := by
      dsimp only [h, c]
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq hq), Real.sqrt_div (hg0 (x, v)),
        div_eq_mul_inv, mul_comm]
    have hH_eq (v : V) : H (x, v) = c • G (x, v) := by
      dsimp only [H, c]
      exact ite_eq_right_iff.mpr (fun heq => absurd heq hq)
    have hwg_scaled : HasWeakGradientAlong (⊤ : Opens V) (ContinuousLinearMap.id ℝ V)
        (fun v => Real.sqrt (h (x, v))) (fun v => H (x, v)) := by
      refine ⟨?_, ?_, ?_⟩
      · exact (locallyIntegrableOn_univ.mpr
          ((locallyIntegrableOn_univ.mp hwg_x.1).smul c)).congr
          (Eventually.of_forall fun v => by
            change c • Real.sqrt (g (x, v)) = Real.sqrt (h (x, v))
            rw [smul_eq_mul, hsqrt_eq v])
      · exact (locallyIntegrableOn_univ.mpr
          ((locallyIntegrableOn_univ.mp hwg_x.2.1).smul c)).congr
          (Eventually.of_forall fun v => (hH_eq v).symm)
      · intro φ w
        have heq1 : (∫ v in (⊤ : Opens V), Real.sqrt (h (x, v)) * fderiv ℝ φ v (ContinuousLinearMap.id ℝ V w)) =
            c * ∫ v in (⊤ : Opens V), Real.sqrt (g (x, v)) * fderiv ℝ φ v (ContinuousLinearMap.id ℝ V w) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only; rw [hsqrt_eq v]; ring
        have heq2 : -(∫ v in (⊤ : Opens V), φ v * ⟪H (x, v), w⟫) =
            c * -(∫ v in (⊤ : Opens V), φ v * ⟪G (x, v), w⟫) := by
          rw [mul_neg, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only; rw [hH_eq v, inner_smul_left, conj_trivial]; ring
        rw [heq1, heq2, hwg_x.2.2 φ w]
    have hH_mem : MemLp (fun v => H (x, v)) 2 κ :=
      (hGx_mem.const_smul c).ae_eq (Eventually.of_forall fun v => (hH_eq v).symm)
    have h_norm_sq : (∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ) = (q x)⁻¹ * ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ := by
      have heq_f : (fun v : V => ‖H (x, v)‖ ^ 2) = fun v : V => (q x)⁻¹ * ‖G (x, v)‖ ^ 2 := by
        funext v
        rw [hH_eq v, norm_smul, Real.norm_of_nonneg (by dsimp [c]; positivity), mul_pow]
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hq_nn]
      rw [heq_f, integral_const_mul]
    refine ⟨hwg_scaled, hH_mem, ?_⟩
    rw [h_norm_sq, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure V} [IsFiniteMeasure μ]
    {f g : V → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x : V, f x * g x ∂μ) ≤
        Real.sqrt (∫ x : V, f x ^ 2 ∂μ) * Real.sqrt (∫ x : V, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x => f x * g x) μ := by
    refine ((hf2.const_mul (1 / 2 : ℝ)).add (hg2.const_mul (1 / 2 : ℝ))).mono'
      (hfm.mul hgm) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
    change f x * g x ≤ (1 / 2 : ℝ) * f x ^ 2 + (1 / 2 : ℝ) * g x ^ 2
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hint, ?_⟩
  let A : ℝ := ∫ x : V, f x ^ 2 ∂μ
  let B : ℝ := ∫ x : V, g x ^ 2 ∂μ
  let C : ℝ := ∫ x : V, f x * g x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hC0 : 0 ≤ C := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * A - 2 * a * b * C + b ^ 2 * B := by
    have hnn : 0 ≤ ∫ x : V, (a * f x - b * g x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have heq : (fun x : V => (a * f x - b * g x) ^ 2) =
        fun x : V => (a ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x)) + b ^ 2 * g x ^ 2 := by
      funext x; ring
    have hi1 := hf2.const_mul (a ^ 2)
    have hi2 := hint.const_mul (2 * a * b)
    have hi3 := hg2.const_mul (b ^ 2)
    have hi12 : Integrable (fun x : V => a ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x)) μ := hi1.sub hi2
    rw [heq, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hA_pos : 0 < A
  · by_cases hB_pos : 0 < B
    · have h_expr := hquad (Real.sqrt B) (Real.sqrt A)
      rw [Real.sq_sqrt hB0, Real.sq_sqrt hA0] at h_expr
      have hp : 0 < Real.sqrt A * Real.sqrt B := mul_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos)
      exact le_of_mul_le_mul_left (by nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0]) hp
    · have hB_eq : B = 0 := le_antisymm (not_lt.mp hB_pos) hB0
      have hC_eq : C = 0 := by
        by_contra hC_ne
        have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_ne)
        have h_expr := hquad 1 ((A + 1) / (2 * C))
        rw [hB_eq, mul_zero, add_zero, one_pow, one_mul, mul_one] at h_expr
        have hmul : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC_pos.ne']
        rw [hmul] at h_expr
        linarith
      change C ≤ Real.sqrt A * Real.sqrt B
      rw [hC_eq, hB_eq, Real.sqrt_zero, mul_zero]
  · have hA_eq : A = 0 := le_antisymm (not_lt.mp hA_pos) hA0
    have hC_eq : C = 0 := by
      by_contra hC_ne
      have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_ne)
      have h_expr := hquad ((B + 1) / (2 * C)) 1
      rw [hA_eq, mul_zero, zero_sub, one_pow, one_mul, mul_one] at h_expr
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
      rw [hmul] at h_expr
      linarith
    change C ≤ Real.sqrt A * Real.sqrt B
    rw [hC_eq, hA_eq, Real.sqrt_zero, zero_mul]

/-- Conditional Gaussian logarithmic Sobolev inequality on velocity fibers over the Gibbs base. -/
theorem conditional_gaussian_lsi
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := gibbsMeasure volume U hZ
    let κ := stdGaussian V
    let π := μ.prod κ
    let ν := π.withDensity (fun p => ENNReal.ofReal (g p))
    klDiv ν (ν.fst.prod κ) ≠ ⊤ ∧
      (klDiv ν (ν.fst.prod κ)).toReal ≤ 2 * ∫ p : P, ‖G p‖ ^ 2 ∂π := by
  intro μ κ π ν
  let q : V → ℝ := fun x => ∫ v, g (x, v) ∂κ
  let h : P → ℝ := fun p => if q p.1 = 0 then 1 else g p / q p.1
  let H : P → V := fun p => if q p.1 = 0 then 0 else (Real.sqrt (q p.1))⁻¹ • G p
  have hsetup := ae_conditional_fiber_setup hZ hg_m hg0 hmass hG hG_mem
  have hG_sq_int : Integrable (fun p : P => ‖G p‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq hG_mem.norm.aestronglyMeasurable).mp hG_mem.norm
  have hE_int : Integrable (fun x : V => ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ) μ :=
    hG_sq_int.integral_prod_left
  have hkl_split : klDiv ν (ν.fst.prod κ) =
      ∫⁻ x, ENNReal.ofReal (q x) *
        klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ ∂μ :=
    klDiv_conditional_eq_lintegral_fiber hg_m hg0 hmass
  have hpt_le : ∀ᵐ x ∂μ,
      ENNReal.ofReal (q x) * klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ ≤
        ENNReal.ofReal (2 * ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ) := by
    filter_upwards [hsetup] with x ⟨_hgx, _hG_sq_x, hwg_x, hH_mem, hscale⟩
    have hh_mx : Measurable (fun v : V => h (x, v)) :=
      (conditional_density_measurable hg_m).comp (measurable_const.prodMk measurable_id)
    have hh_nnx : ∀ᵐ v ∂κ, 0 ≤ h (x, v) :=
      Eventually.of_forall fun v => conditional_density_nonneg hg0 (x, v)
    have hh_massx : (∫ v : V, h (x, v) ∂κ) = 1 := integral_conditional_density x
    obtain ⟨hkl_x_ne_top, hkl_x_le⟩ := gaussian_lsi hh_mx hh_nnx hh_massx hwg_x hH_mem
    have hkl_le_enn : klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ ≤
        ENNReal.ofReal (2 * ∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ) := by
      rw [← ENNReal.ofReal_toReal hkl_x_ne_top]
      exact ENNReal.ofReal_le_ofReal hkl_x_le
    calc
      ENNReal.ofReal (q x) * klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ
          ≤ ENNReal.ofReal (q x) * ENNReal.ofReal (2 * ∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ) :=
        mul_le_mul_of_nonneg_left hkl_le_enn zero_le
      _ = ENNReal.ofReal (2 * (q x * ∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ)) := by
        rw [← ENNReal.ofReal_mul (integral_nonneg fun v => hg0 (x, v))]
        congr 1; ring
      _ ≤ ENNReal.ofReal (2 * ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ) :=
        ENNReal.ofReal_le_ofReal (by linarith)
  have hkl_le : klDiv ν (ν.fst.prod κ) ≤ ENNReal.ofReal (2 * ∫ p : P, ‖G p‖ ^ 2 ∂π) := by
    rw [hkl_split]
    calc
      ∫⁻ x, ENNReal.ofReal (q x) *
          klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (2 * ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ) ∂μ :=
        lintegral_mono_ae hpt_le
      _ = ENNReal.ofReal (∫ x : V, 2 * ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hE_int.const_mul 2)
          (Eventually.of_forall fun x => mul_nonneg (by positivity)
            (integral_nonneg fun _ => sq_nonneg _))).symm
      _ = ENNReal.ofReal (2 * ∫ p : P, ‖G p‖ ^ 2 ∂π) := by
        rw [integral_const_mul, ← integral_prod _ hG_sq_int]
  refine ⟨(lt_of_le_of_lt hkl_le ENNReal.ofReal_lt_top).ne, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) hkl_le

/-- Conditional Gaussian HWI inequality on velocity fibers over the Gibbs base. -/
theorem conditional_gaussian_hwi
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := gibbsMeasure volume U hZ
    let κ := stdGaussian V
    let π := μ.prod κ
    let ν := π.withDensity (fun p => ENNReal.ofReal (g p))
    let q : V → ℝ := fun x => ∫ v, g (x, v) ∂κ
    let h : P → ℝ := fun p => if q p.1 = 0 then 1 else g p / q p.1
    let κ_pm : ProbabilityMeasure V := ⟨κ, inferInstance⟩
    let η_x : V → ProbabilityMeasure V := fun x =>
      ⟨κ.withDensity (fun v => ENNReal.ofReal (h (x, v))),
        isProbabilityMeasure_withDensity_ofReal
          (Eventually.of_forall fun v => conditional_density_nonneg hg0 (x, v))
          (integral_conditional_density x)⟩
    let Wv_sq : ℝ := ∫ x : V, q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2 ∂μ
    (∀ᵐ x ∂μ, wasserstein 2 (η_x x) κ_pm ≠ ⊤) ∧
      Integrable (fun x : V => q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2) μ ∧
      klDiv ν (ν.fst.prod κ) ≠ ⊤ ∧
      (klDiv ν (ν.fst.prod κ)).toReal ≤
        Real.sqrt Wv_sq * Real.sqrt (4 * ∫ p : P, ‖G p‖ ^ 2 ∂π) - (1 / 2 : ℝ) * Wv_sq := by
  intro μ κ π ν q h κ_pm η_x Wv_sq
  let H : P → V := fun p => if q p.1 = 0 then 0 else (Real.sqrt (q p.1))⁻¹ • G p
  have hsetup := ae_conditional_fiber_setup hZ hg_m hg0 hmass hG hG_mem
  have hG_sq_int : Integrable (fun p : P => ‖G p‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq hG_mem.norm.aestronglyMeasurable).mp hG_mem.norm
  let E_x : V → ℝ := fun x => ∫ v : V, ‖G (x, v)‖ ^ 2 ∂κ
  have hE_int : Integrable E_x μ := hG_sq_int.integral_prod_left
  have hE_nn (x : V) : 0 ≤ E_x x := integral_nonneg fun _ => sq_nonneg _
  have hq_meas : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hq_nn (x : V) : 0 ≤ q x := integral_nonneg fun v => hg0 (x, v)
  have hη_meas : Measurable η_x :=
    measurable_probabilityMeasure_withDensity (conditional_density_measurable hg_m) _
  have hW_meas : Measurable (fun x : V => (wasserstein 2 (η_x x) κ_pm).toReal) :=
    ENNReal.measurable_toReal.comp ((measurable_wasserstein_two_left κ_pm).comp hη_meas)
  have hfiber : ∀ᵐ x ∂μ,
      wasserstein 2 (η_x x) κ_pm ≠ ⊤ ∧
      klDiv (η_x x : Measure V) κ ≠ ⊤ ∧
      q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2 ≤ 16 * E_x x ∧
      q x * (klDiv (η_x x : Measure V) κ).toReal ≤
        (Real.sqrt (q x) * (wasserstein 2 (η_x x) κ_pm).toReal) * Real.sqrt (4 * E_x x) -
          (1 / 2 : ℝ) * (q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2) ∧
      q x * (klDiv (η_x x : Measure V) κ).toReal ≤ 2 * E_x x := by
    filter_upwards [hsetup] with x ⟨_hgx, _hG_sq_x, hwg_x, hH_mem, hscale⟩
    have hh_mx : Measurable (fun v : V => h (x, v)) :=
      (conditional_density_measurable hg_m).comp (measurable_const.prodMk measurable_id)
    have hh_nnx : ∀ᵐ v ∂κ, 0 ≤ h (x, v) :=
      Eventually.of_forall fun v => conditional_density_nonneg hg0 (x, v)
    have hh_massx : (∫ v : V, h (x, v) ∂κ) = 1 := integral_conditional_density x
    obtain ⟨hkl_x_ne, hHWI_x⟩ := gaussian_hwi hh_mx hh_nnx hh_massx hwg_x hH_mem
    have hv2_hx : Integrable (fun v : V => ‖v‖ ^ 2 * h (x, v)) κ :=
      integrable_norm_sq_mul_of_klDiv_stdGaussian_ne_top hh_mx.aemeasurable hh_nnx hh_massx hkl_x_ne
    have hη_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(η_x x : Measure V)) < ⊤ := by
      change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) < ⊤
      have hf_ed : Measurable (fun v : V => edist (0 : V) v ^ (2 : ℝ)) :=
        ((continuous_const (y := (0 : V))).edist continuous_id).measurable.pow_const (2 : ℝ)
      rw [lintegral_withDensity_eq_lintegral_mul₀ hh_mx.ennreal_ofReal.aemeasurable hf_ed.aemeasurable]
      have heq : (fun v : V => ENNReal.ofReal (h (x, v)) * edist (0 : V) v ^ (2 : ℝ)) =
          fun v => ENNReal.ofReal (‖v‖ ^ 2 * h (x, v)) := by
        funext v
        have hed : edist (0 : V) v ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [edist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
        rw [hed, ← ENNReal.ofReal_mul (conditional_density_nonneg hg0 (x, v)), mul_comm]
      have hmul_eq : (∫⁻ a : V, ((fun v => ENNReal.ofReal (h (x, v))) * fun v => edist (0 : V) v ^ (2 : ℝ)) a ∂κ) =
          ∫⁻ v : V, ENNReal.ofReal (‖v‖ ^ 2 * h (x, v)) ∂κ :=
        lintegral_congr fun v => by dsimp only [Pi.mul_apply]; exact congrFun heq v
      rw [hmul_eq, ← ofReal_integral_eq_lintegral_ofReal hv2_hx
        (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (conditional_density_nonneg hg0 (x, v)))]
      exact ENNReal.ofReal_lt_top
    have hκ_mom2 : (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂(κ_pm : Measure V)) < ⊤ := by
      change (∫⁻ v : V, edist (0 : V) v ^ (2 : ℝ) ∂κ) < ⊤
      convert lintegral_eNorm_sq_stdGaussian_lt_top (d := d) using 3
      rw [edist_zero_left]
      rfl
    have hW_ne_top : wasserstein 2 (η_x x) κ_pm ≠ ⊤ :=
      (wasserstein_lt_top (by norm_num : (1 : ℝ) ≤ 2) (0 : V) hη_mom2 hκ_mom2).ne
    let Wx := (wasserstein 2 (η_x x) κ_pm).toReal
    let Ix := ∫ v : V, ‖H (x, v)‖ ^ 2 ∂κ
    change (klDiv (η_x x : Measure V) κ).toReal ≤ Wx * Real.sqrt (4 * Ix) - (1 / 2 : ℝ) * Wx ^ 2 at hHWI_x
    have hWx_nn : 0 ≤ Wx := ENNReal.toReal_nonneg
    have hIx_nn : 0 ≤ Ix := integral_nonneg fun _ => sq_nonneg _
    have hkl_nn : 0 ≤ (klDiv (η_x x : Measure V) κ).toReal := ENNReal.toReal_nonneg
    have hW_le_sqrt : Wx ≤ 2 * Real.sqrt (4 * Ix) := by
      have h1 : (1 / 2 : ℝ) * Wx ^ 2 ≤ Wx * Real.sqrt (4 * Ix) := by linarith
      by_cases hW0 : Wx = 0
      · rw [hW0]; positivity
      · have hW_pos : 0 < Wx := lt_of_le_of_ne hWx_nn (Ne.symm hW0)
        have h2 : (1 / 2 : ℝ) * Wx ≤ Real.sqrt (4 * Ix) := by
          nlinarith
        linarith
    have hW_sq_le : Wx ^ 2 ≤ 16 * Ix := by
      have h1 : Wx ^ 2 ≤ (2 * Real.sqrt (4 * Ix)) ^ 2 :=
        pow_le_pow_left₀ hWx_nn hW_le_sqrt 2
      have h2 : (2 * Real.sqrt (4 * Ix)) ^ 2 = 16 * Ix := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      exact h1.trans_eq h2
    have hqW_sq_le : q x * Wx ^ 2 ≤ 16 * E_x x := by
      calc
        q x * Wx ^ 2 ≤ q x * (16 * Ix) := mul_le_mul_of_nonneg_left hW_sq_le (hq_nn x)
        _ = 16 * (q x * Ix) := by ring
        _ ≤ 16 * E_x x := mul_le_mul_of_nonneg_left hscale (by positivity)
    have hcross_eq : q x * (Wx * Real.sqrt (4 * Ix)) =
        (Real.sqrt (q x) * Wx) * Real.sqrt (4 * q x * Ix) := by
      calc
        q x * (Wx * Real.sqrt (4 * Ix)) =
            (Real.sqrt (q x) * Real.sqrt (q x)) * (Wx * Real.sqrt (4 * Ix)) := by
          rw [Real.mul_self_sqrt (hq_nn x)]
        _ = (Real.sqrt (q x) * Wx) * (Real.sqrt (q x) * Real.sqrt (4 * Ix)) := by ring
        _ = (Real.sqrt (q x) * Wx) * Real.sqrt (q x * (4 * Ix)) := by
          rw [← Real.sqrt_mul (hq_nn x)]
        _ = (Real.sqrt (q x) * Wx) * Real.sqrt (4 * q x * Ix) := by congr 2; ring
    have hcross_le : q x * (Wx * Real.sqrt (4 * Ix)) ≤
        (Real.sqrt (q x) * Wx) * Real.sqrt (4 * E_x x) := by
      rw [hcross_eq]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (mul_nonneg (Real.sqrt_nonneg _) hWx_nn)
    have hqHWI : q x * (klDiv (η_x x : Measure V) κ).toReal ≤
        (Real.sqrt (q x) * Wx) * Real.sqrt (4 * E_x x) - (1 / 2 : ℝ) * (q x * Wx ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hHWI_x (hq_nn x)
      rw [mul_sub] at hm
      linarith
    have hqLSI : q x * (klDiv (η_x x : Measure V) κ).toReal ≤ 2 * E_x x := by
      have hkl_lsi : (klDiv (η_x x : Measure V) κ).toReal ≤ 2 * Ix := by
        have hq' : Wx * Real.sqrt (4 * Ix) - (1 / 2 : ℝ) * Wx ^ 2 ≤ 2 * Ix := by
          nlinarith [sq_nonneg (Wx - Real.sqrt (4 * Ix)), Real.sq_sqrt (by positivity : 0 ≤ 4 * Ix)]
        exact hHWI_x.trans hq'
      calc
        q x * (klDiv (η_x x : Measure V) κ).toReal ≤ q x * (2 * Ix) :=
          mul_le_mul_of_nonneg_left hkl_lsi (hq_nn x)
        _ = 2 * (q x * Ix) := by ring
        _ ≤ 2 * E_x x := mul_le_mul_of_nonneg_left hscale (by positivity)
    exact ⟨hW_ne_top, hkl_x_ne, hqW_sq_le, hqHWI, hqLSI⟩
  have hW_ne_ae : ∀ᵐ x ∂μ, wasserstein 2 (η_x x) κ_pm ≠ ⊤ :=
    hfiber.mono fun _ h => h.1
  have hWv_int : Integrable (fun x : V => q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2) μ := by
    refine (hE_int.const_mul 16).mono'
      ((hq_meas.mul (hW_meas.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [hfiber] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hq_nn x) (sq_nonneg _))]
    exact hx.2.2.1
  have hkl_all_ne_top : klDiv ν (ν.fst.prod κ) ≠ ⊤ :=
    (conditional_gaussian_lsi hZ hg_m hg0 hmass hG hG_mem).1
  have hkl_meas : Measurable (fun x : V => klDiv (η_x x : Measure V) κ) := by
    change Measurable (fun x : V => klDiv (κ.withDensity (fun v => ENNReal.ofReal (h (x, v)))) κ)
    exact measurable_fiber_klDiv_of_normalized_density
      (conditional_density_measurable hg_m) (conditional_density_nonneg hg0)
      integral_conditional_density
  have hkl_real_int : Integrable (fun x : V => q x * (klDiv (η_x x : Measure V) κ).toReal) μ := by
    refine (hE_int.const_mul 2).mono'
      ((hq_meas.mul (ENNReal.measurable_toReal.comp hkl_meas)).aestronglyMeasurable) ?_
    filter_upwards [hfiber] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hq_nn x) ENNReal.toReal_nonneg)]
    exact hx.2.2.2.2
  have hkl_eq_int : (klDiv ν (ν.fst.prod κ)).toReal =
      ∫ x : V, q x * (klDiv (η_x x : Measure V) κ).toReal ∂μ := by
    have hsplit : klDiv ν (ν.fst.prod κ) = ∫⁻ x, ENNReal.ofReal (q x) * klDiv (η_x x : Measure V) κ ∂μ :=
      klDiv_conditional_eq_lintegral_fiber hg_m hg0 hmass
    have hcon : (fun x : V => ENNReal.ofReal (q x) * klDiv (η_x x : Measure V) κ) =ᵐ[μ]
        fun x : V => ENNReal.ofReal (q x * (klDiv (η_x x : Measure V) κ).toReal) := by
      filter_upwards [hfiber] with x hx
      conv_lhs => rw [← ENNReal.ofReal_toReal hx.2.1, ← ENNReal.ofReal_mul (hq_nn x)]
    rw [hsplit, lintegral_congr_ae hcon, ← ofReal_integral_eq_lintegral_ofReal hkl_real_int
      (Eventually.of_forall fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hq_nn x) ENNReal.toReal_nonneg)]
  let f_cs : V → ℝ := fun x => Real.sqrt (q x) * (wasserstein 2 (η_x x) κ_pm).toReal
  let g_cs : V → ℝ := fun x => Real.sqrt (4 * E_x x)
  have hf_cs_sq : Integrable (fun x : V => f_cs x ^ 2) μ := by
    refine hWv_int.congr (Eventually.of_forall fun x => ?_)
    dsimp only [f_cs]
    rw [mul_pow, Real.sq_sqrt (hq_nn x)]
  have hg_cs_sq : Integrable (fun x : V => g_cs x ^ 2) μ := by
    refine (hE_int.const_mul 4).congr (Eventually.of_forall fun x => ?_)
    dsimp only [g_cs]
    rw [Real.sq_sqrt (by positivity)]
  obtain ⟨hcross_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt
    (fun x => mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
    (fun x => Real.sqrt_nonneg _)
    ((hq_meas.sqrt.mul hW_meas).aestronglyMeasurable)
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hE_int.aestronglyMeasurable.const_mul 4))
    hf_cs_sq hg_cs_sq
  have hcs_rw : (∫ x : V, f_cs x * g_cs x ∂μ) ≤
      Real.sqrt Wv_sq * Real.sqrt (4 * ∫ p : P, ‖G p‖ ^ 2 ∂π) := by
    have hA : (∫ x : V, f_cs x ^ 2 ∂μ) = Wv_sq := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [f_cs]
      rw [mul_pow, Real.sq_sqrt (hq_nn x)]
    have hB : (∫ x : V, g_cs x ^ 2 ∂μ) = 4 * ∫ p : P, ‖G p‖ ^ 2 ∂π := by
      have heq : (fun x : V => g_cs x ^ 2) = fun x : V => 4 * E_x x := by
        funext x; dsimp only [g_cs]; exact Real.sq_sqrt (by positivity)
      rw [heq, integral_const_mul, ← integral_prod _ hG_sq_int]
    rwa [hA, hB] at hcs
  have hint_hwi : (klDiv ν (ν.fst.prod κ)).toReal ≤
      (∫ x : V, f_cs x * g_cs x ∂μ) - (1 / 2 : ℝ) * Wv_sq := by
    rw [hkl_eq_int]
    have hle := integral_mono_ae hkl_real_int (hcross_int.sub (hWv_int.const_mul (1 / 2 : ℝ)))
      (hfiber.mono fun _ hx => hx.2.2.2.1)
    change _ ≤ ∫ x : V, f_cs x * g_cs x - (1 / 2 : ℝ) * (q x * (wasserstein 2 (η_x x) κ_pm).toReal ^ 2) ∂μ at hle
    rwa [integral_sub hcross_int (hWv_int.const_mul (1 / 2 : ℝ)), integral_const_mul] at hle
  exact ⟨hW_ne_ae, hWv_int, hkl_all_ne_top, hint_hwi.trans (by linarith [hcs_rw])⟩

/-- Finite velocityFisher / L² weak velocity gradient implies integrability of the
velocity second moment `‖v‖² g` under the Gibbs product measure. -/
theorem integrable_velocity_norm_sq_mul_of_memLp_weakGrad
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    Integrable (fun p : P => ‖p.2‖ ^ 2 * g p)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  let μ := gibbsMeasure volume U hZ
  let κ := stdGaussian V
  let π := μ.prod κ
  let ν := π.withDensity (fun p => ENNReal.ofReal (g p))
  let q : V → ℝ := fun x => ∫ v, g (x, v) ∂κ
  let h : P → ℝ := fun p => if q p.1 = 0 then 1 else g p / q p.1
  have hqm : Measurable q := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hhm : Measurable h := conditional_density_measurable hg_m
  have hhn : ∀ p, 0 ≤ h p := conditional_density_nonneg hg0
  have hh1 : ∀ x, ∫ v, h (x, v) ∂κ = 1 := integral_conditional_density
  let η : Measure V := μ.withDensity (fun x => ENNReal.ofReal (q x))
  have hq_int : Integrable q μ := (integrable_of_integral_eq_one hmass).integral_prod_left
  have hq_mass : ∫ x, q x ∂μ = 1 := by
    rw [← hmass, integral_prod _ (integrable_of_integral_eq_one hmass)]
  have hq_nn : ∀ x, 0 ≤ q x := fun x => integral_nonneg fun v => hg0 (x, v)
  have _ : IsProbabilityMeasure η :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hq_nn) hq_mass
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hg0) hmass
  have hdis : (η.prod κ).withDensity (fun p => ENNReal.ofReal (h p)) = ν :=
    conditional_density_disintegration hg_m hg0 hmass
  have hη_fst : ν.fst = η := by
    have h1 := congrArg Measure.fst hdis
    rw [← h1]
    ext s hs
    rw [Measure.fst_apply hs, ← Set.prod_univ, withDensity_apply _ (hs.prod MeasurableSet.univ),
      ← lintegral_indicator (hs.prod MeasurableSet.univ),
      lintegral_prod _ (hhm.ennreal_ofReal.indicator (hs.prod MeasurableSet.univ)).aemeasurable]
    have heq_f : (fun x => ∫⁻ v, (s ×ˢ univ).indicator (fun p : P => ENNReal.ofReal (h p)) (x, v) ∂κ) =
        s.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ s
      · have hind : (fun v => (s ×ˢ univ).indicator (fun p : P => ENNReal.ofReal (h p)) (x, v)) =
            fun v => ENNReal.ofReal (h (x, v)) := by
          funext v; simp [hx]
        rw [hind, Set.indicator_of_mem hx]
        have hi_x : Integrable (fun v => h (x, v)) κ := integrable_of_integral_eq_one (hh1 x)
        rw [← ofReal_integral_eq_lintegral_ofReal hi_x (Eventually.of_forall fun v => hhn (x, v)),
          hh1 x, ENNReal.ofReal_one]
      · have hind : (fun v => (s ×ˢ univ).indicator (fun p : P => ENNReal.ofReal (h p)) (x, v)) =
            fun _ => (0 : ℝ≥0∞) := by
          funext v; simp [hx]
        rw [hind, Set.indicator_of_notMem hx, lintegral_zero]
    rw [heq_f, lintegral_indicator hs, setLIntegral_one]
  have hkl_ne : klDiv ((η.prod κ).withDensity (fun p => ENNReal.ofReal (h p))) (η.prod κ) ≠ ⊤ := by
    rw [hdis, ← hη_fst]
    exact (conditional_gaussian_lsi hZ hg_m hg0 hmass hG hG_mem).1
  have h_lint : (∫⁻ p : P, ENNReal.ofReal (h p) ∂(η.prod κ)) = 1 := by
    have h1 := withDensity_apply (μ := η.prod κ) (fun p : P => ENNReal.ofReal (h p)) MeasurableSet.univ
    rw [Measure.restrict_univ, hdis] at h1
    simpa only [measure_univ] using h1.symm
  have hh_int : Integrable h (η.prod κ) := by
    refine ⟨hhm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hhn), h_lint]
    exact ENNReal.one_lt_top
  have hh_mass : ∫ p : P, h p ∂(η.prod κ) = 1 := by
    rw [integral_prod _ hh_int]
    simp only [hh1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  let φ : P → ℝ := fun p => (1 / 4 : ℝ) * ‖p.2‖ ^ 2
  have hφ_m : AEMeasurable φ (η.prod κ) :=
    ((continuous_norm.comp continuous_snd).pow 2 |>.const_mul (1 / 4 : ℝ)).measurable.aemeasurable
  have hφ_nn : ∀ᵐ p ∂(η.prod κ), 0 ≤ φ p := Eventually.of_forall fun p => by dsimp [φ]; positivity
  have hφ_exp : Integrable (fun p : P => Real.exp (φ p)) (η.prod κ) :=
    integrable_exp_quarter_norm_sq_stdGaussian.comp_snd (μ := η)
  have hφ_ν : Integrable φ ν := by
    rw [← hdis]
    exact integrable_withDensity_of_klDiv_ne_top_of_integrable_exp hhm.aemeasurable
      (Eventually.of_forall hhn) hh_mass hkl_ne hφ_m hφ_nn hφ_exp
  change Integrable φ (π.withDensity (fun p => ENNReal.ofReal (g p))) at hφ_ν
  rw [integrable_withDensity_iff_integrable_smul₀' hg_m.ennreal_ofReal.aemeasurable
    (ae_of_all π fun _ => ENNReal.ofReal_lt_top)] at hφ_ν
  refine (hφ_ν.const_mul 4).congr (Eventually.of_forall fun p => ?_)
  dsimp only [φ]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hg0 p)]
  ring

/-- Conditional Gaussian score-mean identity on `μ`-a.e. velocity fiber, both
unweighted and normalized by the marginal `q`. -/
theorem ae_conditional_score_mean
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := gibbsMeasure volume U hZ
    let κ := stdGaussian V
    let q : V → ℝ := fun x => ∫ v, g (x, v) ∂κ
    let h : P → ℝ := fun p => if q p.1 = 0 then 1 else g p / q p.1
    let H : P → V := fun p => if q p.1 = 0 then 0 else (Real.sqrt (q p.1))⁻¹ • G p
    ∀ᵐ x ∂μ,
      Integrable (fun v : V => (2 * Real.sqrt (g (x, v))) • G (x, v)) κ ∧
      Integrable (fun v : V => g (x, v) • v) κ ∧
      (∫ v : V, (2 * Real.sqrt (g (x, v))) • G (x, v) ∂κ) = ∫ v : V, g (x, v) • v ∂κ ∧
      (∫ v : V, (2 * Real.sqrt (h (x, v))) • H (x, v) ∂κ) = ∫ v : V, h (x, v) • v ∂κ := by
  intro μ κ q h H
  let π := μ.prod κ
  have hsetup := ae_conditional_fiber_setup hZ hg_m hg0 hmass hG hG_mem
  have hzero := ae_fiber_eq_zero_of_marginal_zero (integrable_of_integral_eq_one hmass) hg0
  filter_upwards [hsetup, hzero] with x ⟨_hgx, _hG_sq_x, hwg_x, hH_mem, _hscale⟩ hzx
  have hh_mx : Measurable (fun v : V => h (x, v)) :=
    (conditional_density_measurable hg_m).comp (measurable_const.prodMk measurable_id)
  have hh_nnx : ∀ᵐ v ∂κ, 0 ≤ h (x, v) :=
    Eventually.of_forall fun v => conditional_density_nonneg hg0 (x, v)
  have hh_massx : (∫ v : V, h (x, v) ∂κ) = 1 := integral_conditional_density x
  obtain ⟨hi_hG, hi_hv, hid_h⟩ := gaussian_score_mean hh_mx hh_nnx hh_massx hwg_x hH_mem
  by_cases hq : q x = 0
  · have hgx0 : ∀ᵐ v ∂κ, g (x, v) = 0 := hzx hq
    have hs_ae : (fun v : V => (2 * Real.sqrt (g (x, v))) • G (x, v)) =ᵐ[κ] fun _ => (0 : V) :=
      hgx0.mono fun v hv => by dsimp only; rw [hv, Real.sqrt_zero, mul_zero, zero_smul]
    have hv_ae : (fun v : V => g (x, v) • v) =ᵐ[κ] fun _ => (0 : V) :=
      hgx0.mono fun v hv => by dsimp only; rw [hv, zero_smul]
    have h0_G : Integrable (fun _ : V => (0 : V)) κ := integrable_zero V V κ
    refine ⟨h0_G.congr hs_ae.symm, h0_G.congr hv_ae.symm, ?_, hid_h⟩
    rw [integral_congr_ae hs_ae, integral_congr_ae hv_ae]
  · have hq_nn : 0 ≤ q x := integral_nonneg fun v => hg0 (x, v)
    have hq_pos : 0 < q x := lt_of_le_of_ne hq_nn (Ne.symm hq)
    have hs_eq (v : V) : q x • ((2 * Real.sqrt (h (x, v))) • H (x, v)) =
        (2 * Real.sqrt (g (x, v))) • G (x, v) := by
      dsimp only [h, H]
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq hq),
        ite_eq_right_iff.mpr (fun heq => absurd heq hq),
        Real.sqrt_div (hg0 (x, v)), smul_smul, smul_smul]
      congr 1
      have hsq : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp [hsq]
      rw [Real.sq_sqrt hq_nn, mul_comm]
    have hv_eq (v : V) : q x • (h (x, v) • v) = g (x, v) • v := by
      dsimp only [h]
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq hq), smul_smul, mul_div_cancel₀ _ hq]
    refine ⟨(hi_hG.smul (q x)).congr (Eventually.of_forall fun v => hs_eq v),
      (hi_hv.smul (q x)).congr (Eventually.of_forall fun v => hv_eq v), ?_, hid_h⟩
    have hl : (∫ v : V, (2 * Real.sqrt (g (x, v))) • G (x, v) ∂κ) =
        q x • ∫ v : V, (2 * Real.sqrt (h (x, v))) • H (x, v) ∂κ := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun v => (hs_eq v).symm)
    have hr : (∫ v : V, g (x, v) • v ∂κ) = q x • ∫ v : V, h (x, v) • v ∂κ := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun v => (hv_eq v).symm)
    rw [hl, hr, hid_h]

/-- Joint Gibbs-product pairing identity between the velocity score `(2 √g) • G`
and any spatial vector field `ξ ∈ L²(q μ)`. -/
theorem integral_velocity_score_inner_spatial_eq
    {U : V → ℝ} (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hmass : (∫ p, g p ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    {G : P → V}
    (hG : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun p => Real.sqrt (g p)) G)
    (hG_mem : MemLp G 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ξ : V → V} (hξ_m : AEMeasurable ξ (gibbsMeasure volume U hZ))
    (hξ_int : Integrable (fun x : V => (∫ v, g (x, v) ∂stdGaussian V) * ‖ξ x‖ ^ 2)
      (gibbsMeasure volume U hZ)) :
    let μ := gibbsMeasure volume U hZ
    let κ := stdGaussian V
    let π := μ.prod κ
    Integrable (fun p : P => ⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫) π ∧
      Integrable (fun p : P => g p * ⟪p.2, ξ p.1⟫) π ∧
      (∫ p : P, ⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫ ∂π) =
        ∫ p : P, g p * ⟪p.2, ξ p.1⟫ ∂π := by
  intro μ κ π
  let ξ₀ : V → V := hξ_m.mk ξ
  have hξ₀_sm : StronglyMeasurable ξ₀ := hξ_m.measurable_mk.stronglyMeasurable
  have hξ_eq : ξ =ᵐ[μ] ξ₀ := hξ_m.ae_eq_mk
  have hξ_prod_sm : AEStronglyMeasurable (fun p : P => ξ p.1) π := by
    refine (hξ₀_sm.comp_measurable measurable_fst).aestronglyMeasurable.congr ?_
    exact (Measure.quasiMeasurePreserving_fst.ae hξ_eq).mono fun _ hx => hx.symm
  have hξ_prod_int : Integrable (fun p : P => g p * ‖ξ p.1‖ ^ 2) π := by
    have hcon_fn : (fun p : P => g p * ‖ξ p.1‖ ^ 2) =ᵐ[π] fun p : P => g p * ‖ξ₀ p.1‖ ^ 2 :=
      (Measure.quasiMeasurePreserving_fst.ae hξ_eq).mono fun p hp => by dsimp only; rw [hp]
    have hcon_base : (fun x : V => (∫ v, g (x, v) ∂κ) * ‖ξ x‖ ^ 2) =ᵐ[μ]
        fun x : V => (∫ v, g (x, v) ∂κ) * ‖ξ₀ x‖ ^ 2 :=
      hξ_eq.mono fun x hx => by dsimp only; rw [hx]
    have hξ₀_base : Integrable (fun x : V => (∫ v, g (x, v) ∂κ) * ‖ξ₀ x‖ ^ 2) μ :=
      hξ_int.congr hcon_base
    have hg_prod_sm : AEStronglyMeasurable (fun p : P => g p * ‖ξ₀ p.1‖ ^ 2) π :=
      (hg_m.mul ((hξ₀_sm.measurable.comp measurable_fst).norm.pow_const 2)).aestronglyMeasurable
    have h_lint : (∫⁻ p : P, ENNReal.ofReal (g p * ‖ξ₀ p.1‖ ^ 2) ∂π) < ⊤ := by
      have hm_enn : Measurable (fun p : P => ENNReal.ofReal (g p * ‖ξ₀ p.1‖ ^ 2)) :=
        (hg_m.mul ((hξ₀_sm.measurable.comp measurable_fst).norm.pow_const 2)).ennreal_ofReal
      rw [lintegral_prod _ hm_enn.aemeasurable]
      have hfib_ae : ∀ᵐ x ∂μ, (∫⁻ v : V, ENNReal.ofReal (g (x, v) * ‖ξ₀ x‖ ^ 2) ∂κ) =
          ENNReal.ofReal ((∫ v, g (x, v) ∂κ) * ‖ξ₀ x‖ ^ 2) := by
        filter_upwards [(integrable_of_integral_eq_one hmass).prod_right_ae] with x hgx
        have hmul_int : Integrable (fun v => g (x, v) * ‖ξ₀ x‖ ^ 2) κ := hgx.mul_const _
        rw [← ofReal_integral_eq_lintegral_ofReal hmul_int
          (Eventually.of_forall fun v => mul_nonneg (hg0 (x, v)) (sq_nonneg _)),
          integral_mul_const]
      rw [lintegral_congr_ae hfib_ae, ← ofReal_integral_eq_lintegral_ofReal hξ₀_base
        (Eventually.of_forall fun x => mul_nonneg (integral_nonneg fun v => hg0 (x, v)) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hi_ξ₀ : Integrable (fun p : P => g p * ‖ξ₀ p.1‖ ^ 2) π :=
      ⟨hg_prod_sm, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun p => mul_nonneg (hg0 p) (sq_nonneg _))).mpr h_lint⟩
    exact hi_ξ₀.congr hcon_fn.symm
  have hG_sq_int : Integrable (fun p : P => ‖G p‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq hG_mem.norm.aestronglyMeasurable).mp hG_mem.norm
  have hv2_int : Integrable (fun p : P => ‖p.2‖ ^ 2 * g p) π :=
    integrable_velocity_norm_sq_mul_of_memLp_weakGrad hZ hg_m hg0 hmass hG hG_mem
  have hint_lhs : Integrable (fun p : P => ⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫) π := by
    have hsm : AEStronglyMeasurable (fun p : P => ⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫) π :=
      ((hg_m.sqrt.const_mul 2).aestronglyMeasurable.smul hG_mem.aestronglyMeasurable).inner
        hξ_prod_sm
    refine (hξ_prod_int.add hG_sq_int).mono' hsm (Eventually.of_forall fun p => ?_)
    have hnn : 0 ≤ Real.sqrt (g p) := Real.sqrt_nonneg _
    have h1 : ‖⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫‖ ≤ 2 * (Real.sqrt (g p) * ‖ξ p.1‖) * ‖G p‖ := by
      calc
        ‖⟪(2 * Real.sqrt (g p)) • G p, ξ p.1⟫‖
            ≤ ‖(2 * Real.sqrt (g p)) • G p‖ * ‖ξ p.1‖ := norm_inner_le_norm _ _
        _ = (2 * Real.sqrt (g p)) * ‖G p‖ * ‖ξ p.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ = 2 * (Real.sqrt (g p) * ‖ξ p.1‖) * ‖G p‖ := by ring
    have h2 : 2 * (Real.sqrt (g p) * ‖ξ p.1‖) * ‖G p‖ ≤ g p * ‖ξ p.1‖ ^ 2 + ‖G p‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (g p) * ‖ξ p.1‖ - ‖G p‖) ^ 2 := sq_nonneg _
      have hgsq : Real.sqrt (g p) ^ 2 = g p := Real.sq_sqrt (hg0 p)
      nlinarith
    exact h1.trans h2
  have hint_rhs : Integrable (fun p : P => g p * ⟪p.2, ξ p.1⟫) π := by
    have hsm : AEStronglyMeasurable (fun p : P => g p * ⟪p.2, ξ p.1⟫) π :=
      hg_m.aestronglyMeasurable.mul
        (continuous_snd.measurable.aestronglyMeasurable.inner hξ_prod_sm)
    refine ((hv2_int.const_mul (1 / 2 : ℝ)).add (hξ_prod_int.const_mul (1 / 2 : ℝ))).mono' hsm
      (Eventually.of_forall fun p => ?_)
    have h1 : ‖g p * ⟪p.2, ξ p.1⟫‖ ≤ g p * (‖p.2‖ * ‖ξ p.1‖) := by
      rw [norm_mul, Real.norm_of_nonneg (hg0 p)]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hg0 p)
    have h2 : g p * (‖p.2‖ * ‖ξ p.1‖) ≤ (1 / 2 : ℝ) * (‖p.2‖ ^ 2 * g p) +
        (1 / 2 : ℝ) * (g p * ‖ξ p.1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖p.2‖ - ‖ξ p.1‖), hg0 p]
    exact h1.trans h2
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  rw [integral_prod _ hint_lhs, integral_prod _ hint_rhs]
  refine integral_congr_ae ?_
  filter_upwards [ae_conditional_score_mean hZ hg_m hg0 hmass hG hG_mem] with x
    ⟨hx_score, hx_vel, hx_eq, _⟩
  have hl : (∫ v : V, ⟪(2 * Real.sqrt (g (x, v))) • G (x, v), ξ x⟫ ∂κ) =
      ⟪ξ x, ∫ v : V, (2 * Real.sqrt (g (x, v))) • G (x, v) ∂κ⟫ := by
    rw [← integral_inner hx_score (ξ x)]
    exact integral_congr_ae (Eventually.of_forall fun v => real_inner_comm (ξ x) _)
  have hr : (∫ v : V, g (x, v) * ⟪v, ξ x⟫ ∂κ) =
      ⟪ξ x, ∫ v : V, g (x, v) • v ∂κ⟫ := by
    rw [← integral_inner hx_vel (ξ x)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [inner_smul_right, real_inner_comm (ξ x) v]
  rw [hl, hr, hx_eq]

end ConditionalGaussianInequalities

end SpaceTimeHWI.Probability
