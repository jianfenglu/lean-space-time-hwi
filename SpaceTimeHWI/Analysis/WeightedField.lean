/-
Weighted L2 tests and distributional identification of weighted fields.
-/
module

public import SpaceTimeHWI.Analysis.SquareRoot
public import SpaceTimeHWI.Analysis.HilbertConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-!
# Weighted fields

This file develops ordinary analytic steps for Lemma A.2 of
Li--Lu, arXiv:2611.04831v2. It uses actual Lp representatives and actual test
integrals. The square-root density is allowed to vanish. No conclusion about
the quotient field or its strong convergence is assumed as a source premise.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

section BoundedTests

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f h : α → ℝ} {g : α → F} {c : ℝ}

/-- Multiplying a scalar L2 function by a bounded measurable vector test gives
an actual vector-valued L2 function. -/
theorem memLp_smul_of_bounded (hf : MemLp f 2 μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ c) :
    MemLp (fun x => f x • g x) 2 μ := by
  apply hf.of_le_mul (c := c) (hf.aestronglyMeasurable.smul hg)
  filter_upwards [hb] with x hx
  rw [Pi.smul_apply', norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- A fixed bounded test multiplies the L2 distance by at most its bound. -/
theorem norm_smul_toLp_sub_le (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ c) :
    ‖(memLp_smul_of_bounded hf hg hb).toLp (fun x => f x • g x) -
        (memLp_smul_of_bounded hh hg hb).toLp (fun x => h x • g x)‖ ≤
      c * ‖hf.toLp f - hh.toLp h‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards
    [Lp.coeFn_sub ((memLp_smul_of_bounded hf hg hb).toLp (fun x => f x • g x))
      ((memLp_smul_of_bounded hh hg hb).toLp (fun x => h x • g x)),
      (memLp_smul_of_bounded hf hg hb).coeFn_toLp,
      (memLp_smul_of_bounded hh hg hb).coeFn_toLp,
      Lp.coeFn_sub (hf.toLp f) (hh.toLp h), hf.coeFn_toLp, hh.coeFn_toLp, hb]
    with x hsub hleft hright hbase hf' hh' hbound
  simp only [hsub, Pi.sub_apply, hleft, hright, hbase, hf', hh']
  rw [← sub_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- Strong L2 convergence is preserved by multiplication with a fixed bounded
measurable vector test. -/
theorem tendsto_smul_toLp_of_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → α → ℝ} {h : α → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hh : MemLp h 2 μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ c)
    (ht : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hh.toLp h))) :
    Tendsto
      (fun i => (memLp_smul_of_bounded (hf i) hg hb).toLp (fun x => f i x • g x)) l
      (𝓝 ((memLp_smul_of_bounded hh hg hb).toLp (fun x => h x • g x))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun i => norm_smul_toLp_sub_le (hf i) hh hg hb) ?_
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul c

end BoundedTests

section DistributionalIdentification

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {μ : Measure X} {Ω : Set X}

/-- Distributional convergence identifies the density-weighted weak L2 limit
on the original open domain. The tests are smooth functions compactly supported
inside that domain. This is the identification step of Lemma A.2, before the
zero-density energy argument. -/
theorem ae_sqrt_smul_eq_of_distributional_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ}
    {q : ℕ → Lp F 2 (μ.restrict Ω)} {b : Lp F 2 (μ.restrict Ω)}
    {B : X → F} {c : ℝ}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hq : ∀ n, ‖q n‖ ≤ c)
    (hweak : ∀ w : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n => ⟪q n, w⟫_ℝ) atTop (𝓝 ⟪b, w⟫_ℝ))
    (hB : Integrable B (μ.restrict Ω))
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r n x) • q n x) ∂μ.restrict Ω) atTop
        (𝓝 (∫ x, φ x • B x ∂μ.restrict Ω))) :
    ∀ᵐ x ∂μ.restrict Ω, Real.sqrt (s x) • b x = B x := by
  let ν := μ.restrict Ω
  have hprod : Integrable (fun x => Real.sqrt (s x) • b x) ν :=
    memLp_one_iff_integrable.mp ((memLp_sqrt_of_integrable hs hsn).smul (Lp.memLp b))
  have heq : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • (Real.sqrt (s x) • b x) ∂ν) = ∫ x, φ x • B x ∂ν := by
    intro φ hφ hc hsupport
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hφa : AEStronglyMeasurable φ ν := hφ.continuous.aestronglyMeasurable
    have hφb : ∀ᵐ x ∂ν, ‖φ x‖ ≤ M :=
      Eventually.of_forall fun x => hM (Set.mem_range_self x)
    apply ext_inner_left ℝ
    intro w
    let g : X → F := fun x => φ x • w
    have hg : AEStronglyMeasurable g ν := hφa.smul aestronglyMeasurable_const
    have hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ M * ‖w‖ := by
      filter_upwards [hφb] with x hx
      change ‖φ x • w‖ ≤ M * ‖w‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have htests := tendsto_smul_toLp_of_tendsto
      (fun n => memLp_sqrt_of_integrable (hr n) (hrn n))
      (memLp_sqrt_of_integrable hs hsn) hg hb
      (tendsto_sqrt_toLp_of_tendsto_toL1 hr hs hrn hsn hrconv)
    have hw := tendsto_inner_moving_test (Eventually.of_forall hq) htests (hweak _)
    have hpair (f : X → ℝ) (hf : MemLp f 2 ν) (a : Lp F 2 ν) :
        ⟪a, (memLp_smul_of_bounded hf hg hb).toLp (fun x => f x • g x)⟫_ℝ =
          ⟪w, ∫ x, φ x • (f x • a x) ∂ν⟫_ℝ := by
      have hp : Integrable (fun x => f x • a x) ν :=
        memLp_one_iff_integrable.mp (hf.smul (Lp.memLp a))
      have hpt : Integrable (fun x => φ x • (f x • a x)) ν := by
        simpa only [Pi.smul_def'] using hp.bdd_smul M hφa hφb
      rw [← integral_inner (𝕜 := ℝ) hpt w, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(memLp_smul_of_bounded hf hg hb).coeFn_toLp] with x hx
      rw [hx]
      change ⟪a x, f x • (φ x • w)⟫_ℝ = ⟪w, φ x • (f x • a x)⟫_ℝ
      simp only [inner_smul_right, real_inner_comm (a x) w]
      ring
    have hp := hw.congr' (Eventually.of_forall fun n =>
      hpair (fun x => Real.sqrt (r n x)) (memLp_sqrt_of_integrable (hr n) (hrn n)) (q n))
    rw [hpair (fun x => Real.sqrt (s x)) (memLp_sqrt_of_integrable hs hsn) b] at hp
    have hd := (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w)).inner
      (𝕜 := ℝ) (hdist φ hφ hc hsupport)
    exact tendsto_nhds_unique hp hd
  have hz : ∀ᵐ x ∂μ, x ∈ Ω → Real.sqrt (s x) • b x - B x = 0 := by
    have hdiff : IntegrableOn (fun x => Real.sqrt (s x) • b x - B x) Ω μ := by
      simpa only [IntegrableOn, Pi.sub_def, ν] using hprod.sub hB
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff.locallyIntegrableOn
    intro φ hφ hc hsupport
    have hout : ∀ x, x ∉ Ω → φ x • (Real.sqrt (s x) • b x - B x) = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsupport ht)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hout]
    simp_rw [smul_sub]
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hφa : AEStronglyMeasurable φ ν := hφ.continuous.aestronglyMeasurable
    have hφb : ∀ᵐ x ∂ν, ‖φ x‖ ≤ M :=
      Eventually.of_forall fun x => hM (Set.mem_range_self x)
    have hpi : Integrable (fun x => φ x • (Real.sqrt (s x) • b x)) ν := by
      simpa only [Pi.smul_def'] using hprod.bdd_smul M hφa hφb
    have hBi : Integrable (fun x => φ x • B x) ν := by
      simpa only [Pi.smul_def'] using hB.bdd_smul M hφa hφb
    rw [integral_sub hpi hBi, sub_eq_zero]
    exact heq φ hφ hc hsupport
  exact ((ae_restrict_iff' hΩ.measurableSet).mpr hz).mono fun x hx => sub_eq_zero.mp hx

end DistributionalIdentification

end SpaceTimeHWI.Analysis

end
