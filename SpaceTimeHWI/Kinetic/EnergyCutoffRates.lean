module

public import SpaceTimeHWI.Kinetic.EnergyCutoff
public import SpaceTimeHWI.Probability.EntropyTruncation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Removing the kinetic energy cutoff from actual rates

A lower Hessian bound constructs the actual compact energy tests. For each
fixed entropy index, the Hamiltonian and control terms tend to zero in
genuine spacetime L1; the mixed coefficient term converges in L1 to its
uncut version. These are ordinary providers for Proposition A.1. They do
not assume or assert the kinetic endpoint chain. The only field inputs
are the explicitly stated genuine integrability properties.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped Topology ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

private theorem integral_norm_tendsto_zero_of_energy_tail_bound
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    {μ : Measure X} {E f : X → ℝ} {P : ℝ → X → H}
    (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable (P R) μ)
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ x,
      ‖P R x‖ ≤ if R ≤ E x then C * ‖f x‖ else 0) :
    (∀ R : ℝ, 1 ≤ R → Integrable (P R) μ) ∧
      Tendsto (fun R : ℝ => ∫ x, ‖P R x‖ ∂μ) atTop (𝓝 0) := by
  have hb (R : ℝ) (hR : 1 ≤ R) (x : X) : ‖P R x‖ ≤ C * ‖f x‖ := by
    exact (hbound R hR x).trans (by
      split_ifs
      · exact le_rfl
      · positivity)
  have hi (R : ℝ) (hR : 1 ≤ R) : Integrable (P R) μ :=
    (hf.norm.const_mul C).mono' (hP R hR) (Eventually.of_forall (hb R hR))
  refine ⟨hi, ?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun R x => ‖P R x‖) (f := fun _ => (0 : ℝ)) (fun x => C * ‖f x‖)
    (by filter_upwards [eventually_ge_atTop 1] with R hR; exact (hi R hR).norm.aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop 1] with R hR
        exact Eventually.of_forall fun x => by simpa only [norm_norm] using hb R hR x)
    (hf.norm.const_mul C) ?_
  · simpa only [integral_zero] using ht
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (E x)] with R hR hx
    have hz := hbound R hR x
    rw [ite_eq_right (not_le.mpr hx)] at hz
    exact (le_antisymm hz (norm_nonneg _)).symm

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- A lower Hessian bound produces actual compact energy tests whose two
linear renormalized kinetic rates disappear in full spacetime L1. The mixed
coefficient term also has its genuine full L1 cutoff-removal limit. The
original global entropy identity is a separate use of these ordinary bounds. -/
theorem exists_kinetic_energy_cutoffs_with_rate_limits
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (μ : Measure P) [IsFiniteMeasure μ]
    {q : Z → ℝ} (hq : Integrable q (τ.prod μ))
    (hq0 : ∀ᵐ p ∂τ.prod μ, 0 ≤ q p)
    {W : Z → V} (hW : Integrable W (τ.prod μ))
    {J : Z → ℝ} (hJ : Integrable J (τ.prod μ)) :
    ∃ c C₀ : ℝ, ∃ χ : ℝ → ℝ,
      0 ≤ c ∧ ContDiff ℝ ∞ χ ∧ Antitone χ ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, s ≤ 1 → χ s = 1) ∧ (∀ s, 2 ≤ s → χ s = 0) ∧
      let E : P → ℝ := fun z =>
        U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      let ψ : ℝ → P → ℝ := fun R z => χ (E z / R)
      (∀ z, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ E z) ∧
      (∀ R : ℝ, 0 < R → HasCompactSupport (ψ R) ∧ ContDiff ℝ ∞ (ψ R)) ∧
      ∀ n : ℕ,
        let A : ℝ → Z → ℝ := fun R p => entropyTruncation n (q p) *
          fderiv ℝ (ψ R) p.2 (p.2.2, -gradient U p.2.1)
        let B : ℝ → Z → ℝ := fun R p => deriv (entropyTruncation n) (q p) *
          fderiv ℝ (ψ R) p.2 (0, W p)
        (∀ R : ℝ, 1 ≤ R → Integrable (A R) (τ.prod μ) ∧ Integrable (B R) (τ.prod μ)) ∧
        Tendsto (fun R : ℝ => ∫ p, ‖A R p‖ ∂τ.prod μ) atTop (𝓝 0) ∧
        Tendsto (fun R : ℝ => ∫ p, ‖B R p‖ ∂τ.prod μ) atTop (𝓝 0) ∧
        (∀ R : ℝ, Integrable (fun p => ψ R p.2 * (entropyCutoff n (q p) * J p)) (τ.prod μ)) ∧
        Tendsto (fun R : ℝ => ∫ p,
          ‖ψ R p.2 * (entropyCutoff n (q p) * J p) - entropyCutoff n (q p) * J p‖
            ∂τ.prod μ) atTop (𝓝 0) := by
  obtain ⟨c, C₀, C, χ, hc, hC, hχ, hanti, hrange, hχ1, hχ0, hcoercive, hcut⟩ :=
    exists_kinetic_energy_cutoffs_of_hessian_lower_bound U hU hK
  let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  let ψ : ℝ → P → ℝ := fun R z => χ (E z / R)
  have hE : Continuous E := by fun_prop
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
  have hψ (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (ψ R) := (hcut R hR).2.1
  have hvel (R : ℝ) (hR : 0 < R) (z : P) (b : V) :
      fderiv ℝ (ψ R) z (0, b) =
        inner ℝ (gradient (fun v => ψ R (z.1, v)) z.2) b := by
    have hs : HasFDerivAt (fun v : V => ψ R (z.1, v))
        ((fderiv ℝ (ψ R) z).comp (ContinuousLinearMap.inr ℝ V V)) z.2 := by
      simpa only [Function.comp_def] using
        ((hψ R hR).differentiable (by simp) z).hasFDerivAt.comp z.2
          (hasFDerivAt_prodMk_right z.1 z.2)
    rw [inner_gradient_left, hs.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨c, C₀, χ, hc, hχ, hanti, hrange, hχ1, hχ0, hcoercive,
    (fun R hR => ⟨(hcut R hR).1, hψ R hR⟩), ?_⟩
  intro n A B
  have hβ := integrable_entropyTruncation_of_integrable hq0 hq n
  have hAmeas (R : ℝ) (hR : 1 ≤ R) : AEStronglyMeasurable (A R) (τ.prod μ) := by
    have hp := hψ R (lt_of_lt_of_le zero_lt_one hR)
    have hd : Continuous (fun z : P => fderiv ℝ (ψ R) z (z.2, -gradient U z.1)) :=
      (hp.continuous_fderiv (by simp)).clm_apply
        (continuous_snd.prodMk (hgrad.comp continuous_fst).neg)
    exact hβ.aestronglyMeasurable.mul (hd.comp continuous_snd).aestronglyMeasurable
  have hAlim := integral_norm_tendsto_zero_of_energy_tail_bound
    (E := fun p : Z => E p.2) hβ hC hAmeas (fun R hR p => by
      have hb := (hcut R (lt_of_lt_of_le zero_lt_one hR)).2.2.1 p.2
      change ‖entropyTruncation n (q p) *
        fderiv ℝ (ψ R) p.2 (p.2.2, -gradient U p.2.1)‖ ≤ _
      simp only [norm_mul, Real.norm_eq_abs]
      by_cases he : R ≤ E p.2
      · rw [ite_eq_left he] at hb ⊢
        simpa only [mul_comm, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hb (norm_nonneg (entropyTruncation n (q p)))
      · rw [ite_eq_right he] at hb ⊢
        have hz : fderiv ℝ (ψ R) p.2 (p.2.2, -gradient U p.2.1) = 0 := abs_nonpos_iff.mp hb
        simp only [hz, abs_zero, mul_zero, le_refl])
  obtain ⟨D, hD, hdβ, _, _⟩ := entropyTruncation_bounded_derivatives_and_growth n
  have hBmeas (R : ℝ) (hR : 1 ≤ R) : AEStronglyMeasurable (B R) (τ.prod μ) := by
    have hp := hψ R (lt_of_lt_of_le zero_lt_one hR)
    have ha := ((entropyTruncation_contDiff n).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hq.aestronglyMeasurable
    have hl : AEStronglyMeasurable (fun p : Z => fderiv ℝ (ψ R) p.2) (τ.prod μ) :=
      ((hp.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable
    exact ha.mul ((ContinuousLinearMap.id ℝ (P →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      hl (aestronglyMeasurable_const.prodMk hW.aestronglyMeasurable))
  have hBlim := integral_norm_tendsto_zero_of_energy_tail_bound
    (E := fun p : Z => E p.2) hW.norm (mul_nonneg hD hC) hBmeas (fun R hR p => by
      have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hb := (hcut R hRp).2.2.2 p.2
      have hs : 1 ≤ Real.sqrt R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR
      have hdiv : C / Real.sqrt R ≤ C := (div_le_self hC hs)
      change ‖deriv (entropyTruncation n) (q p) * fderiv ℝ (ψ R) p.2 (0, W p)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, hvel R hRp p.2 (W p), Real.norm_eq_abs]
      by_cases he : R ≤ E p.2
      · rw [ite_eq_left he] at hb ⊢
        calc
          _ ≤ D * (‖gradient (fun v => ψ R (p.2.1, v)) p.2.2‖ * ‖W p‖) :=
            mul_le_mul (hdβ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hD
          _ ≤ D * (C * ‖W p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.trans hdiv) (norm_nonneg _)) hD
          _ = _ := by rw [norm_norm]; ring
      · rw [ite_eq_right he] at hb ⊢
        have hz : gradient (fun v => ψ R (p.2.1, v)) p.2.2 = 0 := norm_le_zero_iff.mp hb
        simp only [hz, inner_zero_left, abs_zero, mul_zero, le_refl])
  have hmix : Integrable (fun p => entropyCutoff n (q p) * J p) (τ.prod μ) := by
    apply hJ.bdd_mul (c := (1 : ℝ))
      ((entropyCutoff_contDiff n).continuous.comp_aestronglyMeasurable hq.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (entropyCutoff_nonneg n (q p))] using entropyCutoff_le_one n (q p)
  have hmixlim := integrable_and_tendsto_l1_energy_cutoff
    (hE.measurable.comp measurable_snd).aemeasurable hmix hχ.continuous hrange hχ1
  exact ⟨fun R hR => ⟨hAlim.1 R hR, hBlim.1 R hR⟩, hAlim.2, hBlim.2, hmixlim⟩

end SpaceTimeHWI.Kinetic
