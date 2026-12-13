/-
The Dirac calculation below adapts the private Dirac-moment calculation in
MathlibExt/MeasureTheory/OptimalTransport/WassersteinConvergence.lean,
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The adapted portion is licensed under vendor/atlas/LICENSE at the pinned Atlas revision.
-/
module

public import SpaceTimeHWI.Transport.OptimalPlanStability
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual second moments under uniform Wasserstein convergence

The Dirac-moment identity is proved for extended values, including infinity.
A compact W2-continuous P2 family consequently has a finite common moment
bound. The proof uses real conversion only after pointwise finiteness.

Uniform W2 convergence then gives an eventual common bound for the complete
approximating family by the genuine triangle inequality. The approximating
moment bound is a conclusion, rather than an extra hypothesis for later
time-dominated-convergence arguments. No initial infinite moments are silently
converted to real zero. These are ordinary providers for the source limits.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

/-- The actual W2 distance from a Dirac law is the square root of the
extended second moment, including an infinite moment. -/
theorem wasserstein_two_dirac_eq_root_moment {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (x₀ : X) (ν : ProbabilityMeasure X) :
    wasserstein 2 (diracProba x₀) ν =
      (∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(ν : Measure X)) ^ (1 / 2 : ℝ) := by
  let δ := diracProba x₀
  have hm : Measurable (fun x : X => edist x₀ x ^ (2 : ℝ)) :=
    (measurable_const.edist measurable_id).pow_const (2 : ℝ)
  have hcost (π : ProbabilityMeasure (X × X)) (hπ : IsCoupling δ ν π) :
      (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (X × X))) =
        ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(ν : Measure X) := by
    obtain ⟨hfst, hsnd⟩ := (isCoupling_iff_map δ ν π).1 hπ
    have hδ : ∀ᵐ x ∂(π : Measure (X × X)).map Prod.fst, x = x₀ := by
      rw [← ProbabilityMeasure.toMeasure_map π, hfst]
      change ∀ᵐ x ∂Measure.dirac x₀, x = x₀
      simp [ae_dirac_eq]
    have hae : ∀ᵐ z ∂(π : Measure (X × X)), z.1 = x₀ :=
      ae_of_ae_map measurable_fst.aemeasurable hδ
    calc
      _ = ∫⁻ z, edist x₀ z.2 ^ (2 : ℝ) ∂(π : Measure (X × X)) :=
        lintegral_congr_ae (hae.mono fun z hz => by rw [hz])
      _ = _ := by
        rw [← lintegral_map hm measurable_snd, ← ProbabilityMeasure.toMeasure_map π, hsnd]
  refine le_antisymm
    ((wasserstein_le_of_isCoupling (by norm_num : (0 : ℝ) ≤ 2) (isCoupling_prod δ ν)).trans_eq ?_) ?_
  · rw [hcost _ (isCoupling_prod δ ν)]
  · rw [wasserstein_eq_iInf (by norm_num : (0 : ℝ) < 2)]
    exact le_iInf₂ fun π hπ => (congrArg (fun r => r ^ (1 / 2 : ℝ)) (hcost π hπ)).ge

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The literal extended norm moment is W2 to the zero Dirac law squared. -/
theorem lintegral_two_moment_eq_wasserstein_dirac_sq (μ : ProbabilityMeasure X) :
    (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) =
      wasserstein 2 μ (diracProba 0) ^ (2 : ℝ) := by
  rw [wasserstein_comm, wasserstein_two_dirac_eq_root_moment,
    ← ENNReal.rpow_mul]
  norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  simp only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg]

variable [CompleteSpace X]

/-- Compact W2-continuous families of actual P2 laws have a finite common
bound on their second moments. Finiteness precedes all real conversion. -/
theorem bounded_second_moments_of_wasserstein_continuity
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (μ : T → ProbabilityMeasure X)
    (hμ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) < ⊤)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t,
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) ≤ C := by
  let M : T → ℝ≥0∞ := fun t => ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)
  have hc : Continuous (fun t => (M t).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (ENNReal.tendsto_toReal (hμ2 t).ne).comp
    simp only [M, lintegral_two_moment_eq_wasserstein_dirac_sq]
    exact (tendsto_wasserstein_two_fixed_right (hcont t) (diracProba 0)).ennrpow_const (2 : ℝ)
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.bddAbove
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  intro t
  calc
    M t = ENNReal.ofReal (M t).toReal := (ENNReal.ofReal_toReal (hμ2 t).ne).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC (mem_range_self t))

/-- Uniform W2 convergence to a compact W2-continuous P2 family yields an
eventual common finite second-moment bound. No second-moment bound or
integrated-moment convergence is assumed for the approximating family. -/
theorem eventually_bounded_second_moments_of_uniform_wasserstein
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (μs : ℕ → T → ProbabilityMeasure X) (μ : T → ProbabilityMeasure X)
    (hμ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) < ⊤)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0))
    (hconv : Tendsto (fun n => ⨆ t, wasserstein 2 (μs n t) (μ t)) atTop (𝓝 0)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) ≤ C) ∧
      ∀ᶠ n in atTop, ∀ t,
        (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μs n t : Measure X)) ≤ C := by
  obtain ⟨M, hMfin, hM⟩ := bounded_second_moments_of_wasserstein_continuity μ hμ2 hcont
  let K : ℝ≥0∞ := M ^ (1 / 2 : ℝ)
  have hK : K < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMfin.ne
  have hbase (t : T) : wasserstein 2 (μ t) (diracProba 0) ≤ K := by
    rw [wasserstein_comm, wasserstein_two_dirac_eq_root_moment]
    apply ENNReal.rpow_le_rpow ?_ (by norm_num)
    simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hM t
  refine ⟨(1 + K) ^ (2 : ℝ),
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨by norm_num, hK⟩).ne, ?_, ?_⟩
  · intro t
    rw [lintegral_two_moment_eq_wasserstein_dirac_sq]
    exact ENNReal.rpow_le_rpow ((hbase t).trans (le_add_left le_rfl)) (by norm_num)
  · filter_upwards [hconv.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))]
      with n hn
    intro t
    have herr : wasserstein 2 (μs n t) (μ t) ≤ 1 :=
      (le_iSup (fun s => wasserstein 2 (μs n s) (μ s)) t).trans hn.le
    rw [lintegral_two_moment_eq_wasserstein_dirac_sq]
    apply ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact (wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2)
      (μs n t) (μ t) (diracProba 0)).trans (add_le_add herr (hbase t))

end SpaceTimeHWI.Transport

end
