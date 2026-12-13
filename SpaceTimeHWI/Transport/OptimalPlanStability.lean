/-
Actual weak stability of quadratic optimal plans with a fixed target.
-/
module

public import SpaceTimeHWI.Transport.CouplingStability
public import MathlibExt.MeasureTheory.OptimalTransport.Brenier
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import Mathlib.Tactic.NormNum

/-!
# Stability of actual optimal plans

W2 convergence of source laws gives convergence of their actual quadratic
optimal costs to any fixed target, retaining extended values. Lower
semicontinuity of the integral cost identifies every weak limit of optimal
plans as optimal. Tightness and Brenier uniqueness then give convergence of
the entire sequence for an absolutely continuous Euclidean source limit.

These ordinary providers prove the optimal-plan stability step used by
Lemma A.8. They do not yet assert convergence of the three-coordinate joint
law or its quadratic observables.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.Existence
open MathlibExt.MeasureTheory.WassersteinWanted

namespace SpaceTimeHWI.Transport

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Distances to a fixed law converge under W2 convergence of the source.
The fixed distance is allowed to be infinite. -/
theorem tendsto_wasserstein_two_fixed_right {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun i => wasserstein 2 (μs i) μ) l (𝓝 0))
    (ν : ProbabilityMeasure X) :
    Tendsto (fun i => wasserstein 2 (μs i) ν) l (𝓝 (wasserstein 2 μ ν)) := by
  have hlo : Tendsto (fun i => wasserstein 2 μ ν - wasserstein 2 (μs i) μ)
      l (𝓝 (wasserstein 2 μ ν)) := by
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inr ENNReal.zero_ne_top)
  have hhi : Tendsto (fun i => wasserstein 2 (μs i) μ + wasserstein 2 μ ν)
      l (𝓝 (wasserstein 2 μ ν)) := by
    simpa only [zero_add] using h.add_const (wasserstein 2 μ ν)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro i
    apply tsub_le_iff_right.2
    simpa only [wasserstein_comm (μ := μ) (ν := μs i), add_comm] using
      wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) μ (μs i) ν
  · intro i
    exact wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) (μs i) μ ν

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The actual extended quadratic transport cost is exactly W2 squared. -/
theorem transportCost_two_eq_wasserstein_rpow (μ ν : ProbabilityMeasure X) :
    transportCost 2 μ ν = wasserstein 2 μ ν ^ (2 : ℝ) := by
  rw [wasserstein, ← ENNReal.rpow_mul]
  norm_num

/-- Convergence of actual quadratic optimal costs to a fixed target follows
from W2 convergence, with no finite-cost premise. -/
theorem tendsto_transportCost_two_fixed_right {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun i => wasserstein 2 (μs i) μ) l (𝓝 0))
    (ν : ProbabilityMeasure X) :
    Tendsto (fun i => transportCost 2 (μs i) ν) l (𝓝 (transportCost 2 μ ν)) := by
  simpa only [transportCost_two_eq_wasserstein_rpow] using
    (tendsto_wasserstein_two_fixed_right h ν).ennrpow_const (2 : ℝ)

/-- A weak limit of actual optimal plans remains optimal when the source
laws converge in W2. Both the marginal identities and the minimizing cost
identity are derived at the limit. -/
theorem optimal_coupling_of_tendsto
    {μs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    {πs : ℕ → ProbabilityMeasure (X × X)} {π : ProbabilityMeasure (X × X)}
    (hμ : Tendsto (fun i => wasserstein 2 (μs i) μ) atTop (𝓝 0))
    (hπ : Tendsto πs atTop (𝓝 π))
    (hc : ∀ i, IsCoupling (μs i) ν (πs i))
    (ho : ∀ i, (∫⁻ z : X × X, edist z.1 z.2 ^ (2 : ℝ) ∂(πs i : Measure (X × X))) =
      transportCost 2 (μs i) ν) :
    IsCoupling μ ν π ∧
      (∫⁻ z : X × X, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (X × X))) =
        transportCost 2 μ ν := by
  have hcouple : IsCoupling μ ν π := isCoupling_of_tendsto
    (tendsto_of_tendsto_wasserstein (by norm_num : (1 : ℝ) ≤ 2) hμ)
    tendsto_const_nhds hπ (Eventually.of_forall hc)
  refine ⟨hcouple, le_antisymm ?_ (transportCost_le_of_isCoupling hcouple)⟩
  have hclosed := (lowerSemicontinuous_lintegral
    (show Continuous (fun z : X × X => edist z.1 z.2 ^ (2 : ℝ)) from
      ENNReal.continuous_rpow_const.comp continuous_edist)).isClosed_epigraph
  have hlim : Tendsto (fun i => (πs i, transportCost 2 (μs i) ν)) atTop
      (𝓝 (π, transportCost 2 μ ν)) :=
    hπ.prodMk_nhds (tendsto_transportCost_two_fixed_right hμ ν)
  exact hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun i => (ho i).le)

/-- Quadratic optimal couplings converge weakly when the source laws
converge in W2 to an absolutely continuous Euclidean law. The uniqueness
needed to identify every subsequential limit is proved by Brenier's theorem,
not assumed. Only the limiting source and fixed target need moment premises
in this ordinary provider. -/
theorem tendsto_optimal_couplings_of_wasserstein {d : ℕ}
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {πs : ℕ → ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hν2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hac : (μ : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    (hμ : Tendsto (fun i => wasserstein 2 (μs i) μ) atTop (𝓝 0))
    (hc : ∀ i, IsCoupling (μs i) ν (πs i))
    (ho : ∀ i, (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂(πs i : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 (μs i) ν)
    (hcπ : IsCoupling μ ν π)
    (hoπ : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂(π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 μ ν) :
    Tendsto πs atTop (𝓝 π) := by
  obtain ⟨_T, _hT, πT, _hgraph, _hcT, _hoT, huniq, _hpotential⟩ :=
    MathlibExt.MeasureTheory.BrenierWanted.brenier μ ν hμ2 hν2 hac
  have hπT := huniq π hcπ hoπ
  have hμweak := tendsto_of_tendsto_wasserstein (by norm_num : (1 : ℝ) ≤ 2) hμ
  have hcompact := isCompact_closure_coupling_range hμweak tendsto_const_nhds hc
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ρ, _hρ, v, hv, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (u n)))
  have hop := optimal_coupling_of_tendsto (hμ.comp (hu.comp hv.tendsto_atTop)) hlim
    (fun n => hc (u (v n))) (fun n => ho (u (v n)))
  have hρπ : ρ = π := (huniq ρ hop.1 hop.2).trans hπT.symm
  exact ⟨v, hρπ ▸ hlim⟩

end SpaceTimeHWI.Transport

end
