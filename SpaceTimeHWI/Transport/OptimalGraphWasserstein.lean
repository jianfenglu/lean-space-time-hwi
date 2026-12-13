/-
Wasserstein convergence of actual optimal graph laws in the physical product metric.
-/
module

public import SpaceTimeHWI.Transport.QuadraticJointLaw
public import SpaceTimeHWI.Transport.OptimalGraphJoint

/-!
# Optimal graph laws in W2

The actual weak joint-law theorem is transported through the canonical
homeomorphism to the L2 product carrier. Its first marginal is the original
law and its second marginal is the fixed transport target. Their actual
moment identities therefore upgrade weak convergence to W2 convergence.
The projection may be any Lipschitz map into Euclidean space; the physical
position projection is an exact specialization. The limiting spatial second
moment is an explicit input of this ordinary general projection provider.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {d : ℕ}
  [MeasurableSpace (WithLp 2 (X × EuclideanSpace ℝ (Fin d)))]
  [BorelSpace (WithLp 2 (X × EuclideanSpace ℝ (Fin d)))]

/-- Actual measurable optimal maps yield W2 convergence of their complete
joint graph laws in the L2 product metric. Weak joint convergence and finite
joint moments are derived from the original laws and the fixed target. -/
theorem tendsto_wasserstein_two_optimal_graph_laws
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {p : X → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hp : LipschitzWith K p)
    (hμs2 : ∀ n, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μs n : Measure X)) < ⊤)
    (hμ2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) < ⊤)
    (hq2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ)
      ∂(μ.map p : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ)
      ∂(σ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hac : (μ.map p : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    (hμ : Tendsto (fun n => wasserstein 2 (μs n) μ) atTop (𝓝 0))
    {Ts : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hTs : ∀ n, Measurable (Ts n)) (hT : Measurable T)
    (hps : ∀ n, ((μs n).map p : Measure (EuclideanSpace ℝ (Fin d))).map (Ts n) = σ)
    (hpush : (μ.map p : Measure (EuclideanSpace ℝ (Fin d))).map T = σ)
    (hos : ∀ n, (∫⁻ x, edist x (Ts n x) ^ (2 : ℝ)
      ∂((μs n).map p : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((μs n).map p) σ)
    (ho : (∫⁻ x, edist x (T x) ^ (2 : ℝ)
      ∂(μ.map p : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 (μ.map p) σ) :
    Tendsto (fun n => wasserstein 2
      ((μs n).map (fun z => WithLp.toLp 2 (z, Ts n (p z))))
      (μ.map (fun z => WithLp.toLp 2 (z, T (p z))))) atTop (𝓝 0) := by
  have hj : Continuous (WithLp.toLp 2 :
      X × EuclideanSpace ℝ (Fin d) → WithLp 2 (X × EuclideanSpace ℝ (Fin d))) :=
    WithLp.prod_continuous_toLp 2 X (EuclideanSpace ℝ (Fin d))
  have hg (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hS : Measurable S) : Measurable (fun z : X => (z, S (p z))) :=
    measurable_id.prodMk (hS.comp hp.continuous.measurable)
  have hgj (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hS : Measurable S) : Measurable (fun z : X => WithLp.toLp 2 (z, S (p z))) :=
    hj.measurable.comp (hg S hS)
  have hmap (ρ : ProbabilityMeasure X)
      (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hS : Measurable S) :
      (ρ.map (fun z => (z, S (p z)))).map (WithLp.toLp 2) =
        ρ.map (fun z => WithLp.toLp 2 (z, S (p z))) := by
    apply Subtype.ext
    change ((ρ : Measure X).map (fun z => (z, S (p z)))).map (WithLp.toLp 2) = _
    rw [Measure.map_map hj.measurable (hg S hS)]
    rfl
  have hraw := tendsto_joint_graph_of_optimal_maps σ hp hq2 hσ2 hac hμ
    hTs hT hps hpush hos ho
  have hweak : Tendsto
      (fun n => (μs n).map (fun z => WithLp.toLp 2 (z, Ts n (p z)))) atTop
      (𝓝 (μ.map (fun z => WithLp.toLp 2 (z, T (p z))))) := by
    have hh := ((ProbabilityMeasure.continuous_map hj).tendsto
      (μ.map (fun z => (z, T (p z))))).comp hraw
    simpa only [Function.comp_def, hmap _ _ hT, hmap _ _ (hTs _)] using hh
  have hfst (ρ : ProbabilityMeasure X)
      (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hS : Measurable S) :
      (ρ.map (fun z => WithLp.toLp 2 (z, S (p z)))).map (fun z => z.fst) = ρ := by
    have hm : Measurable (fun z : WithLp 2 (X × EuclideanSpace ℝ (Fin d)) => z.fst) :=
      by fun_prop
    apply Subtype.ext
    change ((ρ : Measure X).map (fun z => WithLp.toLp 2 (z, S (p z)))).map
      (fun z => z.fst) = _
    rw [Measure.map_map hm (hgj S hS)]
    exact Measure.map_id'
  have hsnd (ρ : ProbabilityMeasure X)
      (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hS : Measurable S)
      (hSσ : (ρ.map p : Measure (EuclideanSpace ℝ (Fin d))).map S = σ) :
      (ρ.map (fun z => WithLp.toLp 2 (z, S (p z)))).map (fun z => z.snd) = σ := by
    have hm : Measurable (fun z : WithLp 2 (X × EuclideanSpace ℝ (Fin d)) => z.snd) :=
      by fun_prop
    apply Subtype.ext
    change ((ρ : Measure X).map (fun z => WithLp.toLp 2 (z, S (p z)))).map
      (fun z => z.snd) = _
    rw [Measure.map_map hm (hgj S hS)]
    exact (Measure.map_map hS hp.continuous.measurable).symm.trans hSσ
  refine tendsto_wasserstein_two_joint_of_marginals hμs2 hμ2
    (fun _ => hσ2) hσ2 (fun n => hfst _ _ (hTs n)) (hfst _ _ hT)
    (fun n => hsnd _ _ (hTs n) (hps n)) (hsnd _ _ hT hpush) hweak hμ ?_
  simpa only [wasserstein_self (by norm_num : (0 : ℝ) < 2)] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end SpaceTimeHWI.Transport

end
