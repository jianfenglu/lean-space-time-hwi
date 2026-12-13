/-
Actual weak convergence of the joint laws induced by optimal transport maps.
-/
module

public import SpaceTimeHWI.Transport.OptimalPlanStability
public import SpaceTimeHWI.Transport.JointGraphStability
public import SpaceTimeHWI.Transport.WassersteinMap

/-!
# Weak convergence of complete optimal graph laws

The projected spatial graph plans converge by actual optimal-plan stability.
Their graph identity and the original marginal then identify the full joint
limit. The transport maps are only measurable and all representative statements
are almost-everywhere statements about their actual pushforward laws. No
continuity of an optimal map or separate uniqueness premise is used.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.WassersteinWanted

namespace SpaceTimeHWI.Transport

/-- The actual graph pushforward couples a source law to its map image. -/
theorem isCoupling_graph_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {T : X → Y} (hT : Measurable T) (hpush : (μ : Measure X).map T = ν) :
    IsCoupling μ ν (μ.map (fun x => (x, T x))) := by
  have hg : Measurable (fun x : X => (x, T x)) := measurable_id.prodMk hT
  constructor
  · change (μ : Measure X) = ((μ : Measure X).map (fun x => (x, T x))).map Prod.fst
    rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id'.symm
  · change (ν : Measure Y) = ((μ : Measure X).map (fun x => (x, T x))).map Prod.snd
    rw [Measure.map_map measurable_snd hg]
    exact hpush.symm

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A Lipschitz projection and actual optimal maps give convergence of the
complete joint graph laws under W2 convergence of the original laws. -/
theorem tendsto_joint_graph_of_optimal_maps {d : ℕ}
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {p : X → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hp : LipschitzWith K p)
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
    Tendsto (fun n => (μs n).map (fun z => (z, Ts n (p z)))) atTop
      (𝓝 (μ.map (fun z => (z, T (p z))))) := by
  have hgraph (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hS : Measurable S) : Measurable (fun x => (x, S x)) :=
    measurable_id.prodMk hS
  have hspatial :
      Tendsto (fun n => ((μs n).map p).map (fun x => (x, Ts n x))) atTop
        (𝓝 ((μ.map p).map (fun x => (x, T x)))) := by
    refine tendsto_optimal_couplings_of_wasserstein hq2 hσ2 hac
      (tendsto_wasserstein_two_map hp hμ)
      (fun n => isCoupling_graph_map _ σ (hTs n) (hps n))
      ?_ (isCoupling_graph_map _ σ hT hpush) ?_
    · intro n
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map
        ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ)) (hgraph _ (hTs n))]
      exact hos n
    · rw [ProbabilityMeasure.toMeasure_map, lintegral_map
        ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ)) (hgraph _ hT)]
      exact ho
  have hfull (n : ℕ) : Measurable (fun z : X => (z, Ts n (p z))) :=
    measurable_id.prodMk ((hTs n).comp hp.continuous.measurable)
  have hprojection : Measurable (fun z : X × EuclideanSpace ℝ (Fin d) => (p z.1, z.2)) :=
    (hp.continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hbase (n : ℕ) :
      ((μs n).map (fun z => (z, Ts n (p z)))).map Prod.fst = μs n := by
    apply Subtype.ext
    change ((μs n : Measure X).map (fun z => (z, Ts n (p z)))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hfull n)]
    exact Measure.map_id'
  have hproject (n : ℕ) :
      ((μs n).map (fun z => (z, Ts n (p z)))).map (fun z => (p z.1, z.2)) =
        ((μs n).map p).map (fun x => (x, Ts n x)) := by
    apply Subtype.ext
    change ((μs n : Measure X).map (fun z => (z, Ts n (p z)))).map
      (fun z => (p z.1, z.2)) = ((μs n : Measure X).map p).map (fun x => (x, Ts n x))
    rw [Measure.map_map hprojection
      (hfull n),
      Measure.map_map (hgraph _ (hTs n)) hp.continuous.measurable]
    rfl
  apply tendsto_joint_law_of_projected_graph hp.continuous hT
  · simpa only [hbase] using
      tendsto_of_tendsto_wasserstein (by norm_num : (1 : ℝ) ≤ 2) hμ
  · simpa only [hproject] using hspatial

end SpaceTimeHWI.Transport

end
