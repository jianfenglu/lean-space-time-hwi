/-
Uniqueness and weak stability of actual joint graph laws.
-/
module

public import SpaceTimeHWI.Transport.CouplingStability

/-!
# Joint laws determined by a projected graph

If one marginal determines the full original variable and a projected
two-variable law is supported on a measurable graph, the complete joint law
is uniquely determined. This a.e. argument does not require a continuous
transport map or pointwise uniqueness of its representative.

Together with tightness of actual varying couplings, this proves weak
convergence of the full joint law from convergence of the original marginal
and the projected graph law. It is the graph-identification step in A.8;
quadratic moment and current convergence remain separate obligations.
-/

public section

open MeasureTheory Filter Set
open scoped Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
  (IsCoupling isCoupling_iff_map)

namespace SpaceTimeHWI.Transport

/-- A joint measure concentrated on a measurable graph is the actual graph
pushforward of its first marginal. All support information is a.e. -/
theorem measure_eq_graph_of_fst_ae {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {π : Measure (X × Y)} {T : X → Y}
    (hT : Measurable T) (hfst : π.map Prod.fst = μ)
    (hae : ∀ᵐ z ∂π, z.2 = T z.1) :
    π = μ.map (fun x => (x, T x)) := by
  have hgraph : Measurable (fun x : X => (x, T x)) := measurable_id.prodMk hT
  rw [← hfst, Measure.map_map hgraph measurable_fst]
  calc
    π = π.map id := Measure.map_id.symm
    _ = π.map ((fun x => (x, T x)) ∘ Prod.fst) :=
      Measure.map_congr (hae.mono fun z hz => Prod.ext rfl hz)

/-- The original marginal and the projected graph law determine the full
joint law, even when the graph map is only measurable. -/
theorem measure_eq_graph_of_projected_graph {X A Y : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} {π : Measure (X × Y)} {p : X → A} {T : A → Y}
    (hp : Measurable p) (hT : Measurable T) (hfst : π.map Prod.fst = μ)
    (hproj : π.map (fun z => (p z.1, z.2)) =
      (μ.map p).map (fun x => (x, T x))) :
    π = μ.map (fun x => (x, T (p x))) := by
  have hgraph : Measurable (fun x : A => (x, T x)) := measurable_id.prodMk hT
  have hproject : Measurable (fun z : X × Y => (p z.1, z.2)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have hae : ∀ᵐ z ∂π.map (fun z => (p z.1, z.2)), z.2 = T z.1 := by
    rw [hproj]
    exact (ae_map_iff hgraph.aemeasurable
      (measurableSet_eq_fun measurable_snd (hT.comp measurable_fst))).2
        (Eventually.of_forall fun _ => rfl)
  exact measure_eq_graph_of_fst_ae (hT.comp hp) hfst
    (ae_of_ae_map hproject.aemeasurable hae)

variable {X A Y : Type*}
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [CompleteSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [CompleteSpace A] [SecondCountableTopology A] in
/-- Convergence of the original marginal and the projected graph law gives
weak convergence of the complete joint law. Tightness and identification of
every subsequential limit are proved from these two genuine marginal limits. -/
theorem tendsto_joint_law_of_projected_graph
    {πs : ℕ → ProbabilityMeasure (X × Y)} {μ : ProbabilityMeasure X}
    {p : X → A} (hp : Continuous p) {T : A → Y} (hT : Measurable T)
    (hfst : Tendsto (fun n => (πs n).map Prod.fst) atTop (𝓝 μ))
    (hproj : Tendsto (fun n => (πs n).map (fun z => (p z.1, z.2))) atTop
      (𝓝 ((μ.map p).map (fun x => (x, T x))))) :
    Tendsto πs atTop (𝓝 (μ.map (fun x => (x, T (p x))))) := by
  let q : X × Y → A × Y := fun z => (p z.1, z.2)
  have hq : Continuous q := (hp.comp continuous_fst).prodMk continuous_snd
  have hcomp (ρ : ProbabilityMeasure (X × Y)) :
      (ρ.map q).map Prod.snd = ρ.map Prod.snd := by
    apply Subtype.ext
    change ((ρ : Measure (X × Y)).map q).map Prod.snd = (ρ : Measure (X × Y)).map Prod.snd
    rw [Measure.map_map measurable_snd hq.measurable]
    rfl
  have hsnd : Tendsto (fun n => (πs n).map Prod.snd) atTop
      (𝓝 (((μ.map p).map (fun x => (x, T x))).map Prod.snd)) := by
    have hh := (ProbabilityMeasure.continuous_map continuous_snd).tendsto
      ((μ.map p).map (fun x => (x, T x))) |>.comp hproj
    change Tendsto (fun n => ((πs n).map q).map Prod.snd) atTop _ at hh
    simpa only [hcomp] using hh
  have hc (n : ℕ) : IsCoupling ((πs n).map Prod.fst) ((πs n).map Prod.snd) (πs n) :=
    ⟨rfl, rfl⟩
  have hcompact := isCompact_closure_coupling_range hfst hsnd hc
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ρ, _hρ, v, hv, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (u n)))
  have huv : Tendsto (fun n => u (v n)) atTop atTop := hu.comp hv.tendsto_atTop
  have hρfst : ρ.map Prod.fst = μ := tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map continuous_fst).tendsto ρ).comp hlim)
    (hfst.comp huv)
  have hρproj : ρ.map q = (μ.map p).map (fun x => (x, T x)) := tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map hq).tendsto ρ).comp hlim)
    (hproj.comp huv)
  have hρeq : ρ = μ.map (fun x => (x, T (p x))) := by
    apply Subtype.ext
    exact measure_eq_graph_of_projected_graph hp.measurable hT
      (congrArg Subtype.val hρfst) (congrArg Subtype.val hρproj)
  exact ⟨v, hρeq ▸ hlim⟩

end SpaceTimeHWI.Transport

end
