/-
Jointly measurable actual optimal maps along Wasserstein-continuous laws.
-/
module

public import SpaceTimeHWI.Transport.GraphKernelRepresentative
public import SpaceTimeHWI.Transport.MapUniqueness
public import SpaceTimeHWI.Transport.OptimalGraphJoint
import SpaceTimeHWI.Kinetic.WeakContinuityEquation
import Mathlib.Topology.Sequences

/-!
# Joint measurability of actual optimal maps

The pointwise Brenier theorem constructs measurable optimal maps for every
absolutely continuous source law with finite second moment. Actual optimal
plan stability shows that their graph laws vary narrowly continuously when
the source laws vary continuously in W2. Their measurable kernel then supplies
a jointly strongly measurable representative by conditional disintegration.

The existence theorem derives the maps, their pushforward identities and their
optimal costs from the actual source laws. It imposes no joint measurability
on a chosen family and does not alter maps on sets of positive source measure.
The parameter may be a closed time interval, including a singleton.

These are ordinary providers toward source transport stability; the strong
space-time weighted-displacement conclusion is a separate obligation.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {T : Type*} [TopologicalSpace T] [SequentialSpace T]
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- W2 continuity of the source laws implies narrow continuity of their
actual optimal graph laws, with no measurability premise on the family of
chosen optimal maps. -/
theorem continuous_optimal_graph_laws
    (μ : T → ProbabilityMeasure E) (σ : ProbabilityMeasure E)
    (hμ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure E)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure E)) < ⊤)
    (hac : ∀ t, (μ t : Measure E) ≪ volume)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0))
    {S : T → E → E} (hS : ∀ t, Measurable (S t))
    (hpush : ∀ t, (μ t : Measure E).map (S t) = σ)
    (hopt : ∀ t, (∫⁻ x, edist x (S t x) ^ (2 : ℝ) ∂(μ t : Measure E)) =
      transportCost 2 (μ t) σ) :
    Continuous (fun t => (μ t).map (fun x => (x, S t x))) := by
  apply SeqContinuous.continuous
  intro ts t ht
  have hg (s : T) : Measurable (fun x => (x, S s x)) := measurable_id.prodMk (hS s)
  have ho (s : T) : (∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ)
      ∂((μ s).map (fun x => (x, S s x)) : Measure (E × E))) =
      transportCost 2 (μ s) σ := by
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ)) (hg s)]
    exact hopt s
  exact tendsto_optimal_couplings_of_wasserstein (hμ2 t) hσ2 (hac t)
    ((hcont t).comp ht)
    (fun n => isCoupling_graph_map (μ (ts n)) σ (hS (ts n)) (hpush (ts n)))
    (fun n => ho (ts n))
    (isCoupling_graph_map (μ t) σ (hS t) (hpush t)) (ho t)

/-- Actual absolutely continuous P2 source laws varying continuously in W2
admit a jointly strongly measurable family of their optimal maps to a fixed
P2 target. The maps, their pushforward property and their optimality are
all constructed from these inputs. -/
theorem exists_stronglyMeasurable_optimal_maps
    [MeasurableSpace T] [OpensMeasurableSpace T]
    (μ : T → ProbabilityMeasure E) (σ : ProbabilityMeasure E)
    (hμ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ t : Measure E)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure E)) < ⊤)
    (hac : ∀ t, (μ t : Measure E) ≪ volume)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0)) :
    ∃ H : T × E → E, StronglyMeasurable H ∧
      ∀ t, (μ t : Measure E).map (fun x => H (t, x)) = σ ∧
        (∫⁻ x, edist x (H (t, x)) ^ (2 : ℝ) ∂(μ t : Measure E)) =
          transportCost 2 (μ t) σ := by
  classical
  have hex (t : T) := exists_optimal_map_ae_unique (μ t) σ (hμ2 t) hσ2 (hac t)
  choose S hS hp ho _hu using hex
  have hπ := continuous_optimal_graph_laws μ σ hμ2 hσ2 hac hcont hS hp ho
  let κ : Kernel T (E × E) :=
    { toFun := fun t => ((μ t).map (fun x => (x, S t x)) : Measure (E × E))
      measurable' := Kinetic.measurable_toMeasure_of_continuous hπ }
  let : IsMarkovKernel κ :=
    ⟨fun t => inferInstanceAs (IsProbabilityMeasure
      ((μ t).map (fun x => (x, S t x)) : Measure (E × E)))⟩
  have hfst (t : T) : (κ t).fst = (μ t : Measure E) := by
    change ((μ t : Measure E).map (fun x => (x, S t x))).map Prod.fst = _
    have hg : Measurable (fun x : E => (x, S t x)) := measurable_id.prodMk (hS t)
    rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id'
  obtain ⟨H, hH, hHgraph⟩ := exists_stronglyMeasurable_graph_representative κ
  refine ⟨H, hH, ?_⟩
  intro t
  have hgraph : κ t = (κ t).fst.map (fun x => (x, S t x)) := by
    rw [hfst]
    rfl
  have hHS : (fun x => H (t, x)) =ᵐ[(μ t : Measure E)] S t := by
    simpa only [hfst] using hHgraph t (S t) (hS t) hgraph
  refine ⟨(Measure.map_congr hHS).trans (hp t), ?_⟩
  calc
    (∫⁻ x, edist x (H (t, x)) ^ (2 : ℝ) ∂(μ t : Measure E)) =
        ∫⁻ x, edist x (S t x) ^ (2 : ℝ) ∂(μ t : Measure E) := by
      apply lintegral_congr_ae
      filter_upwards [hHS] with x hx
      rw [hx]
    _ = transportCost 2 (μ t) σ := ho t

end SpaceTimeHWI.Transport

end
