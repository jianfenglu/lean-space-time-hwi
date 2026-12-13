/-
Continuity and exact moments of actual full optimal graph-law curves.
-/
module

public import SpaceTimeHWI.Transport.CurrentStability
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Full optimal graph-law curves

Actual optimal-map stability in the quadratic metric proves narrow continuity
of the full graph laws along a W2-continuous source curve. The map family needs
only measurable individual slices: continuity is proved for the laws and is
not a claim of raw joint map measurability.

The full graph second moment is exactly the original moment plus the target
moment, with extended values retained. A literal phase-space displacement has
a linear bound in the nested `WithLp 2` joint norm. These ordinary providers
support the time-integrated transport argument; they do not yet assert the
source's strong weighted-displacement limit.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.WassersteinWanted

namespace SpaceTimeHWI.Transport

/-- The actual full optimal graph laws vary narrowly continuously along
W2-continuous source laws. Joint measurability of a selected map family
is not an input to this measure-valued continuity theorem. -/
theorem continuous_joint_optimal_graph_laws
    {A X : Type*} [TopologicalSpace A] [SequentialSpace A]
    [NormedAddCommGroup X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ}
    (μ : A → ProbabilityMeasure X) (σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {p : X → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hp : LipschitzWith K p)
    (hμ2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) < ⊤)
    (hq2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ)
      ∂((μ t).map p : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ)
      ∂(σ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hac : ∀ t, ((μ t).map p : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0))
    {S : A → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS : ∀ t, Measurable (S t))
    (hpS : ∀ t, ((μ t).map p : Measure (EuclideanSpace ℝ (Fin d))).map (S t) = σ)
    (hoS : ∀ t, (∫⁻ x, edist x (S t x) ^ (2 : ℝ)
      ∂((μ t).map p : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((μ t).map p) σ) :
    Continuous (fun t => (μ t).map (fun z => WithLp.toLp 2 (z, S t (p z)))) := by
  apply SeqContinuous.continuous
  intro ts t ht
  exact tendsto_of_tendsto_wasserstein (by norm_num : (1 : ℝ) ≤ 2)
    (tendsto_wasserstein_two_optimal_graph_laws σ hp
      (fun n => hμ2 (ts n)) (hμ2 t) (hq2 t) hσ2 (hac t)
      ((hcont t).comp ht) (fun n => hS (ts n)) (hS t)
      (fun n => hpS (ts n)) (hpS t) (fun n => hoS (ts n)) (hoS t))

/-- The actual projected graph law has exactly the physical source moment
plus the fixed target moment. No optimality or finiteness is needed. -/
theorem lintegral_two_moment_projected_graph
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (σ : ProbabilityMeasure Y)
    {p : X → Y} (hp : Measurable p) {S : Y → Y} (hS : Measurable S)
    (hpush : (μ.map p : Measure Y).map S = σ) :
    (∫⁻ z : WithLp 2 (X × Y), ‖z‖ₑ ^ (2 : ℝ)
      ∂(μ.map (fun x => WithLp.toLp 2 (x, S (p x))) : Measure (WithLp 2 (X × Y)))) =
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) +
        ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure Y) := by
  have hcomp : Measurable (fun x => S (p x)) := hS.comp hp
  rw [ProbabilityMeasure.toMeasure_map, lintegral_two_moment_graph_map _ hcomp]
  have hmap : (μ : Measure X).map (fun x => S (p x)) = (σ : Measure Y) := by
    calc
      _ = ((μ : Measure X).map p).map S := by
        rw [Measure.map_map hS hp]
        rfl
      _ = _ := hpush
  rw [hmap]

/-- The literal displacement is linearly bounded in the genuine three-coordinate
L2 phase norm. -/
theorem norm_joint_displacement_le_twice_norm {d : ℕ}
    (z : WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d))) : ‖z.fst.fst - z.snd‖ ≤ 2 * ‖z‖ := by
  have hx : ‖z.fst.fst‖ ≤ ‖z‖ :=
    (WithLp.norm_fst_le (EuclideanSpace ℝ (Fin d)) z.fst).trans
      (WithLp.norm_fst_le (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) z)
  have hy : ‖z.snd‖ ≤ ‖z‖ :=
    WithLp.norm_snd_le (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) z
  exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

end SpaceTimeHWI.Transport
end
