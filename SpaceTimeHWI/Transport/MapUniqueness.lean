/-
Almost-everywhere uniqueness of optimal maps and current observables.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Brenier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Optimal maps modulo almost-everywhere equality

The imported Brenier theorem gives uniqueness of the optimal graph plan.
This file derives uniqueness of its measurable map only almost everywhere,
and proves representative independence for displacement-current integrals.
No pointwise uniqueness or arbitrarily chosen map is introduced.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

/-- Equal graph measures determine their measurable maps almost everywhere. -/
theorem ae_eq_of_graph_measure_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableEq β] {μ : Measure α} {f g : α → β}
    (hf : Measurable f) (hg : Measurable g)
    (h : μ.map (fun x => (x, f x)) = μ.map (fun x => (x, g x))) : f =ᵐ[μ] g := by
  have hgraph : ∀ᵐ z ∂μ.map (fun x => (x, f x)), z.2 = f z.1 :=
    (ae_map_iff (measurable_id.prodMk hf).aemeasurable
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))).2
      (Filter.Eventually.of_forall (fun _ => rfl))
  rw [h] at hgraph
  have hgf : g =ᵐ[μ] f := ae_of_ae_map (measurable_id.prodMk hg).aemeasurable hgraph
  exact hgf.symm

/-- Brenier's optimal measurable map exists and is unique modulo equality
almost everywhere for the source law. -/
theorem exists_optimal_map_ae_unique {n : ℕ}
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin n))) < ∞)
    (hν2 : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(ν : Measure (EuclideanSpace ℝ (Fin n))) < ∞)
    (hac : (μ : Measure (EuclideanSpace ℝ (Fin n))) ≪ volume) :
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), Measurable T ∧
      (μ : Measure (EuclideanSpace ℝ (Fin n))).map T = ν ∧
      (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))) =
        transportCost 2 μ ν ∧
      ∀ S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), Measurable S →
        (μ : Measure (EuclideanSpace ℝ (Fin n))).map S = ν →
        (∫⁻ x, edist x (S x) ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))) =
          transportCost 2 μ ν → S =ᵐ[(μ : Measure (EuclideanSpace ℝ (Fin n)))] T := by
  obtain ⟨T, hT, πT, hgraph, hcouple, hcost, huniq, _⟩ :=
    MathlibExt.MeasureTheory.BrenierWanted.brenier μ ν hμ2 hν2 hac
  have hTm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => (x, T x)) :=
    measurable_id.prodMk hT
  have hpush : (μ : Measure (EuclideanSpace ℝ (Fin n))).map T = ν := by
    have hh := hcouple.2.symm
    rw [hgraph, Measure.map_map measurable_snd hTm] at hh
    exact hh
  have hcostm : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        edist z.1 z.2 ^ (2 : ℝ)) := measurable_edist.pow_const _
  have hcostT : (∫⁻ x, edist x (T x) ^ (2 : ℝ)
      ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))) = transportCost 2 μ ν := by
    rw [hgraph, lintegral_map hcostm hTm] at hcost
    exact hcost
  refine ⟨T, hT, hpush, hcostT, ?_⟩
  intro S hS hpushS hcostS
  let πS := μ.map (fun x => (x, S x))
  have hSm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => (x, S x)) :=
    measurable_id.prodMk hS
  have hcS : IsCoupling μ ν πS := by
    constructor
    · change (μ : Measure _) = ((μ : Measure _).map (fun x => (x, S x))).map Prod.fst
      rw [Measure.map_map measurable_fst hSm]
      exact (Measure.map_id' (μ := (μ : Measure (EuclideanSpace ℝ (Fin n))))).symm
    · change (ν : Measure _) = ((μ : Measure _).map (fun x => (x, S x))).map Prod.snd
      rw [Measure.map_map measurable_snd hSm]
      exact hpushS.symm
  have hoptS : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂(πS : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) =
      transportCost 2 μ ν := by
    change (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂((μ : Measure _).map (fun x => (x, S x)))) = _
    rw [lintegral_map hcostm hSm]
    exact hcostS
  have heq := congrArg
    (fun π : ProbabilityMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (huniq πS hcS hoptS)
  change (μ : Measure _).map (fun x => (x, S x)) = (πT : Measure _) at heq
  rw [hgraph] at heq
  exact ae_eq_of_graph_measure_eq hS hT heq

/-- The optimal transport map is literally unique on the genuine quotient by
source-almost-everywhere equality. -/
theorem existsUnique_optimal_aeMap {n : ℕ}
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin n))) < ∞)
    (hν2 : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(ν : Measure (EuclideanSpace ℝ (Fin n))) < ∞)
    (hac : (μ : Measure (EuclideanSpace ℝ (Fin n))) ≪ volume) :
    ∃! T : EuclideanSpace ℝ (Fin n) →ₘ[(μ : Measure (EuclideanSpace ℝ (Fin n)))]
        EuclideanSpace ℝ (Fin n),
      (μ : Measure (EuclideanSpace ℝ (Fin n))).map T = ν ∧
        (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin n)))) =
          transportCost 2 μ ν := by
  obtain ⟨T, hT, hpush, hcost, huniq⟩ := exists_optimal_map_ae_unique μ ν hμ2 hν2 hac
  let Q : EuclideanSpace ℝ (Fin n) →ₘ[(μ : Measure (EuclideanSpace ℝ (Fin n)))]
      EuclideanSpace ℝ (Fin n) := AEEqFun.mk T hT.aestronglyMeasurable
  have hmk : Q =ᵐ[(μ : Measure (EuclideanSpace ℝ (Fin n)))] T :=
    AEEqFun.coeFn_mk T hT.aestronglyMeasurable
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · exact (Measure.map_congr hmk).trans hpush
  · calc
      (∫⁻ x, edist x (Q x) ^ (2 : ℝ) ∂(μ : Measure _)) =
          ∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(μ : Measure _) :=
        lintegral_congr_ae (hmk.mono (fun x hx => by
          change edist x (Q x) ^ (2 : ℝ) = edist x (T x) ^ (2 : ℝ)
          rw [hx]))
      _ = transportCost 2 μ ν := hcost
  · intro S hS
    apply AEEqFun.ext
    exact (huniq S S.measurable hS.1 hS.2).trans hmk.symm

/-- A displacement-current integral depends only on the marginal-a.e. class
of the transport map. This congruence does not assert integrability. -/
theorem integral_current_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {ν : Measure (E × E)}
    {T S : E → E} (h : T =ᵐ[ν.fst] S) :
    (∫ z, inner ℝ z.2 (z.1 - T z.1) ∂ν) =
      ∫ z, inner ℝ z.2 (z.1 - S z.1) ∂ν := by
  apply integral_congr_ae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with z hz
  rw [hz]

end SpaceTimeHWI.Transport

end
