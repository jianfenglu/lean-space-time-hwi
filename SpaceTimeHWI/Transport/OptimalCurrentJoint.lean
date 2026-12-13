/-
Simultaneous physical joint-law and Wasserstein-current convergence.
-/
module
public import SpaceTimeHWI.Transport.CurrentStability

/-!
# Joint-law and current stability together

This ordinary assembly derives the spatial second moment from the genuine
physical phase norm, then combines the proved full graph W2 limit with the
literal current integrability and convergence theorem. Supplied maps carry
their measurable optimal-transport characterization; their existence and
a.e. uniqueness are separate proved Brenier consequences. No convergence of
maps or currents is a hypothesis.
-/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (E × E)

/-- Actual optimal representatives have both full physical joint W2
convergence and convergence of their genuinely integrable currents. -/
theorem tendsto_joint_and_current_of_optimal_maps
    {νs : ℕ → ProbabilityMeasure P} {ν : ProbabilityMeasure P}
    (σ : ProbabilityMeasure E)
    (hνs2 : ∀ n, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(νs n : Measure P)) < ⊤)
    (hν2 : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν : Measure P)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure E)) < ⊤)
    (hac : (ν.map (fun z => z.fst) : Measure E) ≪ volume)
    (hν : Tendsto (fun n => wasserstein 2 (νs n) ν) atTop (𝓝 0))
    {Ts : ℕ → E → E} {T : E → E}
    (hTs : ∀ n, Measurable (Ts n)) (hT : Measurable T)
    (hps : ∀ n, ((νs n).map (fun z => z.fst) : Measure E).map (Ts n) = σ)
    (hpush : (ν.map (fun z => z.fst) : Measure E).map T = σ)
    (hos : ∀ n, (∫⁻ x, edist x (Ts n x) ^ (2 : ℝ)
      ∂((νs n).map (fun z => z.fst) : Measure E)) =
        transportCost 2 ((νs n).map (fun z => z.fst)) σ)
    (ho : (∫⁻ x, edist x (T x) ^ (2 : ℝ)
      ∂(ν.map (fun z => z.fst) : Measure E)) =
        transportCost 2 (ν.map (fun z => z.fst)) σ) :
    Tendsto (fun n => wasserstein 2
      ((νs n).map (fun z => WithLp.toLp 2 (z, Ts n z.fst)))
      (ν.map (fun z => WithLp.toLp 2 (z, T z.fst)))) atTop (𝓝 0) ∧
    (∀ n, Integrable (fun z : P => inner ℝ z.snd (z.fst - Ts n z.fst))
      (νs n : Measure P)) ∧
    Integrable (fun z : P => inner ℝ z.snd (z.fst - T z.fst)) (ν : Measure P) ∧
    Tendsto (fun n => ∫ z : P, inner ℝ z.snd (z.fst - Ts n z.fst) ∂(νs n : Measure P))
      atTop (𝓝 (∫ z : P, inner ℝ z.snd (z.fst - T z.fst) ∂(ν : Measure P))) := by
  have hx : LipschitzWith 1 (fun z : P => z.fst) := by
    intro z w
    simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_fst_le z w
  have hq2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(ν.map (fun z => z.fst) : Measure E)) < ⊤ := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) hx.continuous.measurable]
    exact lt_of_le_of_lt (lintegral_mono fun z =>
      ENNReal.rpow_le_rpow (WithLp.eNorm_fst_le E z) (by norm_num)) hν2
  exact ⟨tendsto_wasserstein_two_optimal_graph_laws σ hx hνs2 hν2 hq2 hσ2 hac hν
    hTs hT hps hpush hos ho,
    tendsto_current_integral_of_optimal_maps σ hνs2 hν2 hσ2 hac hν hTs hT hps hpush hos ho⟩

end SpaceTimeHWI.Transport
end
