/-
Continuity of the literal Wasserstein current from actual optimal graph laws.
-/
module

public import SpaceTimeHWI.Transport.WassersteinQuadraticIntegral
public import SpaceTimeHWI.Transport.OptimalGraphWasserstein
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of the actual displacement current

The physical three-coordinate carrier uses the L2 norm twice. Its current
observable is the literal inner product `v dot (x-y)` and has a proved
quadratic-growth bound. Actual graph moment identities give finite joint
moments. The optimal graph W2 theorem and quadratic-integral continuity then
yield the original current integrals and their convergence, with actual
integrability in the conclusion. The maps need only be measurable.
These ordinary providers establish the current step of A.8; the spacetime
weighted-displacement statement remains a separate obligation.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

/-- The actual graph pushforward has the sum of its two extended marginal
second moments, with no finiteness or probability premise. -/
theorem lintegral_two_moment_graph_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) {S : X → Y} (hS : Measurable S) :
    (∫⁻ z : WithLp 2 (X × Y), ‖z‖ₑ ^ (2 : ℝ)
      ∂μ.map (fun x => WithLp.toLp 2 (x, S x))) =
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ) + ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂μ.map S := by
  have hg : Measurable (fun x : X => WithLp.toLp 2 (x, S x)) :=
    (WithLp.measurable_toLp 2 (X × Y)).comp (measurable_id.prodMk hS)
  rw [lintegral_map (by fun_prop) hg]
  simp only [eNorm_two_withLp_prod]
  change (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) + ‖S x‖ₑ ^ (2 : ℝ) ∂μ) = _
  rw [lintegral_add_left (by fun_prop), lintegral_map (by fun_prop) hS]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (E × E)
local notation "J" => WithLp 2 (P × E)

/-- The literal current has quadratic growth in the physical joint norm. -/
theorem norm_joint_current_le_twice_norm_sq (z : J) :
    ‖inner ℝ z.fst.snd (z.fst.fst - z.snd)‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hp : ‖z.fst‖ ≤ ‖z‖ := WithLp.norm_fst_le P z
  have hx : ‖z.fst.fst‖ ≤ ‖z‖ := (WithLp.norm_fst_le E z.fst).trans hp
  have hv : ‖z.fst.snd‖ ≤ ‖z‖ := (WithLp.norm_snd_le E z.fst).trans hp
  have hy : ‖z.snd‖ ≤ ‖z‖ := WithLp.norm_snd_le P z
  calc
    _ ≤ ‖z.fst.snd‖ * ‖z.fst.fst - z.snd‖ := norm_inner_le_norm _ _
    _ ≤ ‖z.fst.snd‖ * (‖z.fst.fst‖ + ‖z.snd‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖z‖ * (‖z‖ + ‖z‖) :=
      mul_le_mul hv (add_le_add hx hy) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    _ = 2 * ‖z‖ ^ 2 := by ring

/-- W2 convergence of phase laws and actual optimal spatial maps give
integrability and convergence of the literal currents. Finite spatial and
joint moments, joint W2 convergence, and observable integrability are derived. -/
theorem tendsto_current_integral_of_optimal_maps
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
  let φ (z : J) := inner ℝ z.fst.snd (z.fst.fst - z.snd)
  have hφ : Continuous φ := by fun_prop
  have hbound (z : J) : ‖φ z‖ ≤ ((2 : ℝ≥0) : ℝ) * (1 + ‖z‖ ^ 2) := by
    have hh := norm_joint_current_le_twice_norm_sq z
    change ‖φ z‖ ≤ 2 * ‖z‖ ^ 2 at hh
    norm_num only [NNReal.coe_ofNat]
    linarith
  have hSmeas (S : E → E) (hS : Measurable S) :
      Measurable (fun z : P => S z.fst) := hS.comp hx.continuous.measurable
  have hg (S : E → E) (hS : Measurable S) :
      Measurable (fun z : P => WithLp.toLp 2 (z, S z.fst)) :=
    (WithLp.measurable_toLp 2 (P × E)).comp (measurable_id.prodMk (hSmeas S hS))
  have hm (ρ : ProbabilityMeasure P)
      (hρ : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ρ : Measure P)) < ⊤)
      (S : E → E) (hS : Measurable S)
      (hp : (ρ.map (fun z => z.fst) : Measure E).map S = σ) :
      (∫⁻ z : J, ‖z‖ₑ ^ (2 : ℝ)
        ∂(ρ.map (fun z => WithLp.toLp 2 (z, S z.fst)) : Measure J)) < ⊤ := by
    have hp' : (ρ : Measure P).map (fun z => S z.fst) = σ :=
      (Measure.map_map hS hx.continuous.measurable).symm.trans hp
    rw [ProbabilityMeasure.toMeasure_map, lintegral_two_moment_graph_map _ (hSmeas S hS), hp']
    exact ENNReal.add_lt_top.2 ⟨hρ, hσ2⟩
  have hi (ρ : ProbabilityMeasure P)
      (hρ : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ρ : Measure P)) < ⊤)
      (S : E → E) (hS : Measurable S)
      (hp : (ρ.map (fun z => z.fst) : Measure E).map S = σ) :
      Integrable (fun z : P => inner ℝ z.snd (z.fst - S z.fst)) (ρ : Measure P) := by
    have hh := integrable_of_quadratic_growth
      (ρ.map (fun z => WithLp.toLp 2 (z, S z.fst))) (hm ρ hρ S hS hp) hφ hbound
    exact (integrable_map_measure hφ.aestronglyMeasurable (hg S hS).aemeasurable).1 hh
  refine ⟨fun n => hi _ (hνs2 n) _ (hTs n) (hps n), hi _ hν2 _ hT hpush, ?_⟩
  have hconv := tendsto_integral_of_wasserstein_two
    (fun n => hm _ (hνs2 n) _ (hTs n) (hps n)) (hm _ hν2 _ hT hpush)
    (tendsto_wasserstein_two_optimal_graph_laws σ hx hνs2 hν2 hq2 hσ2 hac hν
      hTs hT hps hpush hos ho) hφ hbound
  have heq (ρ : ProbabilityMeasure P) (S : E → E) (hS : Measurable S) :
      (∫ z : J, φ z ∂(ρ.map (fun z => WithLp.toLp 2 (z, S z.fst)) : Measure J)) =
        ∫ z : P, inner ℝ z.snd (z.fst - S z.fst) ∂(ρ : Measure P) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (hg S hS).aemeasurable
      hφ.aestronglyMeasurable]
    rfl
  simpa only [heq _ _ hT, heq _ _ (hTs _)] using hconv

end SpaceTimeHWI.Transport

end
