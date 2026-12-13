/-
Actual time-integrated convergence of full optimal graph observables.
-/
module

public import SpaceTimeHWI.Transport.OptimalGraphCurves
public import SpaceTimeHWI.Transport.WassersteinMoment
public import SpaceTimeHWI.Transport.KernelQuadraticIntegral
import SpaceTimeHWI.Kinetic.WeakContinuityEquation

/-!
# Time-integrated optimal graph observables

Full optimal graph-law continuity constructs the measurable probability
kernels used in the proof. Their exact second moments and compact source
W2 continuity derive a finite eventual common graph moment bound from the
source curves and fixed target. Pointwise source W2 convergence then gives
pointwise graph W2 convergence, and the quadratic-observable dominated
convergence theorem permits time integration.

The finite integration parameter may map measurably into the compact curve
parameter. In particular, real time can be clamped to the source closed
interval while integration takes place over its open interior. No uniform
convergence of the full graph laws or joint measurability of arbitrarily
selected map representatives is assumed. The conclusion concerns actual
iterated graph observables; raw weighted-field measurability and the final
strong L2 assembly remain separate obligations.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

/-- Actual source-curve convergence gives time-integrated convergence of
quadratic observables of the full optimal graph laws. Both graph kernels
and the eventual common graph moment bound are derived in the proof. -/
theorem tendsto_integral_optimal_graph_observables
    {A T X F : Type*} [MeasurableSpace A]
    [TopologicalSpace T] [CompactSpace T] [SequentialSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T]
    [NormedAddCommGroup X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {d : ℕ}
    (η : Measure A) [IsFiniteMeasure η] (ι : A → T) (hι : Measurable ι)
    (μs : ℕ → T → ProbabilityMeasure X) (μ : T → ProbabilityMeasure X)
    (σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {p : X → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hp : LipschitzWith K p)
    (hμs2 : ∀ n t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(μs n t : Measure X)) < ⊤)
    (hμ2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(μ t : Measure X)) < ⊤)
    (hqs2 : ∀ n t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ)
      ∂((μs n t).map p : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hq2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ)
      ∂((μ t).map p : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ)
      ∂(σ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (hacs : ∀ n t, ((μs n t).map p : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    (hac : ∀ t, ((μ t).map p : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)
    (hconts : ∀ n t, Tendsto (fun s => wasserstein 2 (μs n s) (μs n t)) (𝓝 t) (𝓝 0))
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (μ s) (μ t)) (𝓝 t) (𝓝 0))
    (hconv : Tendsto (fun n => ⨆ t, wasserstein 2 (μs n t) (μ t)) atTop (𝓝 0))
    {Ss : ℕ → T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSs : ∀ n t, Measurable (Ss n t)) (hS : ∀ t, Measurable (S t))
    (hps : ∀ n t, ((μs n t).map p : Measure (EuclideanSpace ℝ (Fin d))).map (Ss n t) = σ)
    (hpS : ∀ t, ((μ t).map p : Measure (EuclideanSpace ℝ (Fin d))).map (S t) = σ)
    (hos : ∀ n t, (∫⁻ x, edist x (Ss n t x) ^ (2 : ℝ)
      ∂((μs n t).map p : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((μs n t).map p) σ)
    (ho : ∀ t, (∫⁻ x, edist x (S t x) ^ (2 : ℝ)
      ∂((μ t).map p : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((μ t).map p) σ)
    {φ : A × WithLp 2 (X × EuclideanSpace ℝ (Fin d)) → F}
    (hφ : StronglyMeasurable φ)
    (hφc : ∀ t, Continuous (fun j => φ (t, j)))
    {C : ℝ≥0} (hbound : ∀ t j, ‖φ (t, j)‖ ≤ (C : ℝ) * (1 + ‖j‖ ^ 2)) :
    Tendsto (fun n => ∫ t, (∫ z, φ (t, WithLp.toLp 2 (z, Ss n (ι t) (p z)))
      ∂(μs n (ι t) : Measure X)) ∂η) atTop
      (𝓝 (∫ t, (∫ z, φ (t, WithLp.toLp 2 (z, S (ι t) (p z)))
        ∂(μ (ι t) : Measure X)) ∂η)) := by
  let J := WithLp 2 (X × EuclideanSpace ℝ (Fin d))
  let γs : ℕ → T → ProbabilityMeasure J :=
    fun n t => (μs n t).map (fun z => WithLp.toLp 2 (z, Ss n t (p z)))
  let γ : T → ProbabilityMeasure J :=
    fun t => (μ t).map (fun z => WithLp.toLp 2 (z, S t (p z)))
  have hγs (n : ℕ) : Continuous (γs n) :=
    continuous_joint_optimal_graph_laws (μs n) σ hp (hμs2 n) (hqs2 n)
      hσ2 (hacs n) (hconts n) (hSs n) (hps n) (hos n)
  have hγ : Continuous γ :=
    continuous_joint_optimal_graph_laws μ σ hp hμ2 hq2 hσ2 hac hcont hS hpS ho
  let κs : ℕ → Kernel A J := fun n =>
    { toFun := fun t => (γs n (ι t) : Measure J)
      measurable' := (Kinetic.measurable_toMeasure_of_continuous (hγs n)).comp hι }
  let κ : Kernel A J :=
    { toFun := fun t => (γ (ι t) : Measure J)
      measurable' := (Kinetic.measurable_toMeasure_of_continuous hγ).comp hι }
  let : ∀ n, IsMarkovKernel (κs n) := fun n =>
    ⟨fun t => inferInstanceAs (IsProbabilityMeasure (γs n (ι t) : Measure J))⟩
  let : IsMarkovKernel κ :=
    ⟨fun t => inferInstanceAs (IsProbabilityMeasure (γ (ι t) : Measure J))⟩
  have hmoment_s (n : ℕ) (t : A) :
      (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂κs n t) =
        (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(μs n (ι t) : Measure X)) +
          ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure (EuclideanSpace ℝ (Fin d))) :=
    lintegral_two_moment_projected_graph (μs n (ι t)) σ hp.continuous.measurable
      (hSs n (ι t)) (hps n (ι t))
  have hmoment (t : A) :
      (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂κ t) =
        (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(μ (ι t) : Measure X)) +
          ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure (EuclideanSpace ℝ (Fin d))) :=
    lintegral_two_moment_projected_graph (μ (ι t)) σ hp.continuous.measurable
      (hS (ι t)) (hpS (ι t))
  have hκs2 (n : ℕ) (t : A) : (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂κs n t) < ⊤ := by
    rw [hmoment_s]
    exact ENNReal.add_lt_top.mpr ⟨hμs2 n (ι t), hσ2⟩
  have hκ2 (t : A) : (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂κ t) < ⊤ := by
    rw [hmoment]
    exact ENNReal.add_lt_top.mpr ⟨hμ2 (ι t), hσ2⟩
  have hpoint (t : T) : Tendsto (fun n => wasserstein 2 (μs n t) (μ t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => bot_le) (fun n => le_iSup (fun s => wasserstein 2 (μs n s) (μ s)) t)
  have hκconv (t : A) : Tendsto
      (fun n => wasserstein 2 ⟨κs n t, inferInstance⟩ ⟨κ t, inferInstance⟩) atTop (𝓝 0) :=
    tendsto_wasserstein_two_optimal_graph_laws σ hp (fun n => hμs2 n (ι t))
      (hμ2 (ι t)) (hq2 (ι t)) hσ2 (hac (ι t)) (hpoint (ι t))
      (fun n => hSs n (ι t)) (hS (ι t)) (fun n => hps n (ι t)) (hpS (ι t))
      (fun n => hos n (ι t)) (ho (ι t))
  obtain ⟨M, hMfin, _hM, hMs⟩ :=
    eventually_bounded_second_moments_of_uniform_wasserstein μs μ hμ2 hcont hconv
  have hMs' : ∀ᶠ n in atTop, ∀ᵐ t ∂η,
      (∫⁻ j, ‖j‖ₑ ^ (2 : ℝ) ∂κs n t) ≤
        M + ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [hMs] with n hn
    apply Eventually.of_forall
    intro t
    rw [hmoment_s]
    exact add_le_add (hn (ι t)) le_rfl
  have h := tendsto_iterated_integral_of_wasserstein_two η κs κ hκs2 hκ2 hκconv
    hφ hφc hbound (ENNReal.add_lt_top.mpr ⟨hMfin, hσ2⟩) hMs'
  have hmapint (ρ : ProbabilityMeasure X)
      (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hR : Measurable R) (t : A) :
      (∫ j, φ (t, j) ∂(ρ.map (fun z => WithLp.toLp 2 (z, R (p z))) : Measure J)) =
        ∫ z, φ (t, WithLp.toLp 2 (z, R (p z))) ∂(ρ : Measure X) := by
    have hg : Measurable (fun z => WithLp.toLp 2 (z, R (p z))) :=
      (WithLp.prod_continuous_toLp 2 X (EuclideanSpace ℝ (Fin d))).measurable.comp
        (measurable_id.prodMk (hR.comp hp.continuous.measurable))
    have hφt : StronglyMeasurable (fun j : J => φ (t, j)) :=
      hφ.comp_measurable (measurable_const.prodMk measurable_id)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hg.aemeasurable
      hφt.aestronglyMeasurable]
  have heqs (n : ℕ) :
      (∫ t, (∫ j, φ (t, j) ∂κs n t) ∂η) =
        ∫ t, (∫ z, φ (t, WithLp.toLp 2 (z, Ss n (ι t) (p z))) ∂(μs n (ι t) : Measure X)) ∂η := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => hmapint (μs n (ι t)) (Ss n (ι t)) (hSs n (ι t)) t
  have heq :
      (∫ t, (∫ j, φ (t, j) ∂κ t) ∂η) =
        ∫ t, (∫ z, φ (t, WithLp.toLp 2 (z, S (ι t) (p z))) ∂(μ (ι t) : Measure X)) ∂η := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => hmapint (μ (ι t)) (S (ι t)) (hS (ι t)) t
  rw [heq] at h
  exact h.congr' (Eventually.of_forall heqs)

end SpaceTimeHWI.Transport
end
