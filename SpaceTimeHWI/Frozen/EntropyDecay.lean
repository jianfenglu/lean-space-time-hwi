/-
Li--Lu, arXiv:2611.04831v2, Corollary 6.3 (`cor:decay`), cubic short-time and exponential long-time entropy decay.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.EntropyDecay

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-- **Corollary 6.3 (`cor:decay`) of Li--Lu (`arXiv:2611.04831v2`)**:
under `∇²U ⪰ K I` (`K ≤ 0`), spatial `T₂(ρ)`, `α = 1 + K / ρ > 0`, and `μ ∈ P₂(ℝ^{2d})`,
there is a universal constant `c > 0` such that for every `γ > 0`, `t ≥ 0`, and finite-entropy
initial density `f`,
`Ent_μ(P_t^* f) ≤ exp(-c α² min{ρ γ t³, γ t, ρ t / γ}) Ent_μ(f)`. -/
theorem langevin_entropy_decay :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
        (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
        {K : ℝ} (_hK_le : K ≤ 0)
        (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
        {ρ : ℝ} (_hρ : 0 < ρ)
        (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
            ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
              (gibbsMeasure volume U hZ))
        (_hα : 0 < 1 + K / ρ)
        {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (_ht : 0 ≤ t)
        (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
        (_hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
          (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
        (_hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
        (_hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
          ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤),
        let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        let α : ℝ := 1 + K / ρ
        (klDiv (μ.withDensity fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : _ → ℝ) z)) μ).toReal ≤
          Real.exp (-c * α ^ 2 * min (ρ * γ * t ^ 3) (min (γ * t) (ρ * t / γ))) *
            (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.langevin_entropy_decay
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
