/-
Li--Lu, arXiv:2611.04831v2, Lemma A.6.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Probability.EnergyIntegrabilityLiteral

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Paper

/-- Lemma A.6: finite integral of the fixed modified Hamiltonian energy. -/
theorem modified_energy_integral_finite {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (h_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {K : ℝ}
    (hK : ∀ x v : EuclideanSpace ℝ (Fin d),
      K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (c C₀ : ℝ) (_hc : 0 ≤ c)
    (hE : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
        U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    let μ := (volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (Real.exp (-U x) / (∫ y, Real.exp (-U y))))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
    Integrable (fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) μ →
    AEMeasurable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) → (∫ z, g z ∂μ = 1) →
    Integrable (fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ν →
    klDiv ν μ ≠ ∞ →
    (∫⁻ z, ENNReal.ofReal
      (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) ∂ν) < ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Probability.modified_energy_integral_finite_literal U h_smooth hK hZ c C₀ _hc hE g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
