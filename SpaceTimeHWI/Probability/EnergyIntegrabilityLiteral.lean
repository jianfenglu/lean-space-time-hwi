/-
Literal Gibbs measure interface for the source energy-integrability lemma.
-/
module

public import SpaceTimeHWI.Probability.EnergyIntegrability
import Mathlib.Tactic.Positivity

/-!
# Finite integral of the fixed source energy

This ordinary provider retains the Appendix A standing assumptions and the
already fixed coercive energy from equation `energy`. Its coefficients are
fixed before the input density. The conclusion is the actual nonnegative
extended integral, rather than a real integral that defaults on divergence.
The stronger integrability theorem supplies the proof; reference-law second
moment and nonnegative c are retained because they belong to the source.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Probability

/-- Literal A.6 provider, including the standing reference-law second moment
and the fixed energy's source coercivity property. -/
theorem modified_energy_integral_finite_literal {d : ℕ}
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
      (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) ∂ν) < ∞ := by
  dsimp only
  intro _hμ_second hg hg_nonneg hg_mass h_second h_entropy
  have h_integrable := gibbs_modified_energy_integrable
    U h_smooth hK hZ g c C₀ hg hg_nonneg hg_mass h_second h_entropy
  apply (hasFiniteIntegral_iff_ofReal ?_).mp h_integrable.hasFiniteIntegral
  apply Filter.Eventually.of_forall
  intro z
  exact (by positivity : 0 ≤ 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2).trans (hE z)

end SpaceTimeHWI.Probability

end
