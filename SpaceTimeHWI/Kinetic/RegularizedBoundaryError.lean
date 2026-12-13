/-
Actual positive regularization with explicit stationary boundary error.
-/
module

public import SpaceTimeHWI.Kinetic.StationaryExtensionError
public import SpaceTimeHWI.Kinetic.RegularizedCurrentError
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Common-observable regularization errors with shrinking time buffers

The literal stationary extension of an actual probability curve supplies the
input measure and the zero-exterior current. Positive regularization uses
their actual convolutions and a positive stationary background. Its error
against the same bounded continuous observable is bounded by the original
occupation error, the two time-boundary contributions, kernel oscillation,
and the explicit background contribution.

Integrability of the extended drift is derived from the proved error
integrability, and total occupation mass is the actual buffered interval
length. This quantitative ordinary helper constructs no rough path law and
does not assert the remaining regularized marginal limit or outer radial
localization required for Lemma A.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The positive quotient of the actual convolved stationary-extension
current has a genuinely integrable error against one common observable.
The bound retains the original occupation error and explicitly accounts for
the two shrinking time buffers, kernel oscillation and positive background. -/
theorem integral_regularized_stationary_extension_sub_le
    {c a b d ε ω : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hε : 0 ≤ ε) (hleft : a - c ≤ 2 * ε) (hright : d - b ≤ 2 * ε)
    (ν : C(Icc a b, ProbabilityMeasure E)) {B : ℝ × E → E}
    (hB : Integrable B (occupationMeasure hab ν))
    (σ : Measure (ℝ × E)) [SFinite σ] [σ.IsAddRightInvariant]
    {k : ℝ × E → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hki : Integrable k σ) (hk0 : ∀ z, 0 ≤ k z) (hkmass : ∫ z, k z ∂σ = 1)
    {p : ℝ × E → ℝ} (hp : Measurable p) (hp0 : ∀ z, 0 < p z)
    {S : Set (ℝ × E)} (hpi : IntegrableOn p S σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (G : (ℝ × E) →ᵇ E) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    let η' := occupationMeasure hcd ν'
    let B' := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
    let r := fun y => ∫ x, k (y - x) ∂η'
    let j := fun y => ∫ x, k (y - x) • B' x ∂η'
    let q := fun y => (1 - δ) * r y + δ * p y
    let b' := fun y => (q y)⁻¹ • ((1 - δ) • j y)
    (∀ᵐ x ∂η', ∀ y, k (y - x) ≠ 0 → ‖G x - G y‖ ≤ ω) →
      Integrable (fun y => b' y - G y)
        ((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y))) ∧
      (∫ y, ‖b' y - G y‖
        ∂((σ.restrict S).withDensity (fun y => ENNReal.ofReal (q y)))) ≤
        (1 - δ) * ((∫ x, ‖B x - G x‖ ∂occupationMeasure hab ν) +
          4 * ε * ‖G‖ + ω * (d - c)) +
          δ * (∫ y in S, p y * ‖G y‖ ∂σ) := by
  intro hcd ν' η' B' r j q b' hosc
  obtain ⟨herror, hboundary⟩ :=
    integral_norm_sub_stationary_extension_le_four_mul hca hab hbd hε hleft hright
      ν hB G le_rfl
  have hBi : Integrable B' η' := by
    have hi := herror.add (G.integrable (μ := η'))
    change Integrable (fun z => (B' z - G z) + G z) η' at hi
    simpa only [sub_add_cancel] using hi
  have hmass : η'.real univ = d - c := by
    change (occupationMeasure hcd ν').real univ = d - c
    rw [measureReal_def, occupationMeasure_univ hcd ν',
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  obtain ⟨hi, hle⟩ := integral_regularized_current_sub_le_of_kernel_oscillation
    (η := η') (σ := σ) hk hkc hki hk0 hkmass hBi hp hp0 hpi hδ0 hδ1 G hosc
  refine ⟨hi, hle.trans ?_⟩
  rw [hmass]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hboundary le_rfl) (sub_nonneg.mpr hδ1)) le_rfl

end SpaceTimeHWI.Kinetic

end
