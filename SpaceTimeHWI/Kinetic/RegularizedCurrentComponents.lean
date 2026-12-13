/-
Literal components of the regularized full occupation current.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Identifying the density and spatial current of the actual convolution

Continuous linear projections commute with the genuinely integrable compact
kernel average of the full current. This identifies the current used by the
smooth characteristic-law construction with the literal density, current and
quotient used in the occupation-compatibility estimates.

Only local integrability of the input full current is used. The stationary
background and mixing weight are arbitrary in the algebraic identity; their
positivity and normalization are separate hypotheses of the law construction.
These ordinary identities do not strengthen the source radial integrability
assumption or claim rough superposition.
-/

public section

open MeasureTheory
open scoped Convolution ENNReal

namespace SpaceTimeHWI.Kinetic

variable {X E : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The first and second components of the actual full-current convolution
are its literal density and spatial-current integrals. Compact kernel support
derives integrability from the locally integrable original full current. -/
theorem measure_current_convolution_components
    (η : Measure X) {B : X → E}
    (hJ : LocallyIntegrable (fun x => ((1 : ℝ), B x)) η)
    {k : X → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k) :
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let J := (fun x => ((1 : ℝ), B x)) ⋆[L, η] k
    ∀ y, (J y).1 = (∫ x, k (y - x) ∂η) ∧
      (J y).2 = ∫ x, k (y - x) • B x ∂η := by
  intro L J y
  have hi := hkc.convolutionExists_right L hJ hk y
  change Integrable (fun x => k (y - x) • ((1 : ℝ), B x)) η at hi
  have hfirst := ((ContinuousLinearMap.fst ℝ ℝ E).integral_comp_comm hi).symm
  have hsecond := ((ContinuousLinearMap.snd ℝ ℝ E).integral_comp_comm hi).symm
  change (∫ x, k (y - x) • ((1 : ℝ), B x) ∂η).1 =
    ∫ x, k (y - x) * 1 ∂η at hfirst
  change (∫ x, k (y - x) • ((1 : ℝ), B x) ∂η).2 =
    ∫ x, k (y - x) • B x ∂η at hsecond
  refine ⟨?_, ?_⟩
  · simpa only [J, convolution_def, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, mul_one] using hfirst
  · simpa only [J, convolution_def, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply] using hsecond

/-- The stationary-background regularized full current has exactly the
density, spatial current and quotient appearing in the occupation-error
estimate. No positivity or normalization is needed for this algebraic bridge. -/
theorem regularized_current_components_and_quotient
    (η : Measure X) {B : X → E}
    (hJ : LocallyIntegrable (fun x => ((1 : ℝ), B x)) η)
    {k : X → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (p : X → ℝ) (δ : ℝ) :
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let J := (fun x => ((1 : ℝ), B x)) ⋆[L, η] k
    let J' : X → ℝ × E := fun y => (1 - δ) • J y + δ • (p y, (0 : E))
    let r : X → ℝ := fun y => ∫ x, k (y - x) ∂η
    let j : X → E := fun y => ∫ x, k (y - x) • B x ∂η
    let q : X → ℝ := fun y => (1 - δ) * r y + δ * p y
    (∀ y, (J' y).1 = q y) ∧
      (∀ y, (J' y).2 = (1 - δ) • j y) ∧
      (fun y => ((J' y).1)⁻¹ • (J' y).2) =
        fun y => (q y)⁻¹ • ((1 - δ) • j y) := by
  intro L J J' r j q
  have hparts := measure_current_convolution_components η hJ hk hkc
  have hfirst (y : X) : (J' y).1 = q y := by
    change (1 - δ) * (J y).1 + δ * p y = (1 - δ) * r y + δ * p y
    rw [(hparts y).1]
  have hsecond (y : X) : (J' y).2 = (1 - δ) • j y := by
    change (1 - δ) • (J y).2 + δ • (0 : E) = (1 - δ) • j y
    rw [smul_zero, add_zero, (hparts y).2]
  refine ⟨hfirst, hsecond, ?_⟩
  funext y
  rw [hfirst, hsecond]

/-- The literal nonnegative mixed density is exactly the convex mixture of
the two density measures. This identifies the positive regularized law with
the normalized smoothing and its stationary background. -/
theorem withDensity_ofReal_convex_mixture
    {Y : Type*} [MeasurableSpace Y] (σ : Measure Y)
    {r p : Y → ℝ} (hr : Measurable r) (hp : Measurable p)
    (hr0 : ∀ x, 0 ≤ r x) (hp0 : ∀ x, 0 ≤ p x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    σ.withDensity (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • σ.withDensity (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x)) := by
  have hδc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have heq : (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • (fun x => ENNReal.ofReal (p x)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg hδc (hr0 x)) (mul_nonneg hδ0 (hp0 x)),
      ENNReal.ofReal_mul hδc, ENNReal.ofReal_mul hδ0]
  have hm : Measurable (ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x))) := by
    change Measurable (fun x => ENNReal.ofReal (1 - δ) * ENNReal.ofReal (r x))
    exact measurable_const.mul hr.ennreal_ofReal
  rw [heq, withDensity_add_left hm,
    withDensity_smul _ hr.ennreal_ofReal, withDensity_smul _ hp.ennreal_ofReal]

end SpaceTimeHWI.Kinetic

end
