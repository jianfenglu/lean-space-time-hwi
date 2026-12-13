/-
Strong convergence of the actual force-corrected Galilean current.
-/
module

public import SpaceTimeHWI.Analysis.WeightedActionSmoothing
public import SpaceTimeHWI.Analysis.GalileanForceL2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Abel

/-!
# The corrected force current

The actual globally convergent uncorrected normalized current is restricted
to a compact phase set and added to the vanishing local force correction.
The source kernel and corrected current are displayed literally. This
ordinary provider proves the force-current part of the approximation;
the weak ordinary-score and kinetic PDE bridges are separate obligations.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution ContDiff

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The source's full corrected velocity current converges after literal
inverse-square-root normalization, on every compact phase-space set. -/
theorem tendsto_normalized_galilean_corrected_current_zero_right
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hrn : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      ((((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2) +
        (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • gradient U z.2.1 -
        ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w) • gradient U w.1)) z.2) -
      (Real.sqrt (r z))⁻¹ • B z)
      2 (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)))
      (𝓝[>] 0) (𝓝 0) := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let μ := ν.prod (volume : Measure P)
  let μQ := ν.prod ((volume : Measure P).restrict Q)
  let k (ε : ℝ) (t : ℝ) (y : P) :=
    (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2))
  let R (ε : ℝ) (z : Z) :=
    (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C (ε : ℝ) (z : Z) :=
    (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2
  let E (ε : ℝ) (z : Z) := galileanForceError (scaledPhaseKernel θ ε) r (gradient U) z
  let A (ε : ℝ) (z : Z) := (Real.sqrt (R ε z))⁻¹ • C ε z - (Real.sqrt (r z))⁻¹ • B z
  let D (ε : ℝ) (z : Z) := (Real.sqrt (R ε z))⁻¹ • E ε z
  have hglobal : Tendsto (fun ε : ℝ => eLpNorm (A ε) 2 μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_normalized_galilean_convolution_zero_right hθ hc hθn hmass hr hrn hB hfinite
  have hμ : μQ ≤ μ := by
    change ν.prod (volume.restrict Q) ≤ ν.prod volume
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hlocal : Tendsto (fun ε : ℝ => eLpNorm (A ε) 2 μQ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
      (fun _ => bot_le) (fun ε => eLpNorm_mono_measure (A ε) hμ)
  have herror : Tendsto (fun ε : ℝ => eLpNorm (D ε) 2 μQ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_normalized_galilean_gradient_error_zero_right hU hθ hc hθn hmass hQ hT hr hrn
  have hsum : Tendsto (fun ε : ℝ => eLpNorm (A ε + D ε) 2 μQ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (a := (0 : ℝ≥0∞)) tendsto_const_nhds
      (by simpa only [add_zero] using hlocal.add herror) (fun _ => bot_le)
    intro ε
    exact eLpNorm_add_le (by norm_num)
  convert hsum using 1
  funext ε
  congr 1
  funext z
  dsimp only [A, D, C, R, E, k, galileanForceError, scaledPhaseKernel, Pi.add_apply]
  simp only [smul_add, smul_sub]
  abel

end SpaceTimeHWI.Analysis

end
