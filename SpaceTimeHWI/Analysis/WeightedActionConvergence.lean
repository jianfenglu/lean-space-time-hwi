/-
Convergence of the literal normalized fields under extended quadratic-action convergence.
-/
module

public import SpaceTimeHWI.Analysis.WeightedFieldTail
public import SpaceTimeHWI.Analysis.WeightedAction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weighted-field convergence with the source's density and current data

The final declaration is a candidate source-facing formulation of Lemma A.2
of Li--Lu, arXiv:2611.04831v2. It uses independently quantified Euclidean base
and value dimensions, an arbitrary open domain, real a.e.-nonnegative density
representatives, genuine L1 convergence, compact smooth distributional tests,
the source's zero-density conditions, and extended action converging to a finite
limit. Local integrability makes the ordinary vector fields' distributional
interpretation explicit.

The conclusion uses the extended L2 seminorm of the difference of the literal
quotients. Thus finitely many initial infinite-action terms are permitted.
There is no additional weak-convergence, separability, positivity-away-from-zero,
or all-initial-actions-finite premise. This declaration has not been author
approved or frozen as a source anchor.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

/-- The actual extended L2 seminorm is the square root of the extended integral
of the squared ordinary norm, including infinite values. -/
theorem eLpNorm_two_eq_lintegral_norm_sq_rpow
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

/-- Candidate formulation of Lemma A.2: convergence in L1 of the nonnegative
densities, local distributional convergence of the vector fields, the
zero-density conditions, and convergence of extended actions to a finite limit
imply strong L2 convergence of the literal normalized fields. -/
theorem weighted_fields_convergence {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hr : ∀ n, Integrable (r n) (volume.restrict Ω))
    (hs : Integrable s (volume.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ s x)
    (hB : ∀ n, LocallyIntegrableOn (B n) Ω volume)
    (hB₀ : LocallyIntegrableOn B₀ Ω volume)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hdist : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, φ x • B n x) atTop (𝓝 (∫ x in Ω, φ x • B₀ x)))
    (hzero : ∀ n, ∀ᵐ x ∂volume.restrict Ω, r n x = 0 → B n x = 0)
    (hzero₀ : ∀ᵐ x ∂volume.restrict Ω, s x = 0 → B₀ x = 0)
    (henergy : Tendsto
      (fun n => ∫⁻ x in Ω,
        (‖B n x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r n x)) atTop
      (𝓝 (∫⁻ x in Ω, (‖B₀ x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (s x))))
    (hfinite : (∫⁻ x in Ω,
      (‖B₀ x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (s x)) < ⊤) :
    Tendsto
      (fun n => eLpNorm
        (fun x => (Real.sqrt (r n x))⁻¹ • B n x - (Real.sqrt (s x))⁻¹ • B₀ x)
        2 (volume.restrict Ω)) atTop (𝓝 0) := by
  let ν := volume.restrict Ω
  have heq (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
      (hf : AEMeasurable f ν) (hV : AEStronglyMeasurable V ν)
      (hn : ∀ᵐ x ∂ν, 0 ≤ f x) (hz : ∀ᵐ x ∂ν, f x = 0 → V x = 0) :
      eLpNorm (fun x => (Real.sqrt (f x))⁻¹ • V x) 2 ν =
        (∫⁻ x, quadraticAction (f x).toNNReal (V x) ∂ν) ^ (1 / 2 : ℝ) := by
    have hmeas : AEStronglyMeasurable (fun x => (Real.sqrt (f x))⁻¹ • V x) ν := by
      simpa only [Pi.smul_def', Pi.inv_apply] using hf.sqrt.inv.aestronglyMeasurable.smul hV
    rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hmeas,
      ← lintegral_real_action_eq_lintegral_norm_sq hn hz]
  have hq₀ : MemLp (fun x => (Real.sqrt (s x))⁻¹ • B₀ x) 2 ν :=
    memLp_inv_sqrt_smul_of_real_action hs.aestronglyMeasurable.aemeasurable hsn
      hB₀.aestronglyMeasurable hfinite.ne
  have hqzero : ∀ᵐ x ∂ν, s x = 0 → (Real.sqrt (s x))⁻¹ • B₀ x = 0 := by
    filter_upwards with x
    intro hx
    rw [hx, Real.sqrt_zero, inv_zero, zero_smul]
  have hnorm : Tendsto
      (fun n => eLpNorm (fun x => (Real.sqrt (r n x))⁻¹ • B n x) 2 ν) atTop
      (𝓝 (eLpNorm (fun x => (Real.sqrt (s x))⁻¹ • B₀ x) 2 ν)) := by
    rw [heq s B₀ hs.aestronglyMeasurable.aemeasurable hB₀.aestronglyMeasurable hsn hzero₀]
    have hp : Tendsto
        (fun n => (∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂ν) ^ (1 / 2 : ℝ))
        atTop (𝓝 ((∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂ν) ^ (1 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp henergy
    exact hp.congr' (Eventually.of_forall fun n =>
      (heq (r n) (B n) (hr n).aestronglyMeasurable.aemeasurable
        (hB n).aestronglyMeasurable (hrn n) (hzero n)).symm)
  have hweighted : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x •
        (Real.sqrt (r n x) • ((Real.sqrt (r n x))⁻¹ • B n x)) ∂ν) atTop
        (𝓝 (∫ x, φ x • (Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B₀ x)) ∂ν)) := by
    intro φ hφ hc hinside
    have heqn (n : ℕ) :
        (∫ x, φ x • (Real.sqrt (r n x) • ((Real.sqrt (r n x))⁻¹ • B n x)) ∂ν) =
          ∫ x, φ x • B n x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_sqrt_smul_inv_sqrt_smul_of_zero (hrn n) (hzero n)] with x hx
      rw [hx]
    have heq₀ :
        (∫ x, φ x • (Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B₀ x)) ∂ν) =
          ∫ x, φ x • B₀ x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_sqrt_smul_inv_sqrt_smul_of_zero hsn hzero₀] with x hx
      rw [hx]
    rw [heq₀]
    exact (hdist φ hφ hc hinside).congr' (Eventually.of_forall fun n => (heqn n).symm)
  simpa only [Pi.sub_def] using
    eLpNorm_sub_tendsto_zero_of_weighted_distributional_tendsto hΩ hr hs hrn hsn hrconv
      hq₀ hqzero hnorm hweighted

end SpaceTimeHWI.Analysis

end
