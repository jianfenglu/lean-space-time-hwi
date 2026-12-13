/-
Distributional divergence with genuine locally integrable currents.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak divergence of an actual current

This ordinary analytic relation uses a vector-valued current and an actual
reference measure. Its compact-test pairings are proved integrable. Moving a
nonnegative density between the current and the reference measure preserves
the relation, including on the zero-density set.

On spacetime, the continuity equation has current `(1, b)` against an
occupation measure, or current `(r, r • b)` against Lebesgue measure. These
foundations do not assert a superposition theorem or a path law.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped Distributions ContDiff NNReal ENNReal

namespace SpaceTimeHWI.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Zero distributional divergence relative to the given measure on the given
open set. Local integrability is part of the literal relation. -/
@[expose] def HasWeakDivergenceZero (Ω : Opens X) (μ : Measure X) (J : X → X) : Prop :=
  LocallyIntegrableOn J Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (J x) ∂μ = 0

variable {Ω : Opens X} {μ : Measure X} {J J' : X → X}

/-- Every pairing in the weak-divergence relation is genuinely integrable. -/
theorem HasWeakDivergenceZero.test_integrable (h : HasWeakDivergenceZero Ω μ J)
    (φ : 𝓓(Ω, ℝ)) : IntegrableOn (fun x => fderiv ℝ φ x (J x)) Ω μ := by
  let ψ : 𝓓(Ω, X →L[ℝ] ℝ) := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x := by
    rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hi := ψ.integrable_bilin (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)) h.1
  exact (hi.congr (Eventually.of_forall fun x => by simp only
    [ContinuousLinearMap.id_apply, hψ])).integrableOn

omit [BorelSpace X] in
/-- The current is an a.e. observable, without pointwise representative choices. -/
theorem HasWeakDivergenceZero.congr_ae (h : HasWeakDivergenceZero Ω μ J)
    (hJ : J =ᵐ[μ.restrict Ω] J') : HasWeakDivergenceZero Ω μ J' := by
  refine ⟨h.1.congr hJ, fun φ => ?_⟩
  calc
    (∫ x in Ω, fderiv ℝ φ x (J' x) ∂μ) =
        ∫ x in Ω, fderiv ℝ φ x (J x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hJ] with x hx
      rw [hx]
    _ = 0 := h.2 φ

section Density

variable [LocallyCompactSpace X]

/-- Moving a nonnegative density between measure and current preserves local
integrability. No positivity away from zero is required. -/
theorem locallyIntegrableOn_withDensity_iff_smul {r : X → ℝ≥0}
    (hr : Measurable r) :
    LocallyIntegrableOn J Ω (μ.withDensity (fun x => r x)) ↔
      LocallyIntegrableOn (fun x => (r x : ℝ) • J x) Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed,
    locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _hkΩ
  apply forall_congr'
  intro hk
  rw [IntegrableOn, restrict_withDensity hk.measurableSet]
  exact integrable_withDensity_iff_integrable_coe_smul hr

/-- The measure form and density-current form of the distributional equation
are equivalent, with local integrability proved in both directions. -/
theorem hasWeakDivergenceZero_withDensity_iff {r : X → ℝ≥0}
    (hr : Measurable r) :
    HasWeakDivergenceZero Ω (μ.withDensity (fun x => r x)) J ↔
      HasWeakDivergenceZero Ω μ (fun x => (r x : ℝ) • J x) := by
  unfold HasWeakDivergenceZero
  rw [locallyIntegrableOn_withDensity_iff_smul hr]
  apply and_congr_right
  intro _hJ
  apply forall_congr'
  intro φ
  rw [setIntegral_withDensity_eq_setIntegral_smul hr _ Ω.isOpen.measurableSet]
  simp only [map_smul, NNReal.smul_def]

/-- The same local-integrability conversion for real representatives requires
measurability and nonnegativity only a.e. on the declared open set. -/
theorem locallyIntegrableOn_withDensity_ofReal_iff_smul {r : X → ℝ}
    (hr : AEMeasurable r (μ.restrict Ω)) (hr0 : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r x) :
    LocallyIntegrableOn J Ω (μ.withDensity (fun x => ENNReal.ofReal (r x))) ↔
      LocallyIntegrableOn (fun x => r x • J x) Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed,
    locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hkΩ
  apply forall_congr'
  intro hk
  rw [IntegrableOn, restrict_withDensity hk.measurableSet,
    integrable_withDensity_iff_integrable_smul₀' (hr.mono_set hkΩ).ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hkΩ hr0] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- The real density-current equation and occupation-measure equation agree
for a.e. nonnegative representatives, including vacuum, without assumptions
on their values or integrability outside the open source domain. -/
theorem hasWeakDivergenceZero_withDensity_ofReal_iff {r : X → ℝ}
    (hr : AEMeasurable r (μ.restrict Ω)) (hr0 : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r x) :
    HasWeakDivergenceZero Ω (μ.withDensity (fun x => ENNReal.ofReal (r x))) J ↔
      HasWeakDivergenceZero Ω μ (fun x => r x • J x) := by
  unfold HasWeakDivergenceZero
  rw [locallyIntegrableOn_withDensity_ofReal_iff_smul hr hr0]
  apply and_congr_right
  intro _hJ
  apply forall_congr'
  intro φ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hr.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _ Ω.isOpen.measurableSet]
  have heq : (∫ x in Ω, (ENNReal.ofReal (r x)).toReal • fderiv ℝ φ x (J x) ∂μ) =
      ∫ x in Ω, fderiv ℝ φ x (r x • J x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr0] with x hx
    rw [ENNReal.toReal_ofReal hx, map_smul]
  rw [heq]

end Density

end SpaceTimeHWI.Analysis

end
