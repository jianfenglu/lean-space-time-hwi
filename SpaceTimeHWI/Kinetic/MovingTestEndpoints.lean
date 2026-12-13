/-
Moving-test endpoint identities from the actual kinetic continuity equation.
-/
module

public import SpaceTimeHWI.Analysis.NarrowMovingTest
public import SpaceTimeHWI.Kinetic.ContinuityEquationEndpoints
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving compact tests up to the endpoint times

An actual compact smooth spacetime observable has an integrable derivative
paired with the locally integrable occupation current. Testing the genuine
continuity equation against its product with a compact time test gives a
literal scalar weak derivative identity. Narrow continuity then preserves
the prescribed probability-law traces in the derived absolute-continuity
and every-endpoint formula.

The local integrability hypothesis concerns the actual full occupation
measure, including neighborhoods of the endpoint times. The source
application must derive it from its action bounds. No density time
regularity, chain rule, or desired endpoint identity is assumed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A genuine compact spacetime derivative paired with the actual locally
integrable current is integrable over the full occupation measure. -/
theorem integrable_moving_test_fderiv_current_occupationMeasure
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hac ν))
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ)) :
    Integrable (fun z => fderiv ℝ Φ z (1, b z)) (occupationMeasure hac ν) := by
  let D : 𝓓((⊤ : Opens (ℝ × X)), (ℝ × X) →L[ℝ] ℝ) :=
    TestFunction.fderivCLM ℝ ⊤ ⊤ Φ
  have hD (z : ℝ × X) : D z = fderiv ℝ Φ z := by
    rw [TestFunction.fderivCLM_apply_of_le Φ (by simp)]
  have hi := D.integrable_bilin (ContinuousLinearMap.id ℝ ((ℝ × X) →L[ℝ] ℝ))
    (hJ.locallyIntegrableOn univ)
  exact hi.congr (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.id_apply, hD])

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem fderiv_time_mul_spacetime_test
    {I : Opens ℝ} (η : 𝓓(I, ℝ)) (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ))
    (z : ℝ × X) (v : X) :
    fderiv ℝ (fun q : ℝ × X => η q.1 * Φ q) z (1, v) =
      deriv η z.1 * Φ z + η z.1 * fderiv ℝ Φ z (1, v) := by
  have hp : HasFDerivAt (fun q : ℝ × X => η q.1)
      ((fderiv ℝ η z.1).comp (ContinuousLinearMap.fst ℝ ℝ X)) z :=
    ((η.contDiff.differentiable (by simp) z.1).hasFDerivAt).comp z hasFDerivAt_fst
  have hq : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    (Φ.contDiff.differentiable (by simp) z).hasFDerivAt
  rw [fderiv_fun_mul hp.differentiableAt hq.differentiableAt, hp.fderiv, hq.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', fderiv_apply_one_eq_deriv, smul_eq_mul]
  ring

/-- A moving compact spacetime test has the claimed literal weak time
derivative under the actual occupation-measure continuity equation. -/
theorem probabilityCurve_moving_test_weak_deriv
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ))
    (η : 𝓓(⟨Ioo a c, isOpen_Ioo⟩, ℝ)) :
    (∫ t in Ioo a c, deriv η t * (∫ x, Φ (t, x) ∂probabilityCurveKernel hac ν t)) =
      -(∫ t in Ioo a c, η t *
        (∫ x, fderiv ℝ Φ (t, x) (1, b (t, x)) ∂probabilityCurveKernel hac ν t)) := by
  have hD := integrable_moving_test_fderiv_current_occupationMeasure hac ν hJ Φ
  have hsupp : Function.support (fun z : ℝ × X => η z.1 * Φ z) ⊆
      tsupport η ×ˢ (univ : Set X) := by
    intro z hz
    exact ⟨subset_tsupport η (fun heq => hz (by simp [heq])), mem_univ _⟩
  have hcompact : HasCompactSupport (fun z : ℝ × X => η z.1 * Φ z) :=
    HasCompactSupport.of_support_subset_isCompact Φ.hasCompactSupport (fun z hz =>
      subset_tsupport Φ (fun heq => hz (by simp [heq])))
  let Ψ : 𝓓(⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩, ℝ) :=
    { toFun := fun z => η z.1 * Φ z
      contDiff' := (η.contDiff.comp contDiff_fst).mul Φ.contDiff
      hasCompactSupport' := hcompact
      tsupport_subset' := by
        have hclosure : tsupport (fun z : ℝ × X => η z.1 * Φ z) ⊆
            tsupport η ×ˢ (univ : Set X) :=
          closure_minimal hsupp ((isClosed_tsupport η).prod isClosed_univ)
        intro z hz
        exact ⟨η.tsupport_subset (hclosure hz).1, mem_univ _⟩ }
  have hderiv (z : ℝ × X) : fderiv ℝ Ψ z (1, b z) =
      deriv η z.1 * Φ z + η z.1 * fderiv ℝ Φ z (1, b z) :=
    fderiv_time_mul_spacetime_test η Φ z (b z)
  have hFull : Integrable (fun z => fderiv ℝ Ψ z (1, b z)) (occupationMeasure hac ν) := by
    have hi := h.test_integrable Ψ
    change Integrable (fun z => fderiv ℝ Ψ z (1, b z))
      ((occupationMeasure hac ν).restrict (Ioo a c ×ˢ univ)) at hi
    rwa [occupationMeasure_restrict_time_interval hac ν] at hi
  have hFullZero : (∫ z, fderiv ℝ Ψ z (1, b z) ∂occupationMeasure hac ν) = 0 := by
    have hz := h.2 Ψ
    change (∫ z, fderiv ℝ Ψ z (1, b z)
      ∂(occupationMeasure hac ν).restrict (Ioo a c ×ˢ univ)) = 0 at hz
    rwa [occupationMeasure_restrict_time_interval hac ν] at hz
  have hSecond : Integrable (fun z => η z.1 * fderiv ℝ Φ z (1, b z))
      (occupationMeasure hac ν) :=
    hD.bdd_mul (η.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => (η : ℝ →ᵇ ℝ).norm_coe_le_norm z.1)
  have hFirst : Integrable (fun z => deriv η z.1 * Φ z) (occupationMeasure hac ν) := by
    apply (hFull.sub hSecond).congr
    exact Eventually.of_forall fun z => by
      change fderiv ℝ Ψ z (1, b z) - η z.1 * fderiv ℝ Φ z (1, b z) =
        deriv η z.1 * Φ z
      rw [hderiv z]
      ring
  have hsum : (∫ z, deriv η z.1 * Φ z ∂occupationMeasure hac ν) +
      (∫ z, η z.1 * fderiv ℝ Φ z (1, b z) ∂occupationMeasure hac ν) = 0 := by
    rw [← integral_add hFirst hSecond]
    calc
      _ = ∫ z, fderiv ℝ Ψ z (1, b z) ∂occupationMeasure hac ν :=
        integral_congr_ae (Eventually.of_forall fun z => (hderiv z).symm)
      _ = 0 := hFullZero
  rw [integral_occupationMeasure hac ν hFirst,
    integral_occupationMeasure hac ν hSecond] at hsum
  simp only [integral_const_mul] at hsum
  linarith

/-- The actual weak PDE implies the moving-test absolute-continuity and
endpoint formula. Narrow continuity supplies the prescribed time traces. -/
theorem probabilityCurve_moving_test_integral_eq_sub_of_weakContinuityEquation
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    (Φ : 𝓓((⊤ : Opens (ℝ × X)), ℝ)) :
    AbsolutelyContinuousOnInterval
        (fun t => ∫ x, Φ (t, x) ∂probabilityCurveKernel hac ν t) a c ∧
      ∀ (s : ℝ) (hs : s ∈ Icc a c) (t : ℝ) (ht : t ∈ Icc a c),
        (∫ x, Φ (t, x) ∂(ν ⟨t, ht⟩ : Measure X)) -
          (∫ x, Φ (s, x) ∂(ν ⟨s, hs⟩ : Measure X)) =
        ∫ r in s..t, ∫ x, fderiv ℝ Φ (r, x) (1, b (r, x))
          ∂probabilityCurveKernel hac ν r := by
  have hF : Continuous (fun t => ∫ x, Φ (t, x) ∂probabilityCurveKernel hac ν t) :=
    Analysis.continuous_integral_moving_test (ν.continuous.comp continuous_projIcc) Φ
  have hD := integrable_moving_test_fderiv_current_occupationMeasure hac ν hJ Φ
  have hG := integrable_integral_occupationMeasure hac ν hD
  obtain ⟨hFac, hFTC⟩ :=
    Analysis.absolutelyContinuousOnInterval_and_integral_eq_sub_of_weak_deriv hac
      hF.continuousOn hG (probabilityCurve_moving_test_weak_deriv hac ν hJ h Φ)
  refine ⟨hFac, ?_⟩
  intro s hs t ht
  simpa only [probabilityCurveKernel_of_mem hac ν ht,
    probabilityCurveKernel_of_mem hac ν hs] using hFTC s hs t ht

end SpaceTimeHWI.Kinetic

end
