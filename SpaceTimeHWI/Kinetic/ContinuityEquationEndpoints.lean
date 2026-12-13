/-
Endpoint identities from the actual spacetime continuity equation.
-/
module

public import SpaceTimeHWI.Analysis.WeakDerivativeFTC
public import SpaceTimeHWI.Kinetic.ControlledDrift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal compact-test identities up to the endpoints

The actual occupation measure and narrowly continuous probability curve are
used throughout. Compact spatial derivative pairings are proved integrable
up to both endpoints from local current integrability on all spacetime.
The controlled Hamiltonian specialization supplies that property from finite
control action, without requiring a global force moment.

Tensor products of actual compact tests give the scalar weak derivative
identity. Absolute continuity and endpoint identities are conclusions, and
no continuous-path law or superposition theorem is assumed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
/-- Narrow continuity gives continuity of the actual compact-test marginal
observable, including the constant endpoint extension used by the kernel. -/
theorem continuous_integral_probabilityCurveKernel {a c : ℝ} (hac : a ≤ c)
    (ν : C(Icc a c, ProbabilityMeasure X)) (φ : 𝓓(⊤, ℝ)) :
    Continuous (fun t => ∫ x, φ x ∂probabilityCurveKernel hac ν t) := by
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (φ : X →ᵇ ℝ)).comp (ν.continuous.comp continuous_projIcc)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- A genuinely integrable spacetime observable has an integrable actual
conditional integral in the source time measure. -/
theorem integrable_integral_occupationMeasure {a c : ℝ} (hac : a ≤ c)
    (ν : C(Icc a c, ProbabilityMeasure X)) {F : ℝ × X → ℝ}
    (hF : Integrable F (occupationMeasure hac ν)) :
    IntegrableOn (fun t => ∫ x, F (t, x) ∂probabilityCurveKernel hac ν t) (Ioo a c) := by
  change Integrable F
    ((Kernel.const Unit (volume.restrict (Ioo a c)) ⊗ₖ
      Kernel.prodMkLeft Unit (probabilityCurveKernel hac ν)) ()) at hF
  simpa only [IntegrableOn, Kernel.const_apply, Kernel.prodMkLeft_apply]
    using hF.integral_compProd

/-- The spatial derivative of a compact test paired with the actual drift
is integrable in spacetime, including neighborhoods of endpoint times.
Only compact spatial force bounds are used through the local current. -/
theorem integrable_test_fderiv_drift_occupationMeasure {a c : ℝ} (hac : a ≤ c)
    (ν : C(Icc a c, ProbabilityMeasure X)) {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hac ν))
    (φ : 𝓓(⊤, ℝ)) :
    Integrable (fun z => fderiv ℝ φ z.2 (b z)) (occupationMeasure hac ν) := by
  let K : Set (ℝ × X) := Icc a c ×ˢ tsupport φ
  have hK : IsCompact K := isCompact_Icc.prod φ.hasCompactSupport
  have hb : IntegrableOn b K (occupationMeasure hac ν) :=
    (hJ.integrableOn_isCompact hK).snd
  have hdf : Continuous (fun z : ℝ × X => fderiv ℝ φ z.2) :=
    (φ.contDiff.continuous_fderiv (by simp)).comp continuous_snd
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdf.continuousOn
  have hbound : ∀ᵐ z ∂(occupationMeasure hac ν).restrict K,
      ‖fderiv ℝ φ z.2‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hpair : IntegrableOn (fun z => fderiv ℝ φ z.2 (b z)) K
      (occupationMeasure hac ν) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      hdf.aestronglyMeasurable hbound hb
  apply hpair.integrable_of_ae_notMem_eq_zero
  filter_upwards [ae_mem_time_interval_occupationMeasure hac ν] with z hz hnot
  have hx : z.2 ∉ tsupport φ := fun hx =>
    hnot ⟨⟨hz.1.le, hz.2.le⟩, hx⟩
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem fderiv_tensor_test_apply {I : Opens ℝ}
    (ψ : 𝓓(I, ℝ)) (φ : 𝓓((⊤ : Opens X), ℝ)) (t : ℝ) (x v : X) :
    fderiv ℝ (fun z : ℝ × X => ψ z.1 * φ z.2) (t, x) (1, v) =
      deriv ψ t * φ x + ψ t * fderiv ℝ φ x v := by
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ t) t :=
    (ψ.contDiff.differentiable (by simp) t).hasFDerivAt
  have hφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : ℝ × X → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ X) (t, x) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × X → X)
      (ContinuousLinearMap.snd ℝ ℝ X) (t, x) := hasFDerivAt_snd
  have hp : HasFDerivAt (fun z : ℝ × X => ψ z.1)
      ((fderiv ℝ ψ t).comp (ContinuousLinearMap.fst ℝ ℝ X)) (t, x) :=
    hψ.comp (t, x) hfst
  have hq : HasFDerivAt (fun z : ℝ × X => φ z.2)
      ((fderiv ℝ φ x).comp (ContinuousLinearMap.snd ℝ ℝ X)) (t, x) :=
    hφ.comp (t, x) hsnd
  rw [fderiv_fun_mul hp.differentiableAt hq.differentiableAt, hp.fderiv, hq.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderiv_apply_one_eq_deriv, smul_eq_mul]
  ring

/-- The actual spacetime weak equation and genuine local current
integrability up to the time endpoints imply absolute continuity of every
compact-test marginal observable and its exact endpoint integral identity.
The kernel is used only as the proved extension of the given curve. -/
theorem probabilityCurve_integral_eq_sub_of_weakContinuityEquation
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    (φ : 𝓓((⊤ : Opens X), ℝ)) :
    AbsolutelyContinuousOnInterval
        (fun t => ∫ x, φ x ∂probabilityCurveKernel hac ν t) a c ∧
      ∀ (s : ℝ) (hs : s ∈ Icc a c) (t : ℝ) (ht : t ∈ Icc a c),
        (∫ x, φ x ∂(ν ⟨t, ht⟩ : Measure X)) -
          (∫ x, φ x ∂(ν ⟨s, hs⟩ : Measure X)) =
        ∫ r in s..t, ∫ x, fderiv ℝ φ x (b (r, x))
          ∂probabilityCurveKernel hac ν r := by
  let F : ℝ → ℝ := fun t => ∫ x, φ x ∂probabilityCurveKernel hac ν t
  let G : ℝ → ℝ := fun t => ∫ x, fderiv ℝ φ x (b (t, x))
    ∂probabilityCurveKernel hac ν t
  have hF : Continuous F := continuous_integral_probabilityCurveKernel hac ν φ
  have hD : Integrable (fun z => fderiv ℝ φ z.2 (b z)) (occupationMeasure hac ν) :=
    integrable_test_fderiv_drift_occupationMeasure hac ν hJ φ
  have hG : IntegrableOn G (Ioo a c) := integrable_integral_occupationMeasure hac ν hD
  have hweak (ψ : 𝓓(⟨Ioo a c, isOpen_Ioo⟩, ℝ)) :
      (∫ t in Ioo a c, deriv ψ t * F t) = -(∫ t in Ioo a c, ψ t * G t) := by
    have hsupp : Function.support (fun z : ℝ × X => ψ z.1 * φ z.2) ⊆
        tsupport ψ ×ˢ tsupport φ := by
      intro z hz
      have hψnz : ψ z.1 ≠ 0 := fun heq => hz (by simp [heq])
      have hφnz : φ z.2 ≠ 0 := fun heq => hz (by simp [heq])
      exact ⟨subset_tsupport ψ hψnz, subset_tsupport φ hφnz⟩
    let Φ : 𝓓(⟨Ioo a c ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩, ℝ) :=
      { toFun := fun z => ψ z.1 * φ z.2
        contDiff' := (ψ.contDiff.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (ψ.hasCompactSupport.prod φ.hasCompactSupport) hsupp
        tsupport_subset' := by
          have hclosure : tsupport (fun z : ℝ × X => ψ z.1 * φ z.2) ⊆
              tsupport ψ ×ˢ tsupport φ :=
            closure_minimal hsupp ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
          intro z hz
          exact ⟨ψ.tsupport_subset (hclosure hz).1, mem_univ _⟩ }
    have hderiv (z : ℝ × X) : fderiv ℝ Φ z (1, b z) =
        deriv ψ z.1 * φ z.2 + ψ z.1 * fderiv ℝ φ z.2 (b z) := by
      rcases z with ⟨t, x⟩
      exact fderiv_tensor_test_apply ψ φ t x (b (t, x))
    have hFull : Integrable (fun z => fderiv ℝ Φ z (1, b z)) (occupationMeasure hac ν) := by
      have hi := h.test_integrable Φ
      change Integrable (fun z => fderiv ℝ Φ z (1, b z))
        ((occupationMeasure hac ν).restrict (Ioo a c ×ˢ univ)) at hi
      rwa [occupationMeasure_restrict_time_interval hac ν] at hi
    have hFullZero : (∫ z, fderiv ℝ Φ z (1, b z) ∂occupationMeasure hac ν) = 0 := by
      have hz := h.2 Φ
      change (∫ z, fderiv ℝ Φ z (1, b z)
        ∂(occupationMeasure hac ν).restrict (Ioo a c ×ˢ univ)) = 0 at hz
      rwa [occupationMeasure_restrict_time_interval hac ν] at hz
    have hSecond : Integrable (fun z => ψ z.1 * fderiv ℝ φ z.2 (b z))
        (occupationMeasure hac ν) :=
      hD.bdd_mul (ψ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => (ψ : ℝ →ᵇ ℝ).norm_coe_le_norm z.1)
    have hFirst : Integrable (fun z => deriv ψ z.1 * φ z.2) (occupationMeasure hac ν) := by
      apply (hFull.sub hSecond).congr
      exact Eventually.of_forall fun z => by
        change fderiv ℝ Φ z (1, b z) - ψ z.1 * fderiv ℝ φ z.2 (b z) =
          deriv ψ z.1 * φ z.2
        rw [hderiv z]
        ring
    have hsum : (∫ z, deriv ψ z.1 * φ z.2 ∂occupationMeasure hac ν) +
        (∫ z, ψ z.1 * fderiv ℝ φ z.2 (b z) ∂occupationMeasure hac ν) = 0 := by
      rw [← integral_add hFirst hSecond]
      calc
        _ = ∫ z, fderiv ℝ Φ z (1, b z) ∂occupationMeasure hac ν :=
          integral_congr_ae (Eventually.of_forall fun z => (hderiv z).symm)
        _ = 0 := hFullZero
    rw [integral_occupationMeasure hac ν hFirst,
      integral_occupationMeasure hac ν hSecond] at hsum
    simp only [integral_const_mul] at hsum
    change (∫ t in Ioo a c, deriv ψ t * F t) +
      (∫ t in Ioo a c, ψ t * G t) = 0 at hsum
    linarith
  obtain ⟨hFac, hFTC⟩ :=
    Analysis.absolutelyContinuousOnInterval_and_integral_eq_sub_of_weak_deriv
      hac hF.continuousOn hG hweak
  refine ⟨hFac, ?_⟩
  intro s hs t ht
  have hst := hFTC s hs t ht
  dsimp only [F, G] at hst
  simpa only [probabilityCurveKernel_of_mem hac ν ht,
    probabilityCurveKernel_of_mem hac ν hs] using hst

section ControlledHamiltonian

variable {d : ℕ}
local notation "H" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (H × H)

/-- Finite source control action discharges all local drift integrability
needed for the actual controlled Hamiltonian marginal identity. No all-time
second moment, global force integrability, AC observable, or endpoint formula
is required as a premise. -/
theorem controlled_probabilityCurve_integral_eq_sub
    {T : ℝ} (hT : 0 ≤ T) (ν : C(Icc 0 T, ProbabilityMeasure P))
    {U : H → ℝ} (hU : ContDiff ℝ 1 U)
    (A : ℝ × P → H) (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν) <
      (⊤ : ℝ≥0∞))
    (h : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν)
      (fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)))
    (φ : 𝓓((⊤ : Opens P), ℝ)) :
    AbsolutelyContinuousOnInterval
        (fun t => ∫ x, φ x ∂probabilityCurveKernel hT ν t) 0 T ∧
      ∀ (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T),
        (∫ x, φ x ∂(ν ⟨t, ht⟩ : Measure P)) -
          (∫ x, φ x ∂(ν ⟨s, hs⟩ : Measure P)) =
        ∫ r in s..t, ∫ x, fderiv ℝ φ x
          (WithLp.toLp 2 (x.snd, -gradient U x.fst + A (r, x)))
          ∂probabilityCurveKernel hT ν r := by
  exact probabilityCurve_integral_eq_sub_of_weakContinuityEquation hT ν
    (locallyIntegrable_controlled_hamiltonian_current hU hA hfinite) h φ

end ControlledHamiltonian

end SpaceTimeHWI.Kinetic

end
