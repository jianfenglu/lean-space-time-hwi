/-
Quadratic observables on actual parameterized probability laws.
-/
module

public import SpaceTimeHWI.Transport.WassersteinQuadraticIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time integration of quadratic observables

The actual second moment bounds the full extended integral of a quadratic
observable's norm. For a measurable Markov kernel over a finite parameter
measure this proves genuine integrability of the composition-product
observable. A finite common bound may hold only eventually in a sequence.

Pointwise W2 convergence then gives convergence of slice integrals. Their
joint measurability is proved by the kernel integral theorem, their common
integrable bound follows from the actual moments, and dominated convergence
permits parameter integration. The final theorem identifies full space-time
integrals by Fubini only after proving their integrability.

These ordinary providers do not assume time-integrated observable convergence
or claim the source's weighted-displacement conclusion. The uniform moment
bounds and actual graph kernels must be supplied by their proved source-curve
constructions.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [NormedAddCommGroup F]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- A literal quadratic growth bound controls the full extended norm
integral by the actual second moment. Infinite values are retained. -/
theorem lintegral_eNorm_le_quadratic_moment (μ : ProbabilityMeasure X)
    {φ : X → F} {C : ℝ≥0} (hbound : ∀ x, ‖φ x‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2)) :
    (∫⁻ x, ‖φ x‖ₑ ∂(μ : Measure X)) ≤
      (C : ℝ≥0∞) * (1 + ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) := by
  calc
    (∫⁻ x, ‖φ x‖ₑ ∂(μ : Measure X)) ≤
        ∫⁻ x, (C : ℝ≥0∞) * (1 + ‖x‖ₑ ^ (2 : ℝ)) ∂(μ : Measure X) := by
      apply lintegral_mono
      intro x
      have h := ENNReal.ofReal_le_ofReal (hbound x)
      simpa only [ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_coe_nnreal,
        ENNReal.rpow_two] using h
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_add_left measurable_const, lintegral_const]
      simp only [measure_univ, mul_one]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- A finite uniform moment bound proves genuine integrability on the
actual parameter-law composition product. -/
theorem integrable_compProd_of_quadratic_moment_bound
    {T : Type*} [MeasurableSpace T] (η : Measure T) [IsFiniteMeasure η]
    (κ : Kernel T X) [IsMarkovKernel κ] {φ : T × X → F}
    (hφ : StronglyMeasurable φ) {C : ℝ≥0}
    (hbound : ∀ t x, ‖φ (t, x)‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2))
    {M : ℝ≥0∞} (hMfin : M < ⊤)
    (hM : ∀ᵐ t ∂η, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κ t) ≤ M) :
    Integrable φ (η ⊗ₘ κ) := by
  refine ⟨hφ.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [Measure.lintegral_compProd hφ.eNorm]
  apply lt_of_le_of_lt (lintegral_mono_ae ?_)
    (show (∫⁻ _ : T, (C : ℝ≥0∞) * (1 + M) ∂η) < ⊤ from ?_)
  · filter_upwards [hM] with t ht
    exact (lintegral_eNorm_le_quadratic_moment ⟨κ t, inferInstance⟩ (hbound t)).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl ht))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨by norm_num, hMfin⟩))
      (measure_lt_top η Set.univ)

variable [CompleteSpace X] [NormedSpace ℝ F] [CompleteSpace F]

/-- Pointwise W2 convergence and a proved eventual common moment bound
permit integration of a jointly measurable, slice-continuous quadratic
observable over a finite parameter measure. -/
theorem tendsto_iterated_integral_of_wasserstein_two
    {T : Type*} [MeasurableSpace T] (η : Measure T) [IsFiniteMeasure η]
    (κs : ℕ → Kernel T X) (κ : Kernel T X)
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hκs2 : ∀ n t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κs n t) < ⊤)
    (hκ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κ t) < ⊤)
    (hconv : ∀ t, Tendsto
      (fun n => wasserstein 2 ⟨κs n t, inferInstance⟩ ⟨κ t, inferInstance⟩) atTop (𝓝 0))
    {φ : T × X → F} (hφm : StronglyMeasurable φ)
    (hφc : ∀ t, Continuous (fun x => φ (t, x)))
    {C : ℝ≥0} (hbound : ∀ t x, ‖φ (t, x)‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2))
    {M : ℝ≥0∞} (hMfin : M < ⊤)
    (hMs : ∀ᶠ n in atTop, ∀ᵐ t ∂η, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κs n t) ≤ M) :
    Tendsto (fun n => ∫ t, ∫ x, φ (t, x) ∂κs n t ∂η) atTop
      (𝓝 (∫ t, ∫ x, φ (t, x) ∂κ t ∂η)) := by
  let B : ℝ≥0∞ := (C : ℝ≥0∞) * (1 + M)
  have hBfin : B < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.mpr ⟨by norm_num, hMfin⟩)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : T => B.toReal)
  · exact Eventually.of_forall fun n =>
      (hφm.integral_kernel_prod_right' (κ := κs n)).aestronglyMeasurable
  · filter_upwards [hMs] with n hn
    filter_upwards [hn] with t ht
    have hnorm : ‖∫ x, φ (t, x) ∂κs n t‖ₑ ≤ B :=
      (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_eNorm_le_quadratic_moment ⟨κs n t, inferInstance⟩ (hbound t)).trans
          (mul_le_mul' le_rfl (add_le_add le_rfl ht)))
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hBfin.ne hnorm
  · exact integrable_const B.toReal
  · apply Eventually.of_forall
    intro t
    exact tendsto_integral_of_wasserstein_two
      (μs := fun n => ⟨κs n t, inferInstance⟩) (μ := ⟨κ t, inferInstance⟩)
      (hκs2 · t) (hκ2 t) (hconv t)
      (hφc t) (hbound t)

/-- The same convergence holds for actual full composition-product integrals.
Their integrability is established before the Fubini identifications. -/
theorem tendsto_compProd_integral_of_wasserstein_two
    {T : Type*} [MeasurableSpace T] (η : Measure T) [IsFiniteMeasure η]
    (κs : ℕ → Kernel T X) (κ : Kernel T X)
    [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hκs2 : ∀ n t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κs n t) < ⊤)
    (hκ2 : ∀ t, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κ t) < ⊤)
    (hconv : ∀ t, Tendsto
      (fun n => wasserstein 2 ⟨κs n t, inferInstance⟩ ⟨κ t, inferInstance⟩) atTop (𝓝 0))
    {φ : T × X → F} (hφm : StronglyMeasurable φ)
    (hφc : ∀ t, Continuous (fun x => φ (t, x)))
    {C : ℝ≥0} (hbound : ∀ t x, ‖φ (t, x)‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2))
    {M : ℝ≥0∞} (hMfin : M < ⊤)
    (hM : ∀ᵐ t ∂η, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κ t) ≤ M)
    (hMs : ∀ᶠ n in atTop, ∀ᵐ t ∂η, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂κs n t) ≤ M) :
    Integrable φ (η ⊗ₘ κ) ∧ (∀ᶠ n in atTop, Integrable φ (η ⊗ₘ κs n)) ∧
      Tendsto (fun n => ∫ p, φ p ∂η ⊗ₘ κs n) atTop (𝓝 (∫ p, φ p ∂η ⊗ₘ κ)) := by
  have hi := integrable_compProd_of_quadratic_moment_bound η κ hφm hbound hMfin hM
  have his : ∀ᶠ n in atTop, Integrable φ (η ⊗ₘ κs n) :=
    hMs.mono fun n hn => integrable_compProd_of_quadratic_moment_bound η (κs n)
      hφm hbound hMfin hn
  refine ⟨hi, his, ?_⟩
  rw [Measure.integral_compProd hi]
  exact (tendsto_iterated_integral_of_wasserstein_two η κs κ hκs2 hκ2 hconv
    hφm hφc hbound hMfin hMs).congr' (his.mono fun n hn =>
      (Measure.integral_compProd hn).symm)

end SpaceTimeHWI.Transport

end
