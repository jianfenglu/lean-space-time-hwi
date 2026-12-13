/-
Extended quadratic action and actual normalized vector fields.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import SpaceTimeHWI.Analysis.SquareRoot
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Quadratic action and normalized fields

The density carrier in the pointwise action is `ℝ≥0`. Its extended quotient
has value zero when both density and field vanish, and infinity when only
the density vanishes. No negative density is silently discarded in this
definition. The normalized field is the literal inverse-square-root scalar
multiple, and finite integrated action proves its genuine L2 membership.

These are ordinary analytic tools for the weighted-field argument of
Lemma A.2 of Li--Lu, arXiv:2611.04831v2. They do not assert convergence or
replace the source's distributional hypotheses.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace SpaceTimeHWI.Analysis

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal extended quadratic action for a nonnegative density value. -/
@[expose] noncomputable def quadraticAction (r : ℝ≥0) (B : E) : ℝ≥0∞ :=
  (‖B‖₊ : ℝ≥0∞) ^ 2 / (r : ℝ≥0∞)

/-- Nonzero field at zero density has infinite action, exactly. -/
theorem quadraticAction_eq_top_iff {r : ℝ≥0} {B : E} :
    quadraticAction r B = ∞ ↔ r = 0 ∧ B ≠ 0 := by
  simp [quadraticAction, ENNReal.div_eq_top, and_comm]

/-- Finite pointwise action enforces the zero-density convention. -/
theorem zero_of_quadraticAction_ne_top {r : ℝ≥0} {B : E}
    (h : quadraticAction r B ≠ ∞) (hr : r = 0) : B = 0 := by
  by_contra hB
  exact h (quadraticAction_eq_top_iff.mpr ⟨hr, hB⟩)

/-- A zero field has zero action, including at zero density. -/
theorem quadraticAction_zero (r : ℝ≥0) : quadraticAction r (0 : E) = 0 := by
  simp only [quadraticAction, nnNorm_zero, ENNReal.coe_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.zero_div]

private theorem ofReal_norm_sq (B : E) :
    ENNReal.ofReal (‖B‖ ^ 2) = (‖B‖₊ : ℝ≥0∞) ^ 2 := by
  change ENNReal.ofReal ((‖B‖₊ : ℝ) ^ 2) = _
  rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]

section NormalizedFields

variable [NormedSpace ℝ E]

/-- The real square norm of the literal quotient, including its zero-density value. -/
theorem norm_sq_inv_sqrt_smul (r : ℝ≥0) (B : E) :
    ‖(Real.sqrt (r : ℝ))⁻¹ • B‖ ^ 2 = ‖B‖ ^ 2 / (r : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt r.coe_nonneg, div_eq_mul_inv, mul_comm]

/-- The normalized quotient is zero on the zero-density set without a field premise. -/
theorem inv_sqrt_zero_smul (B : E) : (Real.sqrt (0 : ℝ))⁻¹ • B = 0 := by
  rw [Real.sqrt_zero, inv_zero, zero_smul]

/-- The squared quotient norm never exceeds the extended action. -/
theorem ofReal_norm_sq_inv_sqrt_smul_le (r : ℝ≥0) (B : E) :
    ENNReal.ofReal (‖(Real.sqrt (r : ℝ))⁻¹ • B‖ ^ 2) ≤ quadraticAction r B := by
  rw [norm_sq_inv_sqrt_smul, quadraticAction, ← ofReal_norm_sq]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_div_le (x := ‖B‖ ^ 2) r.coe_nonneg)

/-- Under the zero-density convention, the extended action equals the squared
norm of the actual normalized field. -/
theorem ofReal_norm_sq_inv_sqrt_smul_eq {r : ℝ≥0} {B : E}
    (hzero : r = 0 → B = 0) :
    ENNReal.ofReal (‖(Real.sqrt (r : ℝ))⁻¹ • B‖ ^ 2) = quadraticAction r B := by
  by_cases hr : r = 0
  · rw [hzero hr, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, quadraticAction_zero]
  · rw [norm_sq_inv_sqrt_smul, quadraticAction, ← ofReal_norm_sq,
      ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)),
      ENNReal.ofReal_coe_nnreal]

/-- Multiplication by the square root recovers the field when its zero-density
value is zero. -/
theorem sqrt_smul_inv_sqrt_smul {r : ℝ≥0} {B : E} (hzero : r = 0 → B = 0) :
    Real.sqrt (r : ℝ) • ((Real.sqrt (r : ℝ))⁻¹ • B) = B := by
  by_cases hr : r = 0
  · rw [hzero hr, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))).ne', one_smul]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {r : α → ℝ≥0} {B : α → E}

omit [NormedSpace ℝ E] in
/-- The actual extended action is almost everywhere measurable. -/
theorem aemeasurable_quadraticAction (hr : AEMeasurable r μ)
    (hB : AEStronglyMeasurable B μ) :
    AEMeasurable (fun x => quadraticAction (r x) (B x)) μ :=
  (hB.nnNorm.aemeasurable.coe_nnreal_ennreal.pow_const 2).div hr.coe_nnreal_ennreal

/-- The literal inverse-square-root quotient is a.e. strongly measurable. -/
theorem aestronglyMeasurable_inv_sqrt_smul (hr : AEMeasurable r μ)
    (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x => (Real.sqrt (r x : ℝ))⁻¹ • B x) μ :=
  hr.coe_nnreal_real.sqrt.inv.aestronglyMeasurable.smul hB

omit [NormedSpace ℝ E] in
/-- Finite integrated action forces the field to vanish a.e. on the zero-density set. -/
theorem ae_zero_of_lintegral_quadraticAction_ne_top (hr : AEMeasurable r μ)
    (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (r x) (B x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, r x = 0 → B x = 0 := by
  filter_upwards [ae_lt_top' (aemeasurable_quadraticAction hr hB) hfinite] with x hx
  exact zero_of_quadraticAction_ne_top hx.ne

/-- Finite action gives the actual a.e. product identity needed for distributional testing. -/
theorem ae_sqrt_smul_inv_sqrt_smul_of_lintegral_ne_top (hr : AEMeasurable r μ)
    (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (r x) (B x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Real.sqrt (r x : ℝ) • ((Real.sqrt (r x : ℝ))⁻¹ • B x) = B x :=
  (ae_zero_of_lintegral_quadraticAction_ne_top hr hB hfinite).mono
    fun _ hx => sqrt_smul_inv_sqrt_smul hx

/-- The action integral is exactly the squared quotient norm integral when
the field obeys the zero-density convention, even if the integrals are infinite. -/
theorem lintegral_quadraticAction_eq_lintegral_norm_sq
    (hzero : ∀ᵐ x ∂μ, r x = 0 → B x = 0) :
    (∫⁻ x, quadraticAction (r x) (B x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖(Real.sqrt (r x : ℝ))⁻¹ • B x‖ ^ 2) ∂μ := by
  exact lintegral_congr_ae (hzero.mono fun _ hx => (ofReal_norm_sq_inv_sqrt_smul_eq hx).symm)

/-- Finite integrated action proves L2 membership of the literal normalized field. -/
theorem memLp_inv_sqrt_smul_of_lintegral_quadraticAction_ne_top
    (hr : AEMeasurable r μ) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (r x) (B x) ∂μ) ≠ ∞) :
    MemLp (fun x => (Real.sqrt (r x : ℝ))⁻¹ • B x) 2 μ := by
  have hq := aestronglyMeasurable_inv_sqrt_smul hr hB
  apply (memLp_two_iff_integrable_sq_norm hq).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hq.norm.pow 2)
    (Eventually.of_forall fun x => sq_nonneg ‖(Real.sqrt (r x : ℝ))⁻¹ • B x‖)).mp
  exact ne_top_of_le_ne_top hfinite (lintegral_mono fun x =>
    ofReal_norm_sq_inv_sqrt_smul_le (r x) (B x))

/-- Finite action is equivalent to genuine L2 membership together with the
zero-density convention. In particular, a zero quotient cannot hide a nonzero
field at zero density. -/
theorem lintegral_quadraticAction_ne_top_iff (hr : AEMeasurable r μ)
    (hB : AEStronglyMeasurable B μ) :
    (∫⁻ x, quadraticAction (r x) (B x) ∂μ) ≠ ∞ ↔
      (∀ᵐ x ∂μ, r x = 0 → B x = 0) ∧
        MemLp (fun x => (Real.sqrt (r x : ℝ))⁻¹ • B x) 2 μ := by
  constructor
  · intro hfinite
    exact ⟨ae_zero_of_lintegral_quadraticAction_ne_top hr hB hfinite,
      memLp_inv_sqrt_smul_of_lintegral_quadraticAction_ne_top hr hB hfinite⟩
  · rintro ⟨hzero, hq⟩
    rw [lintegral_quadraticAction_eq_lintegral_norm_sq hzero]
    exact (lintegral_ofReal_ne_top_iff_integrable (hq.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun x => sq_nonneg ‖(Real.sqrt (r x : ℝ))⁻¹ • B x‖)).mpr
      ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq)

section RealDensity

variable {s : α → ℝ}

/-- A real a.e.-nonnegative density agrees with its nonnegative representative
in the literal normalized quotient. -/
theorem ae_inv_sqrt_toNNReal_smul (hn : ∀ᵐ x ∂μ, 0 ≤ s x) :
    (fun x => (Real.sqrt ((s x).toNNReal : ℝ))⁻¹ • B x) =ᵐ[μ]
      fun x => (Real.sqrt (s x))⁻¹ • B x := by
  filter_upwards [hn] with x hx
  rw [Real.coe_toNNReal _ hx]

/-- The source's zero-density convention suffices for the actual product
identity, without requiring finite total action. -/
theorem ae_sqrt_smul_inv_sqrt_smul_of_zero (hn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hzero : ∀ᵐ x ∂μ, s x = 0 → B x = 0) :
    ∀ᵐ x ∂μ, Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B x) = B x := by
  filter_upwards [hn, hzero] with x hx hBzero
  by_cases hs : s x = 0
  · rw [hBzero hs, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀
      (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm hs))).ne', one_smul]

omit [NormedSpace ℝ E] in
/-- The zero-density consequence for a real density retains its explicit
a.e. nonnegativity hypothesis. -/
theorem ae_zero_of_real_action_ne_top (hs : AEMeasurable s μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ s x) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, s x = 0 → B x = 0 := by
  filter_upwards [ae_zero_of_lintegral_quadraticAction_ne_top hs.real_toNNReal hB hfinite, hn]
    with x hx hnonneg
  intro hzero
  apply hx
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ hnonneg, hzero, NNReal.coe_zero]

/-- Finite action gives L2 membership of the source's real-density quotient;
nonnegativity is required a.e. before changing the density carrier. -/
theorem memLp_inv_sqrt_smul_of_real_action (hs : AEMeasurable s μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ s x) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≠ ∞) :
    MemLp (fun x => (Real.sqrt (s x))⁻¹ • B x) 2 μ :=
  (memLp_congr_ae (ae_inv_sqrt_toNNReal_smul hn)).mp
    (memLp_inv_sqrt_smul_of_lintegral_quadraticAction_ne_top hs.real_toNNReal hB hfinite)

/-- Finite action gives the actual product identity for the source's real density. -/
theorem ae_sqrt_smul_inv_sqrt_smul_of_real_action (hs : AEMeasurable s μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ s x) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B x) = B x := by
  filter_upwards [ae_sqrt_smul_inv_sqrt_smul_of_lintegral_ne_top
    hs.real_toNNReal hB hfinite, hn] with x hx hnonneg
  simpa only [Real.coe_toNNReal _ hnonneg] using hx

/-- An integrable nonnegative density and finite action make the field itself
integrable. This is a consequence of the two L2 factors, not an extra premise. -/
theorem integrable_field_of_real_action (hs : Integrable s μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ s x) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≠ ∞) :
    Integrable B μ := by
  have hq := memLp_inv_sqrt_smul_of_real_action hs.aestronglyMeasurable.aemeasurable hn hB hfinite
  have hp : Integrable (fun x => Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B x)) μ :=
    memLp_one_iff_integrable.mp ((memLp_sqrt_of_integrable hs hn).smul hq)
  exact hp.congr (ae_sqrt_smul_inv_sqrt_smul_of_real_action
    hs.aestronglyMeasurable.aemeasurable hn hB hfinite)

/-- The extended action and squared quotient integral agree for real a.e.
nonnegative densities obeying the source's zero-density convention. This
identity retains infinite total action. -/
theorem lintegral_real_action_eq_lintegral_norm_sq (hn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hzero : ∀ᵐ x ∂μ, s x = 0 → B x = 0) :
    (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖(Real.sqrt (s x))⁻¹ • B x‖ ^ 2) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hn, hzero] with x hx hBzero
  have hzero' : (s x).toNNReal = 0 → B x = 0 := by
    intro h
    apply hBzero
    have hc := congrArg (fun y : ℝ≥0 => (y : ℝ)) h
    simpa only [Real.coe_toNNReal _ hx, NNReal.coe_zero] using hc
  simpa only [Real.coe_toNNReal _ hx] using (ofReal_norm_sq_inv_sqrt_smul_eq hzero').symm

end RealDensity

end NormalizedFields

section InnerProduct

variable [InnerProductSpace ℝ E]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The L2 squared norm of an actual vector-valued representative is its
integral squared norm. -/
theorem norm_toLp_sq_eq_integral_norm_sq {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq (hf.toLp f), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The actual normalized L2 norm is the real value of the action, with finite
action proved before any use of `toReal`. -/
theorem norm_toLp_inv_sqrt_smul_sq_eq_real_action {s : α → ℝ} {B : α → E}
    (hs : AEMeasurable s μ) (hn : ∀ᵐ x ∂μ, 0 ≤ s x) (hB : AEStronglyMeasurable B μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≠ ∞) :
    ‖(memLp_inv_sqrt_smul_of_real_action hs hn hB hfinite).toLp
      (fun x => (Real.sqrt (s x))⁻¹ • B x)‖ ^ 2 =
        (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ).toReal := by
  have hq := memLp_inv_sqrt_smul_of_real_action hs hn hB hfinite
  rw [norm_toLp_sq_eq_integral_norm_sq,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg ‖(Real.sqrt (s x))⁻¹ • B x‖)
      (hq.aestronglyMeasurable.norm.pow 2),
    ← lintegral_real_action_eq_lintegral_norm_sq hn
      (ae_zero_of_real_action_ne_top hs hn hB hfinite)]

end InnerProduct

end SpaceTimeHWI.Analysis

end
