/-
Square-root stability from L1 to L2.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Square-root stability

These ordinary analytic lemmas supply the implication from L1 convergence of
nonnegative densities to L2 convergence of their square roots used in the proof
of Lemma A.2 of Li--Lu, arXiv:2611.04831v2. The carriers are Mathlib's genuine
Lp spaces on an arbitrary measure. In particular, the measure can be Lebesgue
measure restricted to the source's open domain. Distributional identification
of the weighted vector fields and the rest of Lemma A.2 remain separate work.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

/-- The elementary square-root estimate underlying the L1-to-L2 implication. -/
theorem sq_sqrt_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hm := mul_nonneg (Real.sqrt_nonneg b)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hm]
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have hm := mul_nonneg (Real.sqrt_nonneg a)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hm]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An integrable nonnegative density has a square-integrable square root. -/
theorem memLp_sqrt_of_integrable {r : α → ℝ} (hr : Integrable r μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ r x) : MemLp (fun x => Real.sqrt (r x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hr.aestronglyMeasurable)).mpr
  exact hr.congr (hn.mono fun x hx => (Real.sq_sqrt hx).symm)

/-- The L2 squared norm is the actual integral of the square of a real
square-integrable representative. -/
theorem norm_toLp_sq_eq_integral_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq (hf.toLp f), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The integral form of the square-root estimate. Both squared differences
and absolute differences are integrable under the stated hypotheses. -/
theorem integral_sq_sqrt_sub_sqrt_le {r s : α → ℝ}
    (hr : Integrable r μ) (hs : Integrable s μ)
    (hrn : ∀ᵐ x ∂μ, 0 ≤ r x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x) :
    (∫ x, (Real.sqrt (r x) - Real.sqrt (s x)) ^ 2 ∂μ) ≤
      ∫ x, |r x - s x| ∂μ := by
  have hroot := (memLp_sqrt_of_integrable hr hrn).sub
    (memLp_sqrt_of_integrable hs hsn)
  apply integral_mono_ae hroot.integrable_sq (hr.sub hs).abs
  filter_upwards [hrn, hsn] with x hx hy
  exact sq_sqrt_sub_sqrt_le_abs_sub hx hy

/-- The square-root map sends nonnegative L1 densities into L2 with the
quantitative squared-norm bound needed for strong convergence. -/
theorem norm_sqrt_toLp_sub_sq_le {r s : α → ℝ}
    (hr : Integrable r μ) (hs : Integrable s μ)
    (hrn : ∀ᵐ x ∂μ, 0 ≤ r x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x) :
    ‖(memLp_sqrt_of_integrable hr hrn).toLp (fun x => Real.sqrt (r x)) -
        (memLp_sqrt_of_integrable hs hsn).toLp (fun x => Real.sqrt (s x))‖ ^ 2 ≤
      ‖hr.toL1 r - hs.toL1 s‖ := by
  rw [← MemLp.toLp_sub (memLp_sqrt_of_integrable hr hrn)
    (memLp_sqrt_of_integrable hs hsn), norm_toLp_sq_eq_integral_sq,
    ← Integrable.toL1_sub r s hr hs, L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact integral_sq_sqrt_sub_sqrt_le hr hs hrn hsn

/-- Strong L1 convergence of nonnegative densities implies strong L2
convergence of their square-root representatives, on any measure space. -/
theorem tendsto_sqrt_toLp_of_tendsto_toL1 {ι : Type*} {l : Filter ι}
    {r : ι → α → ℝ} {s : α → ℝ}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hrn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ r i x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (h : Tendsto (fun i => (hr i).toL1 (r i)) l (𝓝 (hs.toL1 s))) :
    Tendsto
      (fun i => (memLp_sqrt_of_integrable (hr i) (hrn i)).toLp
        (fun x => Real.sqrt (r i x))) l
      (𝓝 ((memLp_sqrt_of_integrable hs hsn).toLp (fun x => Real.sqrt (s x)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun i => Real.le_sqrt_of_sq_le (norm_sqrt_toLp_sub_sq_le (hr i) hs (hrn i) hsn)) ?_
  simpa only [Real.sqrt_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h).sqrt

end SpaceTimeHWI.Analysis

end
