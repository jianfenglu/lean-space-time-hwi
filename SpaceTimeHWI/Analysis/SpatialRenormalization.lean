/-
Spatially integrated renormalization from genuine weak time derivatives.
-/
module

public import SpaceTimeHWI.Analysis.WeakDerivativeChain
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-!
# Integrating the weak time chain rule

For a finite spatial measure, genuine slice weak derivatives and continuity
of the prescribed slice representatives imply a spatially integrated
renormalized endpoint identity. The derivative representative is integrable
in spacetime, the scalar renormalization has bounded derivative, and the
fixed spatial multiplier is bounded and measurable.

The proof derives integrability of every trace and of the actual chain
integrand. It first uses the proved scalar weak time chain rule, then actual
Fubini. The integrated observable's absolute continuity is also a conclusion.

This is an intermediate analytic provider for Li--Lu, arXiv:2611.04831v2,
Lemma A.4. A compactly restricted spatial measure gives the source's local
setting. The module does not assume a renormalized identity, but it also does
not claim that a weak kinetic PDE has already supplied these slice weak
derivatives and continuous traces.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Distributions NNReal

namespace SpaceTimeHWI.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A scalar C1 map with bounded derivative sends actual L1 functions to
actual L1 functions over a finite measure, including a nonzero value at zero. -/
theorem integrable_comp_of_bounded_deriv [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) {C : ℝ≥0}
    (hC : ∀ r, ‖deriv β r‖₊ ≤ C) :
    Integrable (fun x => β (f x)) μ := by
  have hLip : LipschitzWith C β :=
    lipschitzWith_of_nnNorm_deriv_le (hβ.differentiable (by decide)) hC
  have hb (x : X) : ‖β (f x)‖ ≤ (C : ℝ) * ‖f x‖ + ‖β 0‖ := by
    calc
      ‖β (f x)‖ ≤ ‖β (f x) - β 0‖ + ‖β 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (C : ℝ) * ‖f x‖ + ‖β 0‖ := by
        gcongr
        simpa only [sub_zero] using hLip.norm_sub_le (f x) 0
  exact ((hf.norm.const_mul (C : ℝ)).add (integrable_const ‖β 0‖)).mono'
    (hβ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall hb)

/-- Genuine slice weak derivatives give the local spatially integrated
renormalized chain formula at every pair of times. Actual trace and product
integrability, as well as absolute continuity of the spatial observable,
are derived. -/
theorem spatial_renormalized_integral_eq_sub_of_weak_deriv [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ × X → ℝ}
    (hFm : AEStronglyMeasurable F ((volume.restrict (Ioo a b)).prod μ))
    (hFt : ∀ t ∈ Icc a b, Integrable (fun x => F (t, x)) μ)
    (hG : Integrable G ((volume.restrict (Ioo a b)).prod μ))
    (hFc : ∀ᵐ x ∂μ, ContinuousOn (fun t => F (t, x)) (Icc a b))
    (hweak : ∀ᵐ x ∂μ, ∀ η : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, deriv η t * F (t, x)) =
        -(∫ t in Ioo a b, η t * G (t, x)))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) {C : ℝ≥0}
    (hC : ∀ r, ‖deriv β r‖₊ ≤ C)
    {ψ : X → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ x, ‖ψ x‖ ≤ M) :
    Integrable (fun z => ψ z.2 * deriv β (F z) * G z)
      ((volume.restrict (Ioo a b)).prod μ) ∧
      (∀ t ∈ Icc a b, Integrable (fun x => ψ x * β (F (t, x))) μ) ∧
      AbsolutelyContinuousOnInterval (fun t => ∫ x, ψ x * β (F (t, x)) ∂μ) a b ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        (∫ x, ψ x * β (F (t, x)) ∂μ) - (∫ x, ψ x * β (F (s, x)) ∂μ) =
          ∫ r in s..t, ∫ x, ψ x * deriv β (F (r, x)) * G (r, x) ∂μ := by
  have hd : AEStronglyMeasurable (fun z => deriv β (F z))
      ((volume.restrict (Ioo a b)).prod μ) :=
    (hβ.continuous_deriv (by decide)).comp_aestronglyMeasurable hFm
  have hdG : Integrable (fun z => deriv β (F z) * G z)
      ((volume.restrict (Ioo a b)).prod μ) :=
    hG.bdd_mul hd (Eventually.of_forall (fun z => by exact_mod_cast hC (F z)))
  have hint : Integrable (fun z => ψ z.2 * deriv β (F z) * G z)
      ((volume.restrict (Ioo a b)).prod μ) := by
    simpa only [mul_assoc, Function.comp_def] using
      hdG.bdd_mul (hψ.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall (fun z => hM z.2))
  have htrace (t : ℝ) (ht : t ∈ Icc a b) :
      Integrable (fun x => ψ x * β (F (t, x))) μ :=
    (integrable_comp_of_bounded_deriv (hFt t ht) hβ hC).bdd_mul
      hψ.aestronglyMeasurable (Eventually.of_forall hM)
  have hidentity (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, ψ x * β (F (t, x)) ∂μ) - (∫ x, ψ x * β (F (s, x)) ∂μ) =
        ∫ r in s..t, ∫ x, ψ x * deriv β (F (r, x)) * G (r, x) ∂μ := by
    have hslice : ∀ᵐ x ∂μ,
        ψ x * β (F (t, x)) - ψ x * β (F (s, x)) =
          ∫ r in s..t, ψ x * deriv β (F (r, x)) * G (r, x) := by
      filter_upwards [hFc, hweak, hG.prod_left_ae] with x hxc hxw hxG
      have hchain := renormalized_integral_eq_sub_of_weak_deriv hab hxc hxG hxw hβ
      rw [← mul_sub, hchain.2.2 s hs t ht, ← intervalIntegral.integral_const_mul]
      simp only [mul_assoc]
    have hsub : uIoc s t ⊆ Icc a b := by
      intro r hr
      have hu := (uIcc_subset_uIcc
        (show s ∈ uIcc a b by simpa only [uIcc_of_le hab] using hs)
        (show t ∈ uIcc a b by simpa only [uIcc_of_le hab] using ht))
          (uIoc_subset_uIcc hr)
      simpa only [uIcc_of_le hab] using hu
    have hint' : Integrable (fun z => ψ z.2 * deriv β (F z) * G z)
        ((volume.restrict (uIoc s t)).prod μ) := by
      apply hint.mono_measure
      rw [restrict_Ioo_eq_restrict_Icc]
      exact Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
    calc
      (∫ x, ψ x * β (F (t, x)) ∂μ) - (∫ x, ψ x * β (F (s, x)) ∂μ) =
          ∫ x, ψ x * β (F (t, x)) - ψ x * β (F (s, x)) ∂μ :=
        (integral_sub (htrace t ht) (htrace s hs)).symm
      _ = ∫ x, (∫ r in s..t, ψ x * deriv β (F (r, x)) * G (r, x)) ∂μ :=
        integral_congr_ae hslice
      _ = ∫ r in s..t, ∫ x, ψ x * deriv β (F (r, x)) * G (r, x) ∂μ :=
        (intervalIntegral_integral_swap hint').symm
  let J (t : ℝ) := ∫ x, ψ x * deriv β (F (t, x)) * G (t, x) ∂μ
  let H (t : ℝ) := ∫ x, ψ x * β (F (t, x)) ∂μ
  have hJi : IntervalIntegrable J volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hint.integral_prod_left
  have hPac : AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, J r) a b :=
    hJi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => H a) a b :=
    (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ => H a) (uIcc a b)).absolutelyContinuousOnInterval
  have hHac : AbsolutelyContinuousOnInterval H a b := by
    apply (hPac.add hconst).congr
    intro t ht
    have he := hidentity a ⟨le_rfl, hab⟩ t (by simpa only [uIcc_of_le hab] using ht)
    change H t - H a = ∫ r in a..t, J r at he
    change (∫ r in a..t, J r) + H a = H t
    linarith
  exact ⟨hint, htrace, hHac, hidentity⟩

end SpaceTimeHWI.Analysis

end
