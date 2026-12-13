/-
Absolute continuity of an actual Banach-valued integral primitive.

This extension adapts the proof of the scalar primitive absolute-continuity
theorem in pinned Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean.
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
The adapted portion is released under Apache 2.0, as in Mathlib's LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Vector-valued integral primitives

This ordinary provider extends the pinned scalar primitive argument by the
Bochner norm-integral inequality. Integrability is proved data; no absolute
continuity or derivative conclusion is taken as an input.
-/

public section

open Filter Function MeasureTheory Set AbsolutelyContinuousOnInterval
open scoped Topology

namespace SpaceTimeHWI.Analysis

/-- An actual absolutely continuous Banach-valued curve with the stated
integrable almost-everywhere derivative satisfies the vector FTC. -/
theorem intervalIntegral_eq_sub_of_ac_ae_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z D : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hD : IntervalIntegrable D volume a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t) :
    (∫ t in a..b, D t) = Z b - Z a := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  rw [← ℓ.intervalIntegral_comp_comm hD, map_sub]
  have hscalar : AbsolutelyContinuousOnInterval (ℓ ∘ Z) a b :=
    ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval hZ
  have hderiv : deriv (ℓ ∘ Z) =ᵐ[volume.restrict (uIoc a b)] (fun t => ℓ (D t)) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hODE]
      with t ht
    exact (ℓ.hasFDerivAt.comp_hasDerivAt t ht).deriv
  exact (intervalIntegral.integral_congr_ae_restrict hderiv).symm.trans
    hscalar.integral_deriv_eq_sub

/-- An interval-integrable Banach-valued function has an absolutely continuous
integral primitive, with any base point in the closed unordered interval. -/
theorem absolutelyContinuousOnInterval_vectorPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b c : ℝ} (h : IntervalIntegrable f volume a b)
    (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, f v) a b := by
  let s := fun G : ℕ × (ℕ → ℝ × ℝ) =>
    ⋃ i ∈ Finset.range G.1, uIoc (G.2 i).1 (G.2 i).2
  have hz : Tendsto (fun i => ∫⁻ x : ℝ in s i, ‖f x‖ₑ ∂volume.restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero
      (ne_of_lt (intervalIntegrable_iff.mp h).hasFiniteIntegral)
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have hr := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hz
  refine squeeze_zero' ?_ ?_ hr
  · filter_upwards with p
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  · simp only [comp_apply, s]
    have hevent : ∀ᶠ G : ℕ × (ℕ → ℝ × ℝ) in
        totalLengthFilter ⊓ 𝓟 (disjWithin a b), G ∈ disjWithin a b :=
      eventually_inf_principal.mpr (by simp)
    filter_upwards [hevent] with p hp
    obtain ⟨hp₁, hp₂⟩ := mem_ofPred_eq ▸ hp
    rw [← integral_norm_eq_lintegral_eNorm (h.aestronglyMeasurable_restrict_uIoc.restrict),
      integral_biUnion_finset _ (by simp +contextual [uIoc]) hp₂]
    · refine Finset.sum_le_sum (fun i hi => ?_)
      rw [dist_eq_norm,
        intervalIntegral.integral_interval_sub_left
          (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc])
          (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc]),
        Measure.restrict_restrict_of_subset
          (uIoc_subset_of_mem_disjWithin hp (Finset.mem_range.mp hi)),
        intervalIntegral.integral_symm, norm_neg,
        intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      exact norm_integral_le_integral_norm _
    · intro i hi
      unfold IntegrableOn
      have hsub := uIoc_subset_of_mem_disjWithin hp (Finset.mem_range.mp hi)
      rw [Measure.restrict_restrict_of_subset hsub]
      exact IntegrableOn.mono_set h.def'.norm hsub |>.integrable

/-- A proved endpoint integral identity supplies both absolute continuity
and the actual almost-everywhere vector derivative. The identity is used
on the full closed interval, so both endpoints and a singleton are retained. -/
theorem ac_ae_hasDerivAt_of_intervalIntegral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z D : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hD : IntervalIntegrable D volume a b)
    (heq : ∀ t ∈ Icc a b, Z t - Z a = ∫ r in a..t, D r) :
    AbsolutelyContinuousOnInterval Z a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => Z a) a b :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hprim : AbsolutelyContinuousOnInterval (fun t => Z a + ∫ r in a..t, D r) a b := by
    simpa only [Pi.add_def] using hconst.add
      (absolutelyContinuousOnInterval_vectorPrimitive hD left_mem_uIcc)
  have hagree : EqOn (fun t => Z a + ∫ r in a..t, D r) Z (uIcc a b) := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp (heq t ht')).symm
  refine ⟨hprim.congr hagree, ?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hD.ae_hasDerivAt_integral] with t ht htd
  have htc : t ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self ht)
  have hp := (htd htc a left_mem_uIcc).const_add (Z a)
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (hagree (Icc_subset_uIcc (Ioo_subset_Icc_self hs))).symm

end SpaceTimeHWI.Analysis

end
