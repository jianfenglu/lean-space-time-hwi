/-
Quadratic-growth observables under genuine Wasserstein convergence.

The private varying-bound proof is adapted from the pinned Atlas file
MathlibExt/MeasureTheory/OptimalTransport/WassersteinConvergence.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
That source is licensed under the license preserved in vendor/atlas/LICENSE.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import MathlibExt.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrals with quadratic growth in W2

Finite second moments make continuous quadratic-growth observables genuinely
integrable. An actual Skorokhod representation and a varying integrable bound
then prove convergence of their integrals from W2 convergence. The varying
bound has convergent integrals because the second moments converge. No
unproved uniform integrability or observable-convergence premise is assumed.
The public convergence theorem uses a complete real normed value space.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.WassersteinWanted
open MathlibExt.Probability.SkorokhodRepresentationWanted

namespace SpaceTimeHWI.Transport

-- Adapted from the private varying-bound argument in the pinned Atlas
-- WassersteinConvergence module; no public version exists in the pinned imports.
private theorem lintegral_zero_of_varying_bound {α : Type*} [MeasurableSpace α]
    {Q : Measure α} {d b : ℕ → α → ℝ≥0∞} {a : α → ℝ≥0∞}
    (hd : ∀ n, Measurable (d n)) (hb : ∀ n, Measurable (b n)) (ha : Measurable a)
    (hle : ∀ n x, d n x ≤ b n x) (hfin : ∫⁻ x, a x ∂Q ≠ ∞)
    (hdlim : ∀ᵐ x ∂Q, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hblim : ∀ᵐ x ∂Q, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hbint : Tendsto (fun n => ∫⁻ x, b n x ∂Q) atTop (𝓝 (∫⁻ x, a x ∂Q))) :
    Tendsto (fun n => ∫⁻ x, d n x ∂Q) atTop (𝓝 0) := by
  let g (n : ℕ) (x : α) := min (a x) (b n x - d n x)
  have hg n : Measurable (g n) := ha.min ((hb n).sub (hd n))
  have hga n x : g n x ≤ a x := min_le_left _ _
  have hgint : Tendsto (fun n => ∫⁻ x, g n x ∂Q) atTop (𝓝 (∫⁻ x, a x ∂Q)) := by
    apply tendsto_lintegral_of_dominated_convergence a hg (fun n => ae_of_all _ (hga n)) hfin
    filter_upwards [hdlim, hblim] with x hx hy
    simpa [g] using (tendsto_const_nhds (x := a x)).min
      (ENNReal.Tendsto.sub hy hx (.inr ENNReal.zero_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => (∫⁻ x, b n x ∂Q) - ∫⁻ x, g n x ∂Q) atTop (𝓝 0) by
      simpa using ENNReal.Tendsto.sub hbint hgint (.inl hfin))
    (Eventually.of_forall fun _ => bot_le)
  refine Eventually.of_forall fun n => ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top hfin (lintegral_mono (hga n))) ?_
  rw [← lintegral_add_left (hg n)]
  exact lintegral_mono fun x => (add_le_add_left (min_le_right _ _) _).trans_eq
    (tsub_add_cancel_of_le (hle n x))

variable {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [NormedAddCommGroup F]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem eNorm_le_of_quadratic_growth {φ : X → F} {C : ℝ≥0}
    (hbound : ∀ x, ‖φ x‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2)) (x : X) :
    ‖φ x‖ₑ ≤ (C : ℝ≥0∞) * (1 + ‖x‖ₑ ^ (2 : ℝ)) := by
  have h := ENNReal.ofReal_le_ofReal (hbound x)
  simpa only [ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_coe_nnreal,
    ENNReal.rpow_two] using h

/-- A continuous observable with at most quadratic growth is integrable
under an actual probability law with finite second moment. -/
theorem integrable_of_quadratic_growth (μ : ProbabilityMeasure X)
    (hμ2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) < ⊤)
    {φ : X → F} (hφ : Continuous φ) {C : ℝ≥0}
    (hbound : ∀ x, ‖φ x‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2)) :
    Integrable φ (μ : Measure X) := by
  refine ⟨hφ.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (eNorm_le_of_quadratic_growth hbound))
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_add_left measurable_const, lintegral_const]
  simp only [measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨by norm_num, hμ2⟩)

variable [CompleteSpace X] [NormedSpace ℝ F]

/-- W2 convergence implies convergence of actual integrals of every
continuous observable with at most quadratic growth. -/
theorem tendsto_integral_of_wasserstein_two [CompleteSpace F]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs2 : ∀ n, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μs n : Measure X)) < ⊤)
    (hμ2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) < ⊤)
    (hμ : Tendsto (fun n => wasserstein 2 (μs n) μ) atTop (𝓝 0))
    {φ : X → F} (hφ : Continuous φ) {C : ℝ≥0}
    (hbound : ∀ x, ‖φ x‖ ≤ (C : ℝ) * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ x, φ x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, φ x ∂(μ : Measure X))) := by
  obtain ⟨hweak, hmoment⟩ :=
    (tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2) (0 : X) μs μ
      (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hμs2)
      (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hμ2)).1 hμ
  simp only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] at hmoment
  let Q := volume.restrict (Set.Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure Q := ⟨by simp [Q]⟩
  obtain ⟨Y, Z, hY, hZ, hlawY, hlawZ, hlim⟩ := skorokhod_representation μs μ hweak
  let m (x : X) := ‖x‖ₑ ^ (2 : ℝ)
  have hm : Measurable m := by fun_prop
  have hmc : Continuous m := by fun_prop
  let d (n : ℕ) (u : ℝ) := ‖φ (Y n u) - φ (Z u)‖ₑ
  let b (n : ℕ) (u : ℝ) := (C : ℝ≥0∞) * (2 + m (Y n u) + m (Z u))
  let a (u : ℝ) := (C : ℝ≥0∞) * (2 + m (Z u) + m (Z u))
  have hd (n : ℕ) : Measurable (d n) :=
    ((hφ.stronglyMeasurable.comp_measurable (hY n)).sub
      (hφ.stronglyMeasurable.comp_measurable hZ)).eNorm
  have hb (n : ℕ) : Measurable (b n) := by
    exact ((measurable_const.add (hm.comp (hY n))).add (hm.comp hZ)).const_mul _
  have ha : Measurable a :=
    ((measurable_const.add (hm.comp hZ)).add (hm.comp hZ)).const_mul _
  have hle (n : ℕ) (u : ℝ) : d n u ≤ b n u := by
    calc
      _ ≤ ‖φ (Y n u)‖ₑ + ‖φ (Z u)‖ₑ := eNorm_sub_le
      _ ≤ (C : ℝ≥0∞) * (1 + m (Y n u)) + (C : ℝ≥0∞) * (1 + m (Z u)) :=
        add_le_add (eNorm_le_of_quadratic_growth hbound _) (eNorm_le_of_quadratic_growth hbound _)
      _ = b n u := by dsimp only [b]; ring
  have intY (n : ℕ) : (∫⁻ u, m (Y n u) ∂Q) = ∫⁻ x, m x ∂(μs n : Measure X) := by
    rw [← hlawY n, lintegral_map hm (hY n)]
  have intZ : (∫⁻ u, m (Z u) ∂Q) = ∫⁻ x, m x ∂(μ : Measure X) := by
    rw [← hlawZ, lintegral_map hm hZ]
  have htwY (n : ℕ) : Measurable (fun u : ℝ => 2 + m (Y n u)) :=
    measurable_const.add (hm.comp (hY n))
  have htwZ : Measurable (fun u : ℝ => 2 + m (Z u)) :=
    measurable_const.add (hm.comp hZ)
  have intB (n : ℕ) : (∫⁻ u, b n u ∂Q) = (C : ℝ≥0∞) *
      (2 + (∫⁻ x, m x ∂(μs n : Measure X)) + ∫⁻ x, m x ∂(μ : Measure X)) := by
    dsimp only [b]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_add_left (htwY n),
      lintegral_add_left measurable_const, lintegral_const]
    simp only [measure_univ, mul_one, intY, intZ]
  have intA : (∫⁻ u, a u ∂Q) = (C : ℝ≥0∞) *
      (2 + (∫⁻ x, m x ∂(μ : Measure X)) + ∫⁻ x, m x ∂(μ : Measure X)) := by
    dsimp only [a]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_add_left htwZ,
      lintegral_add_left measurable_const, lintegral_const]
    simp only [measure_univ, mul_one, intZ]
  have hcost : Tendsto (fun n => ∫⁻ u, d n u ∂Q) atTop (𝓝 0) := by
    apply lintegral_zero_of_varying_bound hd hb ha hle
    · rw [intA]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by norm_num, hμ2.ne⟩, hμ2.ne⟩)
    · filter_upwards [hlim] with u hu
      have hφlim := hφ.continuousAt.tendsto.comp hu
      simpa only [Function.comp_def, d, sub_self, eNorm_zero] using
        (continuous_eNorm.tendsto (φ (Z u) - φ (Z u))).comp
          (hφlim.sub tendsto_const_nhds)
    · filter_upwards [hlim] with u hu
      have hy := hmc.continuousAt.tendsto.comp hu
      exact ENNReal.Tendsto.const_mul
        ((tendsto_const_nhds.add hy).add tendsto_const_nhds) (.inr ENNReal.coe_ne_top)
    · simp only [intB, intA]
      exact ENNReal.Tendsto.const_mul
        ((tendsto_const_nhds.add hmoment).add tendsto_const_nhds) (.inr ENNReal.coe_ne_top)
  have hFi (n : ℕ) : Integrable (fun u => φ (Y n u)) Q := by
    have hi := integrable_of_quadratic_growth (μs n) (hμs2 n) hφ hbound
    rw [← hlawY n] at hi
    exact (integrable_map_measure hφ.aestronglyMeasurable (hY n).aemeasurable).1 hi
  have hconv := tendsto_integral_of_L1 (fun u => φ (Z u))
    (hφ.stronglyMeasurable.comp_measurable hZ).aestronglyMeasurable
    (Eventually.of_forall hFi) hcost
  have eqY (n : ℕ) : (∫ u, φ (Y n u) ∂Q) = ∫ x, φ x ∂(μs n : Measure X) := by
    rw [← hlawY n, integral_map (hY n).aemeasurable hφ.aestronglyMeasurable]
  have eqZ : (∫ u, φ (Z u) ∂Q) = ∫ x, φ x ∂(μ : Measure X) := by
    rw [← hlawZ, integral_map hZ.aemeasurable hφ.aestronglyMeasurable]
  simpa only [eqY, eqZ] using hconv

end SpaceTimeHWI.Transport

end
