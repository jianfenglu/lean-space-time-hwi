module

public import SpaceTimeHWI.Probability.EntropyTruncation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite entropy and absolute continuity from actual truncation identities

These are ordinary providers for the final limit in Proposition A.1 of
arXiv:2611.04831v2. They retain vacuum and extended entropy. The kinetic
truncated identities remain a separate obligation and are not asserted here.
-/

public section

set_option autoImplicit false

open MeasureTheory InformationTheory Filter Set
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal Topology ContDiff

namespace SpaceTimeHWI.Probability

/-- L1 convergence on a full finite time interval gives convergence of the
actual signed rate primitives at every closed-interval endpoint. -/
theorem tendsto_intervalIntegral_of_integral_norm_sub_tendsto_zero
    {T : ℝ} (hT : 0 ≤ T) {R : ℝ → ℝ} {Rn : ℕ → ℝ → ℝ}
    (hRn : ∀ n, IntervalIntegrable (Rn n) volume 0 T)
    (hR : IntervalIntegrable R volume 0 T)
    (hlim : Tendsto (fun n => ∫ t in Ioo 0 T, ‖Rn n t - R t‖) atTop (𝓝 0))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ u in 0..t, Rn n u) atTop (𝓝 (∫ u in 0..t, R u)) := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht)
  have hRt := hR.mono_set hsub
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  have hRnt := (hRn n).mono_set hsub
  rw [← intervalIntegral.integral_sub hRnt hRt]
  calc
    ‖∫ u in 0..t, Rn n u - R u‖ ≤ ∫ u in 0..t, ‖Rn n u - R u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ = ∫ u in Ioo 0 t, ‖Rn n u - R u‖ := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ u in Ioo 0 T, ‖Rn n u - R u‖ := by
      exact integral_mono_measure
        (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right ht.2))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp ((hRn n).sub hR)).norm

/-- Actual truncated entropy identities and genuine L1 convergence of their
rates prove all-time finite entropy and the absolutely continuous full chain.
Only the initial entropy is assumed finite. This ordinary limit theorem does
not assert the kinetic truncated identities supplied as explicit inputs. -/
theorem finite_entropy_and_absolute_continuity_of_truncated_chain
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) (g : ℝ → X → ℝ)
    (hg0 : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, 0 ≤ g t x)
    (hmass : ∀ t ∈ Icc 0 T, (∫ x, g t x ∂μ) = 1)
    (hinit : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g 0 x))) μ < ⊤)
    {R : ℝ → ℝ} {Rn : ℕ → ℝ → ℝ}
    (hRn : ∀ n, IntervalIntegrable (Rn n) volume 0 T)
    (hR : IntervalIntegrable R volume 0 T)
    (hlim : Tendsto (fun n => ∫ t in Ioo 0 T, ‖Rn n t - R t‖) atTop (𝓝 0))
    (hchain : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (∫ x, entropyTruncation n (g t x) ∂μ) -
        (∫ x, entropyTruncation n (g 0 x) ∂μ) = ∫ u in 0..t, Rn n u) :
    let H : ℝ → ℝ := fun t =>
      (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g t x))) μ).toReal
    (∀ t ∈ Icc 0 T,
      klDiv (μ.withDensity (fun x => ENNReal.ofReal (g t x))) μ < ⊤ ∧
      Integrable (fun x => g t x * Real.log (g t x)) μ) ∧
      AbsolutelyContinuousOnInterval H 0 T ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, H t - H s = ∫ u in s..t, R u := by
  intro H
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have htrace0 := tendsto_integral_entropyTruncation_of_klDiv_ne_top
    (hg0 0 h0) (hmass 0 h0) hinit.ne
  have htrace (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => ∫ x, entropyTruncation n (g t x) ∂μ) atTop
        (𝓝 (H 0 + ∫ u in 0..t, R u)) := by
    have hrate := tendsto_intervalIntegral_of_integral_norm_sub_tendsto_zero hT hRn hR hlim t ht
    apply (htrace0.add hrate).congr'
    exact Eventually.of_forall fun n => by
      have hh := hchain n t ht
      dsimp only [H]
      linarith
  have hfinite (t : ℝ) (ht : t ∈ Icc 0 T) :
      klDiv (μ.withDensity (fun x => ENNReal.ofReal (g t x))) μ < ⊤ := by
    have ha := tendsto_ofReal_integral_entropyTruncation (hg0 t ht) (hmass t ht)
    have hb := (ENNReal.continuous_ofReal.tendsto _).comp (htrace t ht)
    have heq := tendsto_nhds_unique ha hb
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hrep (t : ℝ) (ht : t ∈ Icc 0 T) : H t = H 0 + ∫ u in 0..t, R u := by
    exact tendsto_nhds_unique
      (tendsto_integral_entropyTruncation_of_klDiv_ne_top
        (hg0 t ht) (hmass t ht) (hfinite t ht).ne) (htrace t ht)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hfinite t ht, ?_⟩
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable
      (integrable_of_integral_eq_one (hmass t ht)).aemeasurable
      (hg0 t ht) (hmass t ht)).mp (hfinite t ht).ne
  · have hp := hR.absolutelyContinuousOnInterval_intervalIntegral
      (show (0 : ℝ) ∈ uIcc 0 T by simp)
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => H 0) 0 T :=
      (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ => H 0) (uIcc 0 T)).absolutelyContinuousOnInterval
    apply (hc.add hp).congr
    intro t ht
    exact (hrep t (by simpa only [uIcc_of_le hT] using ht)).symm
  · intro s hs t ht
    have hRt := hR.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht))
    have hRs := hR.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using hs))
    calc
      H t - H s = (∫ u in 0..t, R u) - ∫ u in 0..s, R u := by
        rw [hrep t ht, hrep s hs]
        ring
      _ = ∫ u in s..t, R u := intervalIntegral.integral_interval_sub_left hRt hRs

end SpaceTimeHWI.Probability
