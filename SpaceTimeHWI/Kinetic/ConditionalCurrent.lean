/-
Actual conditional currents under measurable pushforwards.
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Conditional currents from genuine disintegration

The current on a pushed probability curve is the conditional mean of the
pushed differential current. These providers construct that mean from the
actual finite input measure, prove measurability and integrability, preserve
bounded linear observables, and contract norm errors against bounded
measurable target fields. The unit time component is preserved almost
everywhere, including when the occupation measure is zero.

The comparator inequality uses a common target observable; it does not impose
a varying-measure comparison against an arbitrary extension off a singular
limiting support. No weak continuity equation is assumed or concluded here.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace SpaceTimeHWI.Kinetic

variable {X Y F H : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {η : Measure X} [IsFiniteMeasure η] {Φ : X → Y} {G : X → F}

/-- The actual conditional mean of a current under a measurable pushforward.
It uses a genuine Markov disintegration and is also defined for the zero measure. -/
@[expose] noncomputable def conditionalCurrent (η : Measure X) [IsFiniteMeasure η]
    (Φ : X → Y) (G : X → F) (y : Y) : F :=
  ∫ x, G x ∂condDistrib id Φ η y

omit [CompleteSpace F] in
/-- A globally strongly measurable input has a strongly measurable conditional current. -/
theorem stronglyMeasurable_conditionalCurrent (hG : StronglyMeasurable G) :
    StronglyMeasurable (conditionalCurrent η Φ G) := by
  exact (hG.comp_measurable measurable_snd).integral_condDistrib

omit [CompleteSpace F] in
/-- The conditional current is integrable under the actual pushed measure. -/
theorem integrable_conditionalCurrent (hΦ : AEMeasurable Φ η) (hG : Integrable G η) :
    Integrable (conditionalCurrent η Φ G) (η.map Φ) := by
  exact (hG.comp_snd_map_prodMk hΦ).integral_condDistrib_map hΦ aemeasurable_id

/-- Disintegration preserves pairing with every bounded strongly measurable
linear observable on the target. -/
theorem integral_conditionalCurrent_pairing (hΦ : AEMeasurable Φ η) (hG : Integrable G η)
    {A : Y → F →L[ℝ] H} (hA : StronglyMeasurable A) {C : ℝ}
    (hC : ∀ y, ‖A y‖ ≤ C) :
    (∫ y, A y (conditionalCurrent η Φ G y) ∂η.map Φ) =
      ∫ x, A (Φ x) (G x) ∂η := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  have hpair : Integrable (fun q : Y × X => A q.1 (G q.2))
      (η.map fun x => (Φ x, x)) :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] H)).integrable_of_bilin_of_bdd_left C
      (hA.comp_measurable measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => hC q.1) hi
  have hpair' : Integrable (fun q : Y × X => A q.1 (G q.2))
      ((η.map Φ) ⊗ₘ condDistrib id Φ η) := by
    rw [compProd_map_condDistrib hΦ aemeasurable_id]
    exact hpair
  calc
    _ = ∫ y, ∫ x, A y (G x) ∂condDistrib id Φ η y ∂η.map Φ := by
      apply integral_congr_ae
      filter_upwards [hi.condDistrib_ae_map hΦ aemeasurable_id] with y hy
      exact ((A y).integral_comp_comm hy).symm
    _ = ∫ q, A q.1 (G q.2) ∂((η.map Φ) ⊗ₘ condDistrib id Φ η) :=
      (Measure.integral_compProd hpair').symm
    _ = ∫ q, A q.1 (G q.2) ∂η.map (fun x => (Φ x, x)) := by
      rw [compProd_map_condDistrib hΦ aemeasurable_id]
      rfl
    _ = _ := integral_map (hΦ.prodMk aemeasurable_id) hpair.aestronglyMeasurable

omit [CompleteSpace F] in
/-- Conditional averaging contracts the genuine integrated current norm. -/
theorem integral_norm_conditionalCurrent_le (hΦ : AEMeasurable Φ η)
    (hG : Integrable G η) :
    (∫ y, ‖conditionalCurrent η Φ G y‖ ∂η.map Φ) ≤ ∫ x, ‖G x‖ ∂η := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  have hin : Integrable (fun y => ∫ x, ‖G x‖ ∂condDistrib id Φ η y) (η.map Φ) :=
    hi.integral_norm_condDistrib_map hΦ aemeasurable_id
  have hn : Integrable (fun q : Y × X => ‖G q.2‖)
      ((η.map Φ) ⊗ₘ condDistrib id Φ η) := by
    rw [compProd_map_condDistrib hΦ aemeasurable_id]
    exact hi.norm
  calc
    _ ≤ ∫ y, ∫ x, ‖G x‖ ∂condDistrib id Φ η y ∂η.map Φ :=
      integral_mono (integrable_conditionalCurrent hΦ hG).norm hin
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ q, ‖G q.2‖ ∂((η.map Φ) ⊗ₘ condDistrib id Φ η) :=
      (Measure.integral_compProd hn).symm
    _ = ∫ q, ‖G q.2‖ ∂η.map (fun x => (Φ x, x)) := by
      rw [compProd_map_condDistrib hΦ aemeasurable_id]
      rfl
    _ = _ := integral_map (hΦ.prodMk aemeasurable_id) hi.norm.aestronglyMeasurable


/-- Conditional averaging compares correctly against bounded measurable target
observables. This avoids comparing an arbitrary off-support extension of the
limiting drift against varying singular approximation measures. -/
theorem integral_conditionalCurrent_sub_le (hΦ : AEMeasurable Φ η)
    (hG : Integrable G η) {a : Y → F} (ha : StronglyMeasurable a) {C : ℝ}
    (hC : ∀ y, ‖a y‖ ≤ C) :
    (∫ y, ‖conditionalCurrent η Φ G y - a y‖ ∂η.map Φ) ≤
      ∫ x, ‖G x - a (Φ x)‖ ∂η := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  have hai : Integrable (fun q : Y × X => a q.1) (η.map fun x => (Φ x, x)) :=
    (integrable_const C).mono' (ha.comp_measurable measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => hC q.1)
  have hat : Integrable a (η.map Φ) :=
    (integrable_const C).mono' ha.aestronglyMeasurable (Eventually.of_forall hC)
  have hin := (hi.sub hai).integral_norm_condDistrib_map hΦ aemeasurable_id
  have hni : Integrable (fun q : Y × X => ‖G q.2 - a q.1‖)
      ((η.map Φ) ⊗ₘ condDistrib id Φ η) := by
    rw [compProd_map_condDistrib hΦ aemeasurable_id]
    exact (hi.sub hai).norm
  calc
    _ ≤ ∫ y, ∫ x, ‖G x - a y‖ ∂condDistrib id Φ η y ∂η.map Φ := by
      apply integral_mono_ae ((integrable_conditionalCurrent hΦ hG).sub hat).norm hin
      filter_upwards [hi.condDistrib_ae_map hΦ aemeasurable_id] with y hy
      have heq : (∫ x, G x - a y ∂condDistrib id Φ η y) =
          conditionalCurrent η Φ G y - a y := by
        rw [integral_sub hy (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul, conditionalCurrent]
      change ‖conditionalCurrent η Φ G y - a y‖ ≤
        ∫ x, ‖G x - a y‖ ∂condDistrib id Φ η y
      rw [← heq]
      exact norm_integral_le_integral_norm _
    _ = ∫ q, ‖G q.2 - a q.1‖ ∂((η.map Φ) ⊗ₘ condDistrib id Φ η) :=
      (Measure.integral_compProd hni).symm
    _ = ∫ q, ‖G q.2 - a q.1‖ ∂η.map (fun x => (Φ x, x)) := by
      rw [compProd_map_condDistrib hΦ aemeasurable_id]
      rfl
    _ = _ := integral_map (hΦ.prodMk aemeasurable_id) (hi.sub hai).norm.aestronglyMeasurable


/-- The unit time component is preserved almost everywhere under the actual
pushed measure, even when the input occupation measure is zero. -/
theorem ae_conditionalCurrent_unit_prod (hΦ : AEMeasurable Φ η)
    (hG : Integrable G η) :
    conditionalCurrent η Φ (fun x => ((1 : ℝ), G x)) =ᵐ[η.map Φ]
      fun y => ((1 : ℝ), conditionalCurrent η Φ G y) := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  filter_upwards [hi.condDistrib_ae_map hΦ aemeasurable_id] with y hy
  change (∫ x, ((1 : ℝ), G x) ∂condDistrib id Φ η y) =
    (1, ∫ x, G x ∂condDistrib id Φ η y)
  rw [integral_pair (integrable_const _) hy]
  simp only [integral_const, probReal_univ, one_smul]


/-- Conditional averaging also contracts the integrated norm of every bounded
linear target observable. The observable may vary with the pushed point. -/
theorem integral_norm_conditionalCurrent_pairing_le
    (hΦ : AEMeasurable Φ η) (hG : Integrable G η)
    {A : Y → F →L[ℝ] H} (hA : StronglyMeasurable A) {C : ℝ}
    (hC : ∀ y, ‖A y‖ ≤ C) :
    (∫ y, ‖A y (conditionalCurrent η Φ G y)‖ ∂η.map Φ) ≤
      ∫ x, ‖A (Φ x) (G x)‖ ∂η := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  have hpair : Integrable (fun q : Y × X => A q.1 (G q.2))
      (η.map fun x => (Φ x, x)) :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] H)).integrable_of_bilin_of_bdd_left C
      (hA.comp_measurable measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => hC q.1) hi
  have hout : Integrable (fun y => A y (conditionalCurrent η Φ G y)) (η.map Φ) :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] H)).integrable_of_bilin_of_bdd_left C
      hA.aestronglyMeasurable (Eventually.of_forall hC)
      (integrable_conditionalCurrent hΦ hG)
  have hin := hpair.integral_norm_condDistrib_map hΦ aemeasurable_id
  have hn : Integrable (fun q : Y × X => ‖A q.1 (G q.2)‖)
      ((η.map Φ) ⊗ₘ condDistrib id Φ η) := by
    rw [compProd_map_condDistrib hΦ aemeasurable_id]
    exact hpair.norm
  calc
    _ ≤ ∫ y, ∫ x, ‖A y (G x)‖ ∂condDistrib id Φ η y ∂η.map Φ := by
      apply integral_mono_ae hout.norm hin
      filter_upwards [hi.condDistrib_ae_map hΦ aemeasurable_id] with y hy
      change ‖A y (∫ x, G x ∂condDistrib id Φ η y)‖ ≤
        ∫ x, ‖A y (G x)‖ ∂condDistrib id Φ η y
      rw [← (A y).integral_comp_comm hy]
      exact norm_integral_le_integral_norm _
    _ = ∫ q, ‖A q.1 (G q.2)‖ ∂((η.map Φ) ⊗ₘ condDistrib id Φ η) :=
      (Measure.integral_compProd hn).symm
    _ = ∫ q, ‖A q.1 (G q.2)‖ ∂η.map (fun x => (Φ x, x)) := by
      rw [compProd_map_condDistrib hΦ aemeasurable_id]
      rfl
    _ = _ := integral_map (hΦ.prodMk aemeasurable_id) hpair.norm.aestronglyMeasurable


/-- Genuine square-integrable differential currents give square-integrable
conditional currents with no increase of their quadratic action. -/
theorem integral_norm_sq_conditionalCurrent_le (hΦ : AEMeasurable Φ η)
    (hG : Integrable G η) (hG2 : Integrable (fun x => ‖G x‖ ^ 2) η) :
    Integrable (fun y => ‖conditionalCurrent η Φ G y‖ ^ 2) (η.map Φ) ∧
      (∫ y, ‖conditionalCurrent η Φ G y‖ ^ 2 ∂η.map Φ) ≤
        ∫ x, ‖G x‖ ^ 2 ∂η := by
  have hi : Integrable (fun q : Y × X => G q.2) (η.map fun x => (Φ x, x)) :=
    hG.comp_snd_map_prodMk hΦ
  have h2 : Integrable (fun q : Y × X => ‖G q.2‖ ^ 2) (η.map fun x => (Φ x, x)) :=
    hG2.comp_snd_map_prodMk hΦ
  have hin := h2.integral_condDistrib_map hΦ aemeasurable_id
  have hconv : ConvexOn ℝ (univ : Set F) (fun v => ‖v‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hle : ∀ᵐ y ∂η.map Φ, ‖conditionalCurrent η Φ G y‖ ^ 2 ≤
      ∫ x, ‖G x‖ ^ 2 ∂condDistrib id Φ η y := by
    filter_upwards [hi.condDistrib_ae_map hΦ aemeasurable_id,
      h2.condDistrib_ae_map hΦ aemeasurable_id] with y hy hy2
    exact hconv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hy hy2
  have hout : Integrable (fun y => ‖conditionalCurrent η Φ G y‖ ^ 2) (η.map Φ) := by
    apply hin.mono' ((integrable_conditionalCurrent hΦ hG).aestronglyMeasurable.norm.pow 2)
    filter_upwards [hle] with y hy
    change ‖(‖conditionalCurrent η Φ G y‖ ^ 2)‖ ≤
      ∫ x, ‖G x‖ ^ 2 ∂condDistrib id Φ η y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hy
  refine ⟨hout, ?_⟩
  have h2' : Integrable (fun q : Y × X => ‖G q.2‖ ^ 2)
      ((η.map Φ) ⊗ₘ condDistrib id Φ η) := by
    rw [compProd_map_condDistrib hΦ aemeasurable_id]
    exact h2
  calc
    _ ≤ ∫ y, ∫ x, ‖G x‖ ^ 2 ∂condDistrib id Φ η y ∂η.map Φ :=
      integral_mono_ae hout hin hle
    _ = ∫ q, ‖G q.2‖ ^ 2 ∂((η.map Φ) ⊗ₘ condDistrib id Φ η) :=
      (Measure.integral_compProd h2').symm
    _ = ∫ q, ‖G q.2‖ ^ 2 ∂η.map (fun x => (Φ x, x)) := by
      rw [compProd_map_condDistrib hΦ aemeasurable_id]
      rfl
    _ = _ := integral_map (hΦ.prodMk aemeasurable_id) h2.aestronglyMeasurable

end SpaceTimeHWI.Kinetic
end
