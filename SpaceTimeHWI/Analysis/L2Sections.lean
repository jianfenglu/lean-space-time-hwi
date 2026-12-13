/-
Measurability of genuine L2-valued sections.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
import SpaceTimeHWI.Analysis.WeightedAction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Bases

/-!
# Genuine L2 section maps

Joint strong measurability and actual L2 membership of every slice imply
strong measurability of the map into the genuine L2 space. The a.e. version
uses a measurable representative on the product and proves equality of the
resulting classes for almost every time. Both results retain the original
Lp section classes and assume no finite time-integrated squared norm.

These ordinary measure-theoretic providers do not define Fisher information
or establish measurability of an extended weak-gradient energy. In a density
application, normalization supplies the square-root slice memberships.
-/

public section

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

private theorem measurable_of_measurable_dist
    {T H : Type*} [MeasurableSpace T] [MetricSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {f : T → H} (hf : ∀ y, Measurable (fun t => dist (f t) y)) : Measurable f := by
  classical
  apply measurable_of_isOpen
  intro s hs
  choose r hr hsub using fun y : s => Metric.isOpen_iff.mp hs y.1 y.2
  have hsUnion : s = ⋃ y : s, Metric.ball (y : H) (r y) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
    · intro hx
      obtain ⟨y, hy⟩ := mem_iUnion.mp hx
      exact hsub y hy
  obtain ⟨D, hD, hUnion⟩ := isOpen_iUnion_countable
    (fun y : s => Metric.ball (y : H) (r y)) (fun _ => Metric.isOpen_ball)
  rw [hsUnion, ← hUnion]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hD (fun y _ =>
    measurableSet_lt (hf y) measurable_const)

/-- Actual globally L2 slices of a jointly strongly measurable function
form a strongly measurable map to the genuine L2 space. The proof uses
measurability of the actual squared distance integrals; no continuity,
joint finite energy, or preselected L2-valued representative is assumed. -/
theorem stronglyMeasurable_toLp_sections
    {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [SFinite μ] [SeparableSpace (Lp E 2 μ)]
    {u : T × X → E} (hu : StronglyMeasurable u)
    (hmem : ∀ t, MemLp (fun x => u (t, x)) 2 μ) :
    StronglyMeasurable (fun t => (hmem t).toLp (fun x => u (t, x))) := by
  let : MeasurableSpace (Lp E 2 μ) := borel (Lp E 2 μ)
  let : BorelSpace (Lp E 2 μ) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_measurable_dist
  intro v
  have hdiff (t : T) : MemLp (fun x => u (t, x) - v x) 2 μ :=
    (hmem t).sub (Lp.memLp v)
  have hjoint : StronglyMeasurable (fun q : T × X => u q - v q.2) :=
    hu.sub ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  have hi : Measurable (fun t => ∫⁻ x, ENNReal.ofReal (‖u (t, x) - v x‖ ^ 2) ∂μ) :=
    (hjoint.norm.pow 2).measurable.ennreal_ofReal.lintegral_prod_right'
  have hsq (t : T) : dist ((hmem t).toLp (fun x => u (t, x))) v ^ 2 =
      (∫⁻ x, ENNReal.ofReal (‖u (t, x) - v x‖ ^ 2) ∂μ).toReal := by
    have heq : (hmem t).toLp (fun x => u (t, x)) - v =
        (hdiff t).toLp (fun x => u (t, x) - v x) := by
      change (hmem t).toLp (fun x => u (t, x)) - v =
        ((hmem t).sub (Lp.memLp v)).toLp ((fun x => u (t, x)) - (v : X → E))
      rw [(hmem t).toLp_sub (Lp.memLp v), Lp.toLp_coeFn v (Lp.memLp v)]
    rw [dist_eq_norm, heq, norm_toLp_sq_eq_integral_norm_sq]
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg ‖u (t, x) - v x‖)
      ((hdiff t).aestronglyMeasurable.norm.pow 2)
  have hdist (t : T) : dist ((hmem t).toLp (fun x => u (t, x))) v =
      Real.sqrt (∫⁻ x, ENNReal.ofReal (‖u (t, x) - v x‖ ^ 2) ∂μ).toReal := by
    rw [← hsq t, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
  rw [funext hdist]
  exact hi.ennreal_toReal.sqrt

/-- Joint a.e. strong measurability also gives a.e. strong measurability
of the actual L2-valued section map. Every original section is genuinely
L2; any exceptional sections of the measurable representative are replaced
only within this proof, and the conclusion concerns the original classes. -/
theorem aestronglyMeasurable_toLp_sections
    {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ : Measure T} {μ : Measure X} [SFinite μ] [SeparableSpace (Lp E 2 μ)]
    {u : T × X → E} (hu : AEStronglyMeasurable u (τ.prod μ))
    (hmem : ∀ t, MemLp (fun x => u (t, x)) 2 μ) :
    AEStronglyMeasurable (fun t => (hmem t).toLp (fun x => u (t, x))) τ := by
  classical
  let u₀ := hu.mk u
  have hu₀ : StronglyMeasurable u₀ := hu.stronglyMeasurable_mk
  let s : Set T := {t | MemLp (fun x => u₀ (t, x)) 2 μ}
  have hi : Measurable (fun t => ∫⁻ x, ENNReal.ofReal (‖u₀ (t, x)‖ ^ 2) ∂μ) :=
    (hu₀.norm.pow 2).measurable.ennreal_ofReal.lintegral_prod_right'
  have hs : MeasurableSet s := by
    have heq : s = {t | (∫⁻ x, ENNReal.ofReal (‖u₀ (t, x)‖ ^ 2) ∂μ) ≠ ∞} := by
      ext t
      have ht : StronglyMeasurable (fun x => u₀ (t, x)) :=
        hu₀.comp_measurable (measurable_const.prodMk measurable_id)
      exact (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).trans
        (lintegral_ofReal_ne_top_iff_integrable (ht.norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun x => sq_nonneg ‖u₀ (t, x)‖)).symm
    rw [heq]
    exact (measurableSet_eq_fun hi measurable_const).compl
  let w : T × X → E := fun q => if q.1 ∈ s then u₀ q else 0
  have hw : StronglyMeasurable w :=
    hu₀.ite (hs.preimage measurable_fst) stronglyMeasurable_const
  have hwmem (t : T) : MemLp (fun x => w (t, x)) 2 μ := by
    by_cases ht : t ∈ s
    · have heq : (fun x => w (t, x)) = (fun x => u₀ (t, x)) := by
        funext x
        simp only [w, ht, ite_true]
      rw [heq]
      exact ht
    · simpa only [w, ht, ite_false] using
        (MemLp.zero' : MemLp (fun _ : X => (0 : E)) 2 μ)
  have hwm := stronglyMeasurable_toLp_sections hw hwmem
  apply hwm.aestronglyMeasurable.congr
  filter_upwards [Measure.ae_ae_of_ae_prod hu.ae_eq_mk] with t ht
  have hts : t ∈ s := (memLp_congr_ae ht).mp (hmem t)
  apply MemLp.toLp_congr
  filter_upwards [ht] with x hx
  simpa only [w, hts, ite_true] using hx.symm

end SpaceTimeHWI.Analysis

end
