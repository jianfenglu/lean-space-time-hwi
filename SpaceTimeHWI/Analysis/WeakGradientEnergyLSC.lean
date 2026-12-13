/-
Lower semicontinuity and measurability of actual weighted weak-gradient energy.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradientEnergy
public import Mathlib.Topology.Semicontinuity.Defs
import SpaceTimeHWI.Analysis.HilbertConvergence
import SpaceTimeHWI.Analysis.L2Sections
import SpaceTimeHWI.Analysis.WeightedAction
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import SpaceTimeHWI.Analysis.WeakWeightedSquare
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Full extended energy on genuine weighted L2

A continuous strictly positive reference density gives genuine local
Lebesgue integrability and compact dual tests for its weighted L2 space.
These tests pass the actual weak derivative relation through strong scalar
and weak gradient limits. Constructed bounded-gradient subsequences then
prove closed finite sublevels of the full extended energy, including the
no-derivative and infinite-energy cases.

Lower semicontinuity gives Borel measurability. Actual L2 section maps then
give time measurability without assuming gradient existence, finite energy,
or a measurable gradient selection. Positivity and continuity of the
reference weight are explicit functional-analytic hypotheses; for a Gibbs
reference they must be derived from its standing domain. These ordinary
providers do not define density-domain Fisher information or a paper anchor.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Analysis

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Genuine weighted L2 membership gives local Lebesgue integrability for
a strictly positive continuous density, without global finiteness of the
weighting measure. Both directions of null-set transfer are derived. -/
theorem locallyIntegrable_of_memLp_two_withDensity_pos
    {w : X → ℝ} {f : X → E} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (hf : MemLp f 2 (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    LocallyIntegrable f volume := by
  have hback : volume ≪ volume.withDensity (fun x => ENNReal.ofReal (w x)) :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw0 x)).ne')
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac hback
  have hsq : LocallyIntegrable (fun x => ‖f x‖ ^ 2) volume :=
    locallyIntegrable_of_integrable_withDensity_pos hw hw0 hf.norm.integrable_sq
  have hb : LocallyIntegrable (fun x => (1 : ℝ) + ‖f x‖ ^ 2) volume :=
    (locallyIntegrable_const 1).add hsq
  refine hb.mono hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖f x‖ ^ 2)]
  nlinarith [sq_nonneg (‖f x‖ - 1)]

omit [CompleteSpace E] in
/-- A continuous compact test divided by a continuous positive weight is
an actual member of its weighted L2 space. -/
theorem memLp_inv_smul_compact_withDensity
    {w : X → ℝ} {a : X → E} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (ha : Continuous a) (hca : HasCompactSupport a) :
    MemLp (fun x => (w x)⁻¹ • a x) 2
      (volume.withDensity (fun x => ENNReal.ofReal (w x))) := by
  let b : X → E := fun x => (w x)⁻¹ • a x
  have hb : Continuous b :=
    (hw.inv₀ fun x => (hw0 x).ne').smul ha
  have hcb : HasCompactSupport b := hca.smul_left
  have hsq : Continuous (fun x => ‖b x‖ ^ 2) := hb.norm.pow 2
  have hcsq : HasCompactSupport (fun x => ‖b x‖ ^ 2) :=
    hcb.comp_left (g := fun y : E => ‖y‖ ^ 2) (by simp)
  have hprod : Integrable (fun x => w x * ‖b x‖ ^ 2) volume :=
    (hw.mul hsq).integrable_of_hasCompactSupport hcsq.mul_left
  have hi : Integrable (fun x => ‖b x‖ ^ 2)
      (volume.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff_integrable_smul'
      hw.measurable.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mpr
    convert hprod using 1
    funext x
    rw [ENNReal.toReal_ofReal (hw0 x).le, smul_eq_mul]
  exact (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr hi

omit [CompleteSpace E] in
/-- The compact Lebesgue pairing is genuinely integrable under weighted
L2 membership and a continuous positive reference density. -/
theorem integrable_inner_compact_of_memLp_two_withDensity_pos
    {w : X → ℝ} {a f : X → E} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (ha : Continuous a) (hca : HasCompactSupport a)
    (hf : MemLp f 2 (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    Integrable (fun x => ⟪f x, a x⟫) volume := by
  have hl := locallyIntegrable_of_memLp_two_withDensity_pos hw hw0 hf
  have hln : LocallyIntegrable (fun x => ‖f x‖) volume := fun x => (hl x).norm
  have hi : Integrable (fun x => ‖a x‖ * ‖f x‖) volume :=
    hln.integrable_smul_left_of_hasCompactSupport ha.norm hca.norm
  apply hi.mono' (hl.aestronglyMeasurable.inner ha.aestronglyMeasurable)
  filter_upwards with x
  exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

omit [CompleteSpace E] in
/-- The genuine weighted L2 inner product against the inverse-weight
compact test is the literal unweighted Lebesgue pairing. -/
theorem inner_toLp_inv_weight_eq_integral
    {w : X → ℝ} {a f : X → E} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (ha : Continuous a) (hca : HasCompactSupport a)
    (hf : MemLp f 2 (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    ⟪hf.toLp f, (memLp_inv_smul_compact_withDensity hw hw0 ha hca).toLp
      (fun x => (w x)⁻¹ • a x)⟫ = ∫ x, ⟪f x, a x⟫ := by
  rw [L2.inner_def]
  calc
    (∫ x, ⟪(hf.toLp f) x,
      ((memLp_inv_smul_compact_withDensity hw hw0 ha hca).toLp
        (fun x => (w x)⁻¹ • a x)) x⟫
        ∂volume.withDensity (fun x => ENNReal.ofReal (w x))) =
        ∫ x, ⟪f x, (w x)⁻¹ • a x⟫
          ∂volume.withDensity (fun x => ENNReal.ofReal (w x)) := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp,
        (memLp_inv_smul_compact_withDensity hw hw0 ha hca).coeFn_toLp] with x hx hax
      rw [hx, hax]
    _ = ∫ x, ⟪f x, a x⟫ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        hw.measurable.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (hw0 x).le, inner_smul_right, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (hw0 x).ne', one_mul]


section WeakClosed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]
variable {w : X → ℝ}
local notation "μw" => (volume.withDensity (fun x => ENNReal.ofReal (w x)))

omit [CompleteSpace V] in
/-- Strong scalar convergence and weak gradient convergence in the genuine
weighted L2 spaces preserve the actual distributional gradient. All local
Lebesgue integrability is derived from the positive continuous weight. -/
theorem hasWeakGradientAlong_of_tendsto_weightedL2
    (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    {L : V →L[ℝ] X} {u : ℕ → Lp ℝ 2 μw} {u₀ : Lp ℝ 2 μw}
    {G : ℕ → Lp V 2 μw} {G₀ : Lp V 2 μw}
    (hweak : ∀ n, HasWeakGradientAlong (⊤ : Opens X) L (u n) (G n))
    (hu : Tendsto u atTop (𝓝 u₀))
    (hG : ∀ a : Lp V 2 μw,
      Tendsto (fun n => ⟪G n, a⟫) atTop (𝓝 ⟪G₀, a⟫)) :
    HasWeakGradientAlong (⊤ : Opens X) L u₀ G₀ := by
  refine ⟨locallyIntegrableOn_univ.mpr
    (locallyIntegrable_of_memLp_two_withDensity_pos hw hw0 (Lp.memLp u₀)),
    locallyIntegrableOn_univ.mpr
      (locallyIntegrable_of_memLp_two_withDensity_pos hw hw0 (Lp.memLp G₀)), ?_⟩
  intro φ v
  let ψ : 𝓓((⊤ : Opens X), ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  let a : X → V := fun x => φ x • v
  have ha : Continuous a := φ.contDiff.continuous.smul continuous_const
  have hca : HasCompactSupport a := φ.hasCompactSupport.smul_right
  let ψLp : Lp ℝ 2 μw :=
    (memLp_inv_smul_compact_withDensity hw hw0 ψ.contDiff.continuous
      ψ.hasCompactSupport).toLp (fun x => (w x)⁻¹ • ψ x)
  let aLp : Lp V 2 μw :=
    (memLp_inv_smul_compact_withDensity hw hw0 ha hca).toLp
      (fun x => (w x)⁻¹ • a x)
  have hleft (f : Lp ℝ 2 μw) :
      ⟪f, ψLp⟫ = ∫ x, f x * fderiv ℝ φ x (L v) := by
    have ht := inner_toLp_inv_weight_eq_integral hw hw0
      ψ.contDiff.continuous ψ.hasCompactSupport (Lp.memLp f)
    rw [Lp.toLp_coeFn f (Lp.memLp f)] at ht
    apply ht.trans
    apply integral_congr_ae
    filter_upwards with x
    change ψ x * f x = f x * fderiv ℝ φ x (L v)
    rw [hψ, mul_comm]
  have hright (F : Lp V 2 μw) :
      ⟪F, aLp⟫ = ∫ x, φ x * ⟪F x, v⟫ := by
    have ht := inner_toLp_inv_weight_eq_integral hw hw0 ha hca (Lp.memLp F)
    rw [Lp.toLp_coeFn F (Lp.memLp F)] at ht
    apply ht.trans
    apply integral_congr_ae
    filter_upwards with x
    exact inner_smul_right _ _ _
  have hl : Tendsto (fun n => ∫ x, (u n) x * fderiv ℝ φ x (L v)) atTop
      (𝓝 (∫ x, u₀ x * fderiv ℝ φ x (L v))) := by
    have ht : Tendsto (fun n => ⟪u n, ψLp⟫) atTop (𝓝 ⟪u₀, ψLp⟫) :=
      hu.inner tendsto_const_nhds
    simpa only [hleft] using ht
  have hr : Tendsto (fun n => ∫ x, φ x * ⟪(G n) x, v⟫) atTop
      (𝓝 (∫ x, φ x * ⟪G₀ x, v⟫)) := by
    simpa only [hright] using hG aLp
  have heq (n : ℕ) : (∫ x, (u n) x * fderiv ℝ φ x (L v)) =
      -(∫ x, φ x * ⟪(G n) x, v⟫) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (hweak n).2.2 φ v
  have hlimit := tendsto_nhds_unique hl
    (hr.neg.congr' (Eventually.of_forall fun n => (heq n).symm))
  simpa only [Opens.coe_top, Measure.restrict_univ] using hlimit

private theorem lintegral_norm_sq_Lp_eq_ofReal_norm_sq
    {Y F : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ν : Measure Y} (q : Lp F 2 ν) :
    (∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2) ∂ν) = ENNReal.ofReal (‖q‖ ^ 2) := by
  have hn := norm_toLp_sq_eq_integral_norm_sq (Lp.memLp q)
  rw [Lp.toLp_coeFn q (Lp.memLp q)] at hn
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp q).norm.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg ‖q x‖), ← hn]

/-- The actual extended weak-gradient energy is lower semicontinuous on
the genuine weighted scalar L2 space. Finite sublevels are closed by a
bounded-gradient weak subsequence and compact-test passage; the top sublevel
is the whole space. Both infinity cases remain in the carrier. -/
theorem lowerSemicontinuous_weakGradientEnergy_withDensity_pos
    [SeparableSpace V] (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (L : V →L[ℝ] X) :
    LowerSemicontinuous (fun u : Lp ℝ 2 μw =>
      weakGradientEnergy μw (withDensity_absolutelyContinuous volume _) L (u : X → ℝ)) := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hback : volume ≪ μw := withDensity_absolutelyContinuous'
    hw.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw0 x)).ne')
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  by_cases ha : a = ⊤
  · simp only [ha, Set.Iic_top, Set.preimage_univ, isClosed_univ]
  apply isSeqClosed_iff_isClosed.mp
  intro u u₀ hu hconv
  have hf (n : ℕ) :
      weakGradientEnergy μw (withDensity_absolutelyContinuous volume _) L (u n : X → ℝ) < ⊤ :=
    lt_of_le_of_lt (hu n) (lt_top_iff_ne_top.mpr ha)
  choose G hweak hmem using fun n =>
    (weakGradientEnergy_lt_top_iff_exists_memLp μw
      (withDensity_absolutelyContinuous volume _) L (u n : X → ℝ)).mp (hf n)
  let q : ℕ → Lp V 2 μw := fun n => (hmem n).toLp (G n)
  have hqweak (n : ℕ) : HasWeakGradientAlong (⊤ : Opens X) L (u n) (q n) := by
    have hae' : (q n : X → V) =ᵐ[volume] G n :=
      hback.ae_le (hmem n).coeFn_toLp
    have hae : G n =ᵐ[volume] (q n : X → V) := hae'.symm
    exact (hweak n).congr_ae EventuallyEq.rfl
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hae)
  have hqenergy (n : ℕ) : ENNReal.ofReal (‖q n‖ ^ 2) =
      weakGradientEnergy μw (withDensity_absolutelyContinuous volume _) L (u n : X → ℝ) := by
    rw [weakGradientEnergy_eq_lintegral μw (withDensity_absolutelyContinuous volume _)
      (hqweak n), lintegral_norm_sq_Lp_eq_ofReal_norm_sq]
  have hqbound (n : ℕ) : ‖q n‖ ≤ Real.sqrt a.toReal := by
    apply Real.le_sqrt_of_sq_le
    apply (ENNReal.ofReal_le_iff_le_toReal ha).mp
    exact (hqenergy n).le.trans (hu n)
  obtain ⟨q₀, σ, hσ, hq₀, hqconv⟩ :=
    exists_subseq_inner_tendsto_of_norm_bounded q (Real.sqrt a.toReal) hqbound
  have hlimit : HasWeakGradientAlong (⊤ : Opens X) L u₀ q₀ :=
    hasWeakGradientAlong_of_tendsto_weightedL2 hw hw0
      (fun n => hqweak (σ n)) (hconv.comp hσ.tendsto_atTop) hqconv
  change weakGradientEnergy μw (withDensity_absolutelyContinuous volume _) L (u₀ : X → ℝ) ≤ a
  rw [weakGradientEnergy_eq_lintegral μw (withDensity_absolutelyContinuous volume _) hlimit,
    lintegral_norm_sq_Lp_eq_ofReal_norm_sq]
  apply (ENNReal.ofReal_le_iff_le_toReal ha).mpr
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ a.toReal),
    Real.sqrt_nonneg a.toReal, norm_nonneg q₀]

/-- Borel measurability of the actual extended carrier on weighted L2,
including points where no genuine weak gradient exists. -/
theorem measurable_weakGradientEnergy_withDensity_pos
    [SeparableSpace V] (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (L : V →L[ℝ] X) :
    @Measurable (Lp ℝ 2 μw) ℝ≥0∞ (borel (Lp ℝ 2 μw)) inferInstance
      (fun u => weakGradientEnergy μw (withDensity_absolutelyContinuous volume _)
        L (u : X → ℝ)) := by
  let : MeasurableSpace (Lp ℝ 2 μw) := borel (Lp ℝ 2 μw)
  let : BorelSpace (Lp ℝ 2 μw) := ⟨rfl⟩
  exact (lowerSemicontinuous_weakGradientEnergy_withDensity_pos hw hw0 L).measurable

/-- Actual scalar L2 slices give measurable extended energies directly.
Neither existence nor finiteness of a gradient, nor a measurable selection
of gradients, is a premise. All no-derivative and infinite-energy times are
retained by the full extended carrier. -/
theorem aemeasurable_weakGradientEnergy_sections
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    [SeparableSpace V] (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (L : V →L[ℝ] X) {u : T × X → ℝ}
    (hu : AEStronglyMeasurable u (τ.prod μw))
    (hmem : ∀ t, MemLp (fun x => u (t, x)) 2 μw) :
    AEMeasurable (fun t => weakGradientEnergy μw
      (withDensity_absolutelyContinuous volume _) L (fun x => u (t, x))) τ := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : MeasurableSpace (Lp ℝ 2 μw) := borel (Lp ℝ 2 μw)
  let : BorelSpace (Lp ℝ 2 μw) := ⟨rfl⟩
  have hback : volume ≪ μw := withDensity_absolutelyContinuous'
    hw.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw0 x)).ne')
  have hsections := aestronglyMeasurable_toLp_sections hu hmem
  have hmeas := (measurable_weakGradientEnergy_withDensity_pos hw hw0 L).comp_aemeasurable
    hsections.aemeasurable
  apply hmeas.congr
  filter_upwards with t
  exact weakGradientEnergy_congr_ae μw (withDensity_absolutelyContinuous volume _) L
    (hback.ae_le (hmem t).coeFn_toLp)

end WeakClosed

end SpaceTimeHWI.Analysis


end
