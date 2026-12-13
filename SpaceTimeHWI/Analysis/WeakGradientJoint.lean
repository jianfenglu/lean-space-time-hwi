/-
Jointly measurable representatives of genuine slice weak gradients.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Convolution
import SpaceTimeHWI.Analysis.WeakConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constructing a joint representative from the scalar input

Actual integrals of a scalar family against derivatives of fixed compact
bump functions are jointly strongly measurable. On every slice with a
genuine weak derivative, these integrals are the actual convolutions of
that weak derivative and converge to it almost everywhere. Their measurable
pointwise limit therefore supplies a joint representative without assuming
measurability of a selected family of gradients.

For a jointly a.e.-strongly-measurable scalar representative, product-measure
a.e. equality transfers the conclusion to its original slices at a.e. time.
No finite energy in time is required. No source Fisher quantity is defined:
the constructed field is identified only on slices whose genuine weak
derivative exists, and its totalized values elsewhere carry no such claim.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Topology Convolution ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ X] in
/-- The literal kernel-derivative integral depends on the scalar input only
and equals the convolution of every genuine weak-gradient representative.
Both displayed vector integrals are genuinely integrable. -/
theorem HasWeakGradientAlong.integral_riesz_kernel_eq_convolution
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    {θ : X → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (x : X) :
    Integrable (fun y => u y • (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ θ (x - y)).comp L)) volume ∧
    (∫ y, u y • (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ θ (x - y)).comp L)) =
        (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x := by
  let K : X → V := fun z =>
    (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ θ z).comp L)
  have hK : Continuous K :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((hθ.continuous_fderiv (by simp)).clm_comp_const L)
  have hcK : HasCompactSupport K :=
    (hc.fderiv ℝ).comp_left
      (g := fun A : X →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ V).symm (A.comp L))
      (by simp)
  have hu : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp h.1
  have hG : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp h.2.1
  have hi : Integrable (fun y => u y • K (x - y)) volume :=
    hcK.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hK x
  have hiG : Integrable (fun y => θ (x - y) • G y) volume :=
    convolutionExistsAt_iff_integrable_swap.mp
      (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hθ.continuous hG x)
  refine ⟨hi, ?_⟩
  apply ext_inner_left ℝ
  intro v
  calc
    _ = ∫ y, u y * fderiv ℝ θ (x - y) (L v) := by
      rw [← integral_inner hi v]
      apply integral_congr_ae
      filter_upwards with y
      simp only [inner_smul_right]
      rw [real_inner_comm]
      simp only [K, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
    _ = ∫ y, θ (x - y) * ⟪G y, v⟫ :=
      h.integral_reflected_kernel_derivative hθ hc x v
    _ = ⟪v, (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x⟫ := by
      rw [convolution_lsmul_swap, ← integral_inner hiG v]
      apply integral_congr_ae
      filter_upwards with y
      rw [inner_smul_right, real_inner_comm v]

variable {T : Type*} [MeasurableSpace T]

/-- A jointly strongly measurable scalar family has a jointly strongly
measurable representative of every existing slice weak gradient. No
measurability of a chosen family of weak gradients is an assumption.

The construction uses actual integrals of the input against derivatives of
a fixed sequence of normalized compact bumps, followed by their pointwise
limit. The conclusion asserts the representative identity only on slices
where the genuine weak derivative exists. -/
theorem exists_stronglyMeasurable_weakGradient_representative
    (L : V →L[ℝ] X) {u : T × X → ℝ} (hu : StronglyMeasurable u) :
    ∃ H : T × X → V, StronglyMeasurable H ∧
      ∀ t (G : X → V),
        HasWeakGradientAlong (⊤ : Opens X) L (fun x => u (t, x)) G →
          (fun x => H (t, x)) =ᵐ[volume] G := by
  let bump (n : ℕ) : ContDiffBump (0 : X) :=
    { rIn := ((n : ℝ) + 1)⁻¹
      rOut := 2 * ((n : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith }
  have hrad : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [bump, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hi
  let K (n : ℕ) : X → V := fun x =>
    (InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ ((bump n).normed volume) x).comp L)
  have hθ (n : ℕ) : ContDiff ℝ ∞ ((bump n).normed volume) :=
    (bump n).contDiff_normed
  have hK (n : ℕ) : Continuous (K n) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (((hθ n).continuous_fderiv (by simp)).clm_comp_const L)
  let A (n : ℕ) (p : T × X) : V := ∫ y, u (p.1, y) • K n (p.2 - y)
  have hA (n : ℕ) : StronglyMeasurable (A n) := by
    have hi : StronglyMeasurable (fun p : (T × X) × X =>
        u (p.1.1, p.2) • K n (p.1.2 - p.2)) :=
      (hu.comp_measurable (by fun_prop)).smul
        ((hK n).stronglyMeasurable.comp_measurable (by fun_prop))
    exact hi.integral_prod_right'
  let H (p : T × X) : V := limUnder atTop (fun n => A n p)
  refine ⟨H, StronglyMeasurable.limUnder hA, ?_⟩
  intro t G hweak
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hrad (K := (2 : ℝ)) (Eventually.of_forall fun _ => le_rfl)
    (locallyIntegrableOn_univ.mp hweak.2.1)
  filter_upwards [hlim] with x hx
  have heq (n : ℕ) : A n (t, x) =
      ((bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x :=
    (hweak.integral_riesz_kernel_eq_convolution (hθ n)
      (bump n).hasCompactSupport_normed x).2
  change limUnder atTop (fun n => A n (t, x)) = G x
  simp_rw [heq]
  exact hx.limUnder_eq

/-- The original jointly a.e.-strongly-measurable scalar family admits the
same joint representative for almost every slice. The original slice is
preserved by the actual product-measure a.e. representative theorem. -/
theorem exists_joint_weakGradient_representative_of_aestronglyMeasurable
    (L : V →L[ℝ] X) {τ : Measure T} {u : T × X → ℝ}
    (hu : AEStronglyMeasurable u (τ.prod volume)) :
    ∃ H : T × X → V, StronglyMeasurable H ∧
      ∀ᵐ t ∂τ, ∀ G : X → V,
        HasWeakGradientAlong (⊤ : Opens X) L (fun x => u (t, x)) G →
          (fun x => H (t, x)) =ᵐ[volume] G := by
  obtain ⟨H, hH, hrepresentative⟩ :=
    exists_stronglyMeasurable_weakGradient_representative L hu.stronglyMeasurable_mk
  refine ⟨H, hH, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hu.ae_eq_mk] with t ht
  intro G hweak
  apply hrepresentative t G
  apply hweak.congr_ae
  · simpa only [Opens.coe_top, Measure.restrict_univ, Filter.EventuallyEq] using ht
  · exact Eventually.of_forall fun _ => rfl

/-- Existence of genuine slice weak derivatives and joint measurability of
the scalar input imply a genuine joint representative of those derivatives.
No square-integrability or selected-gradient measurability is required. -/
theorem exists_joint_weakGradient_of_slice_exists
    (L : V →L[ℝ] X) {τ : Measure T} {u : T × X → ℝ}
    (hu : AEStronglyMeasurable u (τ.prod volume))
    (hex : ∀ᵐ t ∂τ, ∃ G : X → V,
      HasWeakGradientAlong (⊤ : Opens X) L (fun x => u (t, x)) G) :
    ∃ H : T × X → V, StronglyMeasurable H ∧
      ∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens X) L
        (fun x => u (t, x)) (fun x => H (t, x)) := by
  obtain ⟨H, hH, hrepresentative⟩ :=
    exists_joint_weakGradient_representative_of_aestronglyMeasurable L hu
  refine ⟨H, hH, ?_⟩
  filter_upwards [hex, hrepresentative] with t ht hrep
  obtain ⟨G, hG⟩ := ht
  refine hG.congr_ae (Eventually.of_forall fun _ => rfl) ?_
  simpa only [Opens.coe_top, Measure.restrict_univ, Filter.EventuallyEq] using (hrep G hG).symm

end SpaceTimeHWI.Analysis

end
