/-
Actual smooth flows and their probability laws on continuous trajectories.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.SmoothDependence
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Probability laws of actual smooth flows

These ordinary providers construct global flows and actual laws on compact
intervals of continuous trajectories for smooth globally Lipschitz fields.
They supply the smooth existence stage of a later superposition argument.
They do not identify a prescribed weak measure curve or assert the rough
radial superposition theorem used in Li--Lu, Lemma A.5.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth globally Lipschitz field has an actual smooth global flow.
The flow composition identity follows from uniqueness of actual ODE
solutions; no existing solution family is assumed. -/
theorem exists_smooth_global_flow {V : E → E} (hV : ContDiff ℝ ∞ V)
    {L : ℝ≥0} (hL : LipschitzWith L V) :
    ∃ θ : ℝ × E → E, ContDiff ℝ ∞ θ ∧
      (∀ x, θ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t) ∧
      ∀ s t x, θ (s + t, x) = θ (s, θ (t, x)) := by
  have hex (x : E) : ∃ f : ℝ → E,
      f 0 = x ∧ ∀ t, HasDerivAt f (V (f t)) t :=
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => V) 0 x L (hV.continuous.comp continuous_snd) (fun _ => hL)).exists
  choose f hf₀ hf using hex
  let θ : ℝ × E → E := fun p => f p.2 p.1
  have hθ₀ (x : E) : θ (0, x) = x := hf₀ x
  have hθ (t : ℝ) (x : E) :
      HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t := hf x t
  have hθsmooth : ContDiff ℝ ∞ θ := by
    apply contDiffOn_univ.1
    simpa only [univ_prod_univ] using
      (ODE.contDiffOn_solutions (n := ⊤) (by simp)
        isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hV.contDiffOn
        (fun _ _ => mem_univ _) (fun x _ => hθ₀ x)
        (fun x _ t _ => (hθ t x).hasDerivWithinAt) (mem_univ 0))
  refine ⟨θ, hθsmooth, hθ₀, hθ, ?_⟩
  intro s t x
  have heq : (fun u => θ (u + t, x)) = (fun u => θ (u, θ (t, x))) := by
    apply ODE_solution_unique_univ (K := L) (v := fun _ => V)
      (s := fun _ => univ) (t₀ := 0)
    · exact fun _ => hL.lipschitzOnWith
    · intro u
      exact ⟨(hθ (u + t) x).comp_add_const u t, mem_univ _⟩
    · exact fun u => ⟨hθ u (θ (t, x)), mem_univ _⟩
    · simp only [zero_add, hθ₀]
  exact congrFun heq s

variable [MeasurableSpace E] [BorelSpace E]

/-- Smooth globally Lipschitz dynamics construct an actual probability law
on continuous paths with the stated evaluation marginals. Almost every
path is absolutely continuous and solves the ODE almost everywhere on the
closed time interval, including a degenerate interval. -/
theorem exists_path_probability_of_smooth_lipschitz_field
    {a b : ℝ} (hab : a ≤ b) (μ : ProbabilityMeasure E)
    {V : E → E} (hV : ContDiff ℝ ∞ V) {L : ℝ≥0} (hL : LipschitzWith L V) :
    ∃ θ : ℝ × E → E, ContDiff ℝ ∞ θ ∧
      (∀ x, θ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t) ∧
      (∀ s t x, θ (s + t, x) = θ (s, θ (t, x))) ∧
      ∃ P : ProbabilityMeasure C(Icc a b, E),
        P.map (fun γ => γ ⟨a, le_rfl, hab⟩) = μ ∧
        (∀ t : Icc a b, P.map (fun γ => γ t) =
          μ.map (fun x => θ ((t : ℝ) - a, x))) ∧
        ∀ᵐ γ ∂(P : Measure C(Icc a b, E)),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (V (γ (projIcc a b hab t))) t := by
  obtain ⟨θ, hθsmooth, hθ₀, hθ, hgroup⟩ := exists_smooth_global_flow hV hL
  let paths : E → C(Icc a b, E) := fun x =>
    ⟨fun t => θ ((t : ℝ) - a, x),
      hθsmooth.continuous.comp
        ((continuous_subtype_val.sub continuous_const).prodMk continuous_const)⟩
  have hpaths : Continuous paths := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hθsmooth.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
        continuous_fst)
  have hleft : Function.LeftInverse
      (fun γ : C(Icc a b, E) => γ ⟨a, le_rfl, hab⟩) paths := by
    intro x
    exact (show θ (a - a, x) = x by simpa only [sub_self] using hθ₀ x)
  have hclosed : IsClosed (range paths) :=
    (hleft.isClosedEmbedding (continuous_eval_const _) hpaths).isClosed_range
  let P : ProbabilityMeasure C(Icc a b, E) := μ.map paths
  have heval (t : Icc a b) :
      P.map (fun γ => γ t) = μ.map (fun x => θ ((t : ℝ) - a, x)) := by
    apply Subtype.ext
    change ((μ : Measure E).map paths).map (fun γ => γ t) = _
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hpaths.measurable]
    rfl
  refine ⟨θ, hθsmooth, hθ₀, hθ, hgroup, P, ?_, heval, ?_⟩
  · apply Subtype.ext
    change ((μ : Measure E).map paths).map (fun γ => γ ⟨a, le_rfl, hab⟩) = μ
    rw [Measure.map_map (ContinuousMap.measurable_eval _) hpaths.measurable]
    change (μ : Measure E).map (fun x => paths x ⟨a, le_rfl, hab⟩) = μ
    rw [show (fun x => paths x ⟨a, le_rfl, hab⟩) = id from funext hleft,
      Measure.map_id]
  have hae : ∀ᵐ γ ∂(P : Measure C(Icc a b, E)), γ ∈ range paths :=
    ae_map_mem_range hclosed.measurableSet hpaths.measurable.aemeasurable
  filter_upwards [hae] with γ hγ
  obtain ⟨x, rfl⟩ := hγ
  let Z : ℝ → E := fun t => θ (t - a, x)
  have hZsmooth : ContDiff ℝ ∞ Z :=
    hθsmooth.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  have hZderiv (t : ℝ) : HasDerivAt Z (V (Z t)) t := by
    simpa only [Z, sub_eq_add_neg] using (hθ (t + -a) x).comp_add_const t (-a)
  have hZeq : EqOn Z (fun t => paths x (projIcc a b hab t)) (Icc a b) := by
    intro t ht
    simp only [paths, ContinuousMap.coe_mk, projIcc_of_mem hab ht, Z]
  constructor
  · apply ((hZsmooth.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval).congr
    simpa only [uIcc_of_le hab] using hZeq
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have heq : (fun s => paths x (projIcc a b hab s)) =ᶠ[𝓝 t] Z := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hZeq (Ioo_subset_Icc_self hs)).symm
    simpa only [← hZeq (Ioo_subset_Icc_self ht)] using
      (hZderiv t).congr_of_eventuallyEq heq

/-- In particular, a smooth compactly supported vector field supplies the
same actual path-law construction; global Lipschitz regularity is derived. -/
theorem exists_path_probability_of_smooth_compact_field
    {a b : ℝ} (hab : a ≤ b) (μ : ProbabilityMeasure E)
    {V : E → E} (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) :
    ∃ θ : ℝ × E → E, ContDiff ℝ ∞ θ ∧
      (∀ x, θ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t) ∧
      (∀ s t x, θ (s + t, x) = θ (s, θ (t, x))) ∧
      ∃ P : ProbabilityMeasure C(Icc a b, E),
        P.map (fun γ => γ ⟨a, le_rfl, hab⟩) = μ ∧
        (∀ t : Icc a b, P.map (fun γ => γ t) =
          μ.map (fun x => θ ((t : ℝ) - a, x))) ∧
        ∀ᵐ γ ∂(P : Measure C(Icc a b, E)),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (V (γ (projIcc a b hab t))) t := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hV (by simp)
  exact exists_path_probability_of_smooth_lipschitz_field hab μ hV hL

end SpaceTimeHWI.Kinetic

end
