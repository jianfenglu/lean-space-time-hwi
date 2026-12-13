/-
Straightening the actual spacetime current of a smooth flow.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Straightening a genuine flow

These ordinary calculus providers concern a literal flow family with its
proved composition and ODE identities. They are intended to consume the
constructed smooth global flow. They introduce no chosen-flow definition
and make no assertion of rough superposition.
-/

public section

open Set Topology
open scoped ContDiff

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E]

/-- The inverse-flow spacetime transformation is a closed embedding with
its literal forward-flow inverse. -/
theorem isClosedEmbedding_flow_straightening {θ : ℝ × E → E}
    (hθ : Continuous θ) (hzero : ∀ x, θ (0, x) = x)
    (hgroup : ∀ s t x, θ (s + t, x) = θ (s, θ (t, x))) (a : ℝ) :
    IsClosedEmbedding (fun z : ℝ × E => (z.1, θ (a - z.1, z.2))) := by
  let F : ℝ × E → ℝ × E := fun z => (z.1, θ (a - z.1, z.2))
  let G : ℝ × E → ℝ × E := fun z => (z.1, θ (z.1 - a, z.2))
  have hF : Continuous F := continuous_fst.prodMk
    (hθ.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  have hG : Continuous G := continuous_fst.prodMk
    (hθ.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  have hleft : Function.LeftInverse G F := by
    intro z
    apply Prod.ext
    · rfl
    · change θ (z.1 - a, θ (a - z.1, z.2)) = z.2
      rw [← hgroup, sub_add_sub_cancel, sub_self, hzero]
  exact hleft.isClosedEmbedding hG hF

variable [NormedSpace ℝ E]

/-- The actual Frechet derivative of inverse-flow spacetime coordinates
maps the characteristic current `(1,V x)` to `(1,0)`. -/
theorem fderiv_flow_straightening_current {θ : ℝ × E → E} {V : E → E}
    (hsmooth : ContDiff ℝ ∞ θ) (hzero : ∀ x, θ (0, x) = x)
    (hODE : ∀ t x, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t)
    (hgroup : ∀ s t x, θ (s + t, x) = θ (s, θ (t, x)))
    (a t : ℝ) (x : E) :
    fderiv ℝ (fun z : ℝ × E => (z.1, θ (a - z.1, z.2)))
      (t, x) (1, V x) = (1, 0) := by
  let F : ℝ × E → ℝ × E := fun z => (z.1, θ (a - z.1, z.2))
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk
    (hsmooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  let γ : ℝ → ℝ × E := fun u => (t + u, θ (u, x))
  have hγ₀ : γ 0 = (t, x) := by simp only [γ, add_zero, hzero]
  have hγ : HasDerivAt γ (1, V x) 0 := by
    simpa only [γ, hzero, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hODE 0 x)
  have hchain : HasDerivAt (fun u => F (γ u))
      (fderiv ℝ F (t, x) (1, V x)) 0 := by
    simpa only [hγ₀, Function.comp_def] using
      ((hF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ)
  have heq : (fun u => F (γ u)) = (fun u => (t + u, θ (a - t, x))) := by
    funext u
    apply Prod.ext
    · rfl
    · change θ (a - (t + u), θ (u, x)) = θ (a - t, x)
      rw [← hgroup]
      rw [show a - (t + u) + u = a - t by ring]
  rw [heq] at hchain
  exact hchain.unique
    (((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const 0 (θ (a - t, x))))

/-- A genuine autonomized flow has the actual clock coordinate. This is
derived from its ODE, rather than imposed on the flow or its path law. -/
theorem flow_time_coordinate {θ : ℝ × (ℝ × E) → ℝ × E} {b : ℝ × E → E}
    (hzero : ∀ z, θ (0, z) = z)
    (hODE : ∀ t z, HasDerivAt (fun s => θ (s, z)) (1, b (θ (t, z))) t)
    (t : ℝ) (z : ℝ × E) : (θ (t, z)).1 = t + z.1 := by
  have hfst (s : ℝ) : HasDerivAt (fun r => (θ (r, z)).1) 1 s := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hODE s z)
  have hsub (s : ℝ) : HasDerivAt (fun r => (θ (r, z)).1 - r) 0 s := by
    simpa only [Pi.sub_def, id_eq, sub_self] using (hfst s).sub (hasDerivAt_id s)
  have heq := is_const_of_deriv_eq_zero (fun s => (hsub s).differentiableAt)
    (fun s => (hsub s).deriv) t 0
  have hvalue : (θ (t, z)).1 - t = z.1 := by
    simpa only [hzero, sub_zero] using heq
  exact (sub_eq_iff_eq_add.mp hvalue).trans (add_comm _ _)

end SpaceTimeHWI.Kinetic

end
