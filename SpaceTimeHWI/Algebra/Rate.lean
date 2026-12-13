/-
Scalar rate estimates for the space-time HWI project.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar rate estimates for entropy decay

These ordinary scalar lemmas record the properties of
`min γ (ρ / γ)` used in the proof of Corollary 6.3 of
Li--Lu, arXiv:2611.04831v2, source lines 1424–1441.

They do not construct a Langevin semigroup or prove entropy contraction.
The interval contraction, iteration, and time monotonicity in that argument
remain separate analytic obligations.
-/

public section

namespace SpaceTimeHWI.Algebra

/-- The kinetic rate is positive for positive transport and friction constants. -/
theorem kinetic_rate_pos {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    0 < min γ (ρ / γ) :=
  lt_min hγ (div_pos hρ hγ)

/-- The kinetic rate is at most the friction constant. -/
theorem kinetic_rate_le_friction (ρ γ : ℝ) : min γ (ρ / γ) ≤ γ :=
  min_le_left _ _

/-- Friction times the kinetic rate is at most the transport constant. -/
theorem friction_mul_kinetic_rate_le {ρ γ : ℝ} (hγ : 0 < γ) :
    γ * min γ (ρ / γ) ≤ ρ := by
  have h := (le_div_iff₀ hγ).1 (min_le_right γ (ρ / γ))
  simpa only [mul_comm] using h

/-- The squared kinetic rate is bounded by the transport constant. -/
theorem kinetic_rate_sq_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    (min γ (ρ / γ)) ^ 2 ≤ ρ := by
  have hrate := kinetic_rate_pos hρ hγ
  have hmul := mul_le_mul_of_nonneg_right
    (kinetic_rate_le_friction ρ γ) hrate.le
  have hprod := friction_mul_kinetic_rate_le (ρ := ρ) hγ
  nlinarith only [hmul, hprod]

/-- The cubic kinetic-rate bound used to pass to the long-time regime. -/
theorem kinetic_rate_cube_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    (min γ (ρ / γ)) ^ 3 ≤ ρ * γ := by
  calc
    (min γ (ρ / γ)) ^ 3 = (min γ (ρ / γ)) ^ 2 * min γ (ρ / γ) := by ring
    _ ≤ ρ * min γ (ρ / γ) :=
      mul_le_mul_of_nonneg_right (kinetic_rate_sq_le hρ hγ)
        (kinetic_rate_pos hρ hγ).le
    _ ≤ ρ * γ := mul_le_mul_of_nonneg_left (kinetic_rate_le_friction ρ γ) hρ.le

/-- At the balanced friction `γ = √ρ`, the kinetic rate equals `√ρ`. -/
theorem kinetic_rate_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    min (Real.sqrt ρ) (ρ / Real.sqrt ρ) = Real.sqrt ρ := by
  have hdiv : ρ / Real.sqrt ρ = Real.sqrt ρ := by
    apply (div_eq_iff (Real.sqrt_pos.2 hρ).ne').2
    exact (Real.mul_self_sqrt hρ.le).symm
  rw [hdiv, min_self]

/-- After one inverse-rate time, the cubic expression dominates the linear rate. -/
theorem kinetic_rate_mul_le_cubic {ρ γ t : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (ht : 0 ≤ t)
    (hlarge : 1 ≤ min γ (ρ / γ) * t) :
    min γ (ρ / γ) * t ≤ ρ * γ * t ^ 3 := by
  have hnonneg : 0 ≤ min γ (ρ / γ) * t :=
    mul_nonneg (kinetic_rate_pos hρ hγ).le ht
  have hsquare : 1 ≤ (min γ (ρ / γ) * t) ^ 2 := by
    nlinarith only [hlarge, sq_nonneg (min γ (ρ / γ) * t - 1)]
  have hcube := mul_le_mul_of_nonneg_right hsquare hnonneg
  calc
    min γ (ρ / γ) * t ≤ (min γ (ρ / γ) * t) ^ 3 := by
      nlinarith only [hcube]
    _ = (min γ (ρ / γ)) ^ 3 * t ^ 3 := mul_pow _ _ _
    _ ≤ ρ * γ * t ^ 3 :=
      mul_le_mul_of_nonneg_right (kinetic_rate_cube_le hρ hγ) (pow_nonneg ht _)

end SpaceTimeHWI.Algebra

end
