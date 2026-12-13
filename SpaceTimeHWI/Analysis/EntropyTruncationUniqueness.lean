/- Source-domain characterization of the constructed entropy truncations. -/
module

public import SpaceTimeHWI.Analysis.EntropyTruncation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The source characterization of entropy truncations

The literal interval primitives satisfy the curvature equation and both
normalizations from arXiv:2611.04831v2, equation `beta`. These conditions
determine their values and first two derivatives on the nonnegative density
domain. Equality on positive inputs follows by derivative uniqueness on a
connected open interval; continuity supplies the vacuum value and derivatives.

The unique object is a restriction to the nonnegative reals. Smooth real
extensions may differ at negative inputs, which play no role in the source.
These are ordinary characterization providers, not a new definition or an
assertion of the local kinetic chain rule.
-/

public section

open Set
open scoped ContDiff NNReal

namespace SpaceTimeHWI.Analysis

set_option autoImplicit false

/-- The actual integral formula satisfies the source's second-derivative
equation on positive densities and both normalizations at one. -/
theorem entropyTruncation_characterization (n : ℕ) :
    ContDiff ℝ ∞ (entropyTruncation n) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv (entropyTruncation n)) r = entropyCutoff n r / r) ∧
      entropyTruncation n 1 = 0 ∧ deriv (entropyTruncation n) 1 = 0 := by
  refine ⟨entropyTruncation_contDiff n, ?_, entropyTruncation_one n,
    entropyTruncation_deriv_one n⟩
  intro r _hr
  exact entropyTruncation_second_deriv n r

/-- The source equation and normalization determine the truncation and its
first two derivatives on nonnegative densities, including the vacuum point.
There is deliberately no equality assertion at negative inputs. -/
theorem entropyTruncation_unique_on_nonneg (n : ℕ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hsecond : ∀ r : ℝ, 0 < r → deriv (deriv β) r = entropyCutoff n r / r)
    (hvalue : β 1 = 0) (hfirst : deriv β 1 = 0) :
    EqOn β (entropyTruncation n) (Ici 0) ∧
      EqOn (deriv β) (deriv (entropyTruncation n)) (Ici 0) ∧
      EqOn (deriv (deriv β)) (deriv (deriv (entropyTruncation n))) (Ici 0) := by
  have hb' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hc := entropyTruncation_contDiff n
  have hc' : ContDiff ℝ ∞ (deriv (entropyTruncation n)) :=
    (contDiff_infty_iff_deriv.mp hc).2
  have hsecondPos : EqOn (deriv (deriv β))
      (deriv (deriv (entropyTruncation n))) (Ioi 0) := by
    intro r hr
    rw [entropyTruncation_second_deriv]
    exact hsecond r hr
  have hfirstPos : EqOn (deriv β) (deriv (entropyTruncation n)) (Ioi 0) :=
    isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
      hβ.differentiable_deriv_two.differentiableOn
      (hc'.differentiable (by simp)).differentiableOn hsecondPos
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
      (hfirst.trans (entropyTruncation_deriv_one n).symm)
  have hvaluePos : EqOn β (entropyTruncation n) (Ioi 0) :=
    isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
      (hβ.differentiable (by norm_num)).differentiableOn
      (hc.differentiable (by simp)).differentiableOn hfirstPos
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
      (hvalue.trans (entropyTruncation_one n).symm)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [closure_Ioi] using hvaluePos.closure hβ.continuous hc.continuous
  · simpa only [closure_Ioi] using hfirstPos.closure hb'.continuous hc'.continuous
  · simpa only [closure_Ioi] using hsecondPos.closure
      hb'.continuous_deriv_one (hc'.continuous_deriv (by simp))

/-- For a twice continuously differentiable extension, the positive-domain
equation and the two normalizations characterize exactly the restriction of
the literal truncation to the nonnegative density domain. -/
theorem eqOn_entropyTruncation_iff (n : ℕ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) :
    EqOn β (entropyTruncation n) (Ici 0) ↔
      (∀ r : ℝ, 0 < r → deriv (deriv β) r = entropyCutoff n r / r) ∧
      β 1 = 0 ∧ deriv β 1 = 0 := by
  constructor
  · intro h
    have hp : EqOn β (entropyTruncation n) (Ioi 0) := h.mono Ioi_subset_Ici_self
    have hd := hp.deriv isOpen_Ioi
    have hdd := hd.deriv isOpen_Ioi
    refine ⟨fun r hr => (hdd hr).trans (entropyTruncation_second_deriv n r),
      (h zero_le_one).trans (entropyTruncation_one n),
      (hd zero_lt_one).trans (entropyTruncation_deriv_one n)⟩
  · rintro ⟨hsecond, hvalue, hfirst⟩
    exact (entropyTruncation_unique_on_nonneg n hβ hsecond hvalue hfirst).1

/-- There is exactly one function on the nonnegative reals admitting a C²
extension with the source curvature and normalizations. Extensions to
negative inputs are not identified by this statement. -/
theorem existsUnique_entropyTruncation_restriction (n : ℕ) :
    ∃! b : ℝ≥0 → ℝ, ∃ β : ℝ → ℝ,
      ContDiff ℝ 2 β ∧
      (∀ r : ℝ, 0 < r → deriv (deriv β) r = entropyCutoff n r / r) ∧
      β 1 = 0 ∧ deriv β 1 = 0 ∧ b = fun r : ℝ≥0 => β (r : ℝ) := by
  refine ⟨fun r : ℝ≥0 => entropyTruncation n (r : ℝ), ?_, ?_⟩
  · refine ⟨entropyTruncation n, (entropyTruncation_contDiff n).of_le (by simp),
      ?_, entropyTruncation_one n, entropyTruncation_deriv_one n, rfl⟩
    intro r _hr
    exact entropyTruncation_second_deriv n r
  · rintro b ⟨β, hβ, hsecond, hvalue, hfirst, rfl⟩
    funext r
    exact (entropyTruncation_unique_on_nonneg n hβ hsecond hvalue hfirst).1 r.property

end SpaceTimeHWI.Analysis
