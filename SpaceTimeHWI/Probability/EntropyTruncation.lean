/-
Actual extended entropy and smooth truncation integrals.
-/
module

public import SpaceTimeHWI.Analysis.EntropyTruncation
public import SpaceTimeHWI.Probability.Entropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring

/-!
# Truncation integrals recover actual relative entropy

The smooth scalar truncations are genuinely integrable for normalized
nonnegative densities, even when the full entropy is infinite. Their real
integrals increase, and their images in the extended nonnegative reals have
supremum and limit equal to Mathlib's actual relative entropy of the density
law. The vacuum value is inherited from the proved scalar limit.

A uniform finite bound on these actual truncation integrals therefore proves
finite entropy. Only after this proof do the real-valued entropy integral and
its trace limit enter the conclusion. Infinite entropy instead makes the
finite real truncation integrals diverge to positive infinity. No new entropy
functional or default value outside a finite domain is introduced.

These ordinary probability providers support the final entropy-truncation
passage in Proposition A.1. They do not supply the kinetic truncated chain
identity or its uniform action bound; those remain separate obligations.
-/

public section

set_option autoImplicit false

open MeasureTheory InformationTheory Filter Set
open SpaceTimeHWI.Analysis
open scoped ENNReal Topology

namespace SpaceTimeHWI.Probability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}

/-- Every actual fixed-index entropy truncation is integrable on a finite
reference measure for a nonnegative integrable density. -/
theorem integrable_entropyTruncation_of_integrable [IsFiniteMeasure μ]
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hg : Integrable g μ) (n : ℕ) :
    Integrable (fun x => entropyTruncation n (g x)) μ := by
  obtain ⟨C, _hC, _hd, _hdd, hgrowth⟩ :=
    entropyTruncation_bounded_derivatives_and_growth n
  have hb : Integrable (fun x => C * (g x + 1)) μ :=
    (hg.add (integrable_const 1)).const_mul C
  apply hb.mono' ((entropyTruncation_contDiff n).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable)
  filter_upwards [hg0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (entropyTruncation_nonneg n (g x))]
  exact hgrowth (g x) hx

variable [IsProbabilityMeasure μ]

/-- Actual normalization supplies density integrability, and hence every
truncated entropy integral, without assuming finite entropy. -/
theorem integrable_entropyTruncation_of_integral_eq_one
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1) (n : ℕ) :
    Integrable (fun x => entropyTruncation n (g x)) μ :=
  integrable_entropyTruncation_of_integrable hg0 (integrable_of_integral_eq_one hmass) n

/-- The actual real truncated entropy integrals increase with the index. -/
theorem monotone_integral_entropyTruncation
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1) :
    Monotone (fun n => ∫ x, entropyTruncation n (g x) ∂μ) := by
  intro n m hnm
  exact integral_mono (integrable_entropyTruncation_of_integral_eq_one hg0 hmass n)
    (integrable_entropyTruncation_of_integral_eq_one hg0 hmass m)
    (fun x => entropyTruncation_monotone (g x) hnm)

/-- Monotone convergence reaches the actual extended relative entropy,
including infinity and the vacuum contribution. No finite entropy premise
or conversion of the limiting entropy to a real number is used. -/
theorem tendsto_ofReal_integral_entropyTruncation
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1) :
    Tendsto (fun n => ENNReal.ofReal (∫ x, entropyTruncation n (g x) ∂μ)) atTop
      (𝓝 (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ)) := by
  have hgi := integrable_of_integral_eq_one hmass
  have hi (n : ℕ) := integrable_entropyTruncation_of_integral_eq_one hg0 hmass n
  have heq (n : ℕ) : ENNReal.ofReal (∫ x, entropyTruncation n (g x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (entropyTruncation n (g x)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun x => entropyTruncation_nonneg n (g x))
  rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hgi.aemeasurable hg0 hmass]
  simp_rw [heq]
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x n m hnm =>
      ENNReal.ofReal_le_ofReal (entropyTruncation_monotone (g x) hnm))
  filter_upwards [hg0] with x hx
  have hpoint := (ENNReal.continuous_ofReal.tendsto _).comp
    (entropyTruncation_tendsto_entropy hx)
  have hk : g x * Real.log (g x) - g x + 1 = klFun (g x) := by
    rw [klFun_apply]
    ring
  simpa only [Function.comp_def, hk] using hpoint

/-- Extended entropy is exactly the supremum of the genuine finite
truncation integrals. -/
theorem klDiv_withDensity_ofReal_eq_iSup_entropyTruncation
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1) :
    klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ =
      ⨆ n, ENNReal.ofReal (∫ x, entropyTruncation n (g x) ∂μ) := by
  exact (iSup_eq_of_tendsto
    (fun _n _m hnm => ENNReal.ofReal_le_ofReal (monotone_integral_entropyTruncation hg0 hmass hnm))
    (tendsto_ofReal_integral_entropyTruncation hg0 hmass)).symm

/-- A uniform bound on the actual real truncations bounds extended entropy.
The conclusion remains in the extended range and precedes any `toReal`. -/
theorem klDiv_le_of_integral_entropyTruncation_le
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1)
    {C : ℝ} (hbound : ∀ n, (∫ x, entropyTruncation n (g x) ∂μ) ≤ C) :
    klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ ≤ ENNReal.ofReal C := by
  rw [klDiv_withDensity_ofReal_eq_iSup_entropyTruncation hg0 hmass]
  exact iSup_le fun n => ENNReal.ofReal_le_ofReal (hbound n)

/-- Once finiteness of the actual entropy is known, the real truncation
integrals converge to its actual real value. -/
theorem tendsto_integral_entropyTruncation_of_klDiv_ne_top
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1)
    (hfinite : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ ≠ ⊤) :
    Tendsto (fun n => ∫ x, entropyTruncation n (g x) ∂μ) atTop
      (𝓝 (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ).toReal) := by
  have ht := (ENNReal.tendsto_toReal hfinite).comp
    (tendsto_ofReal_integral_entropyTruncation hg0 hmass)
  have heq (n : ℕ) : (ENNReal.ofReal (∫ x, entropyTruncation n (g x) ∂μ)).toReal =
      ∫ x, entropyTruncation n (g x) ∂μ :=
    ENNReal.toReal_ofReal (integral_nonneg fun x => entropyTruncation_nonneg n (g x))
  simpa only [Function.comp_def, heq] using ht

/-- Every fixed truncation is bounded by the genuine real entropy once
finiteness has been established. This is the initial-trace bound used
before removing the entropy truncation. -/
theorem integral_entropyTruncation_le_toReal_klDiv
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1)
    (hfinite : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ ≠ ⊤)
    (n : ℕ) :
    (∫ x, entropyTruncation n (g x) ∂μ) ≤
      (klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ).toReal :=
  (monotone_integral_entropyTruncation hg0 hmass).ge_of_tendsto
    (tendsto_integral_entropyTruncation_of_klDiv_ne_top hg0 hmass hfinite) n

/-- Infinite entropy makes the actual finite real truncation integrals
diverge to positive infinity; it is never replaced by a default real zero. -/
theorem tendsto_integral_entropyTruncation_atTop_of_klDiv_eq_top
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1)
    (hinfinite : klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ = ⊤) :
    Tendsto (fun n => ∫ x, entropyTruncation n (g x) ∂μ) atTop atTop := by
  have hunbounded (C : ℝ) : ∃ n, C < ∫ x, entropyTruncation n (g x) ∂μ := by
    by_contra hn
    have hb (n : ℕ) : (∫ x, entropyTruncation n (g x) ∂μ) ≤ C :=
      le_of_not_gt fun hh => hn ⟨n, hh⟩
    have hle := klDiv_le_of_integral_entropyTruncation_le hg0 hmass hb
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne hinfinite
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨n, hn⟩ := hunbounded C
  exact (eventually_ge_atTop n).mono fun _m hnm =>
    hn.le.trans (monotone_integral_entropyTruncation hg0 hmass hnm)

/-- Uniform finite truncation bounds prove finite entropy and genuine
integrability of `g log g` before yielding the real trace limit and bound.
No finite-entropy or limiting-integrability input is hidden in this step. -/
theorem finite_entropy_and_trace_limit_of_truncation_bound
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hmass : (∫ x, g x ∂μ) = 1)
    {C : ℝ} (hbound : ∀ n, (∫ x, entropyTruncation n (g x) ∂μ) ≤ C) :
    klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ < ⊤ ∧
    Integrable (fun x => g x * Real.log (g x)) μ ∧
    Tendsto (fun n => ∫ x, entropyTruncation n (g x) ∂μ) atTop
      (𝓝 (∫ x, g x * Real.log (g x) ∂μ)) ∧
    (∫ x, g x * Real.log (g x) ∂μ) ≤ C := by
  have hgi := integrable_of_integral_eq_one hmass
  have hle := klDiv_le_of_integral_entropyTruncation_le hg0 hmass hbound
  have hfinite := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hlog := (klDiv_withDensity_ofReal_ne_top_iff_integrable
    hgi.aemeasurable hg0 hmass).mp hfinite.ne
  have hreal := toReal_klDiv_withDensity_ofReal hgi.aemeasurable hg0 hmass hfinite.ne
  have ht := tendsto_integral_entropyTruncation_of_klDiv_ne_top hg0 hmass hfinite.ne
  rw [hreal] at ht
  exact ⟨hfinite, hlog, ht, le_of_tendsto ht (Eventually.of_forall hbound)⟩

end SpaceTimeHWI.Probability
end
