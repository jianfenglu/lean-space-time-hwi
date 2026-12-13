/-
Strong convergence of weighted fields with only eventual finite L2 norm.
-/
module

public import SpaceTimeHWI.Analysis.WeightedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Eventual finite tails of weighted fields

The extended norm formulation allows finitely many initial fields to have
infinite L2 norm. A finite tail is obtained from convergence of the extended
norms to a finite value. That tail is converted to genuine Lp elements; no
default value is assigned to a field outside L2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [TopologicalSpace.SeparableSpace F]
variable {μ : Measure X} [SFinite μ] {Ω : Set X}

/-- Weighted distributional convergence and convergence of the extended L2
norms to the finite norm of the target imply strong L2 convergence, even when
some initial fields lie outside L2. -/
theorem eLpNorm_sub_tendsto_zero_of_weighted_distributional_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ} {q : ℕ → X → F} {q₀ : X → F}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hq₀ : MemLp q₀ 2 (μ.restrict Ω))
    (hzero : ∀ᵐ x ∂μ.restrict Ω, s x = 0 → q₀ x = 0)
    (hnorm : Tendsto (fun n => eLpNorm (q n) 2 (μ.restrict Ω)) atTop
      (𝓝 (eLpNorm q₀ 2 (μ.restrict Ω))))
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r n x) • q n x) ∂μ.restrict Ω) atTop
        (𝓝 (∫ x, φ x • (Real.sqrt (s x) • q₀ x) ∂μ.restrict Ω))) :
    Tendsto (fun n => eLpNorm (q n - q₀) 2 (μ.restrict Ω)) atTop (𝓝 0) := by
  have hm : ∀ᶠ n in atTop, MemLp (q n) 2 (μ.restrict Ω) :=
    (hnorm.eventually (eventually_lt_nhds hq₀.eLpNorm_lt_top)).mono
      fun _ hn => memLp_iff.mpr hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hm
  let ht : ∀ n, MemLp (q (n + N)) 2 (μ.restrict Ω) :=
    fun n => hN (n + N) (Nat.le_add_left N n)
  let qt : ℕ → Lp F 2 (μ.restrict Ω) := fun n => (ht n).toLp (q (n + N))
  let qlim : Lp F 2 (μ.restrict Ω) := hq₀.toLp q₀
  have hz : ∀ᵐ x ∂μ.restrict Ω, s x = 0 → qlim x = 0 := by
    filter_upwards [hq₀.coeFn_toLp, hzero] with x hx hxzero
    exact fun h => hx.trans (hxzero h)
  have hreal : Tendsto (fun n => (eLpNorm (q n) 2 (μ.restrict Ω)).toReal) atTop
      (𝓝 (eLpNorm q₀ 2 (μ.restrict Ω)).toReal) :=
    (ENNReal.tendsto_toReal hq₀.eLpNorm_ne_top).comp hnorm
  have hsq : Tendsto (fun n => ‖qt n‖ ^ 2) atTop (𝓝 (‖qlim‖ ^ 2)) := by
    simpa only [qt, qlim, Lp.norm_toLp, Function.comp_def] using
      (hreal.comp (tendsto_add_atTop_nat N)).pow 2
  have hd : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r (n + N) x) • qt n x) ∂μ.restrict Ω)
        atTop (𝓝 (∫ x, φ x • (Real.sqrt (s x) • qlim x) ∂μ.restrict Ω)) := by
    intro φ hφ hc hinside
    have heq (n : ℕ) :
        (∫ x, φ x • (Real.sqrt (r (n + N) x) • qt n x) ∂μ.restrict Ω) =
          ∫ x, φ x • (Real.sqrt (r (n + N) x) • q (n + N) x) ∂μ.restrict Ω := by
      apply integral_congr_ae
      filter_upwards [(ht n).coeFn_toLp] with x hx
      change φ x • (Real.sqrt (r (n + N) x) • (ht n).toLp (q (n + N)) x) = _
      rw [hx]
    have heqlim :
        (∫ x, φ x • (Real.sqrt (s x) • qlim x) ∂μ.restrict Ω) =
          ∫ x, φ x • (Real.sqrt (s x) • q₀ x) ∂μ.restrict Ω := by
      apply integral_congr_ae
      filter_upwards [hq₀.coeFn_toLp] with x hx
      change φ x • (Real.sqrt (s x) • hq₀.toLp q₀ x) = _
      rw [hx]
    rw [heqlim]
    exact ((hdist φ hφ hc hinside).comp (tendsto_add_atTop_nat N)).congr'
      (Eventually.of_forall fun n => (heq n).symm)
  have htendsto : Tendsto qt atTop (𝓝 qlim) :=
    tendsto_of_weighted_distributional_tendsto hΩ
      (fun n => hr (n + N)) hs (fun n => hrn (n + N)) hsn
      (hrconv.comp (tendsto_add_atTop_nat N)) hz hsq hd
  have htail : Tendsto (fun n => eLpNorm (q (n + N) - q₀) 2 (μ.restrict Ω))
      atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => q (n + N)) ht q₀ hq₀).mp htendsto
  exact (tendsto_add_atTop_iff_nat N).mp htail

end SpaceTimeHWI.Analysis

end
