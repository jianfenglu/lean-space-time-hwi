/-
Uniform kernel oscillation for varying compactly concentrated occupations.
-/
module

public import SpaceTimeHWI.Kinetic.CompactConvolution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# One continuity radius for varying regularization measures

The common compact set and bounded continuous observable determine the
continuity radius before an approximation index or input measure is chosen.
Shrinking kernel supports therefore give one eventual oscillation estimate
for every measure concentrated on that compact set.

For the actual stationary extensions of a compactly concentrated probability
curve, bounded time buffers give the required common compact concentration.
The final theorem supplies the oscillation premise for literal product
kernels directly from the shrinking time and space supports. No density,
current estimate, path law or source A.5 conclusion is assumed or asserted.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

section UniformOscillation

variable {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]

/-- Compactness chooses one continuity radius for the observable before any
kernel index is fixed. Only the first argument must belong to the compact. -/
theorem eventually_kernel_oscillation_uniform_on_compact
    {ι : Type*} {l : Filter ι} {K : Set X} (hK : IsCompact K)
    {ks : ι → X → ℝ}
    (hshrink : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ z, ks i z ≠ 0 → ‖z‖ < r)
    (G : X →ᵇ F) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ y, ks i (y - x) ≠ 0 → ‖G x - G y‖ ≤ ω := by
  have hU := hK.uniformContinuousAt_of_continuousAt G
    (fun _ _ => G.continuous.continuousAt) (Metric.dist_mem_uniformity hω)
  obtain ⟨r, hr, hclose⟩ := Metric.mem_uniformity_dist.mp hU
  filter_upwards [hshrink r hr] with i hi
  intro x hx y hy
  have hd : dist x y < r := by
    rw [dist_comm, dist_eq_norm]
    exact hi (y - x) hy
  have hval := hclose hd hx
  change dist (G x) (G y) < ω at hval
  rw [dist_eq_norm] at hval
  exact hval.le

/-- The eventual kernel index is common to all measures concentrated on the
fixed compact. In particular, the input measure may vary with that index. -/
theorem eventually_kernel_oscillation_for_all_concentrated_measures
    [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {K : Set X} (hK : IsCompact K) {ks : ι → X → ℝ}
    (hshrink : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ z, ks i z ≠ 0 → ‖z‖ < r)
    (G : X →ᵇ F) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ i in l, ∀ η : Measure X, η Kᶜ = 0 →
      ∀ᵐ x ∂η, ∀ y, ks i (y - x) ≠ 0 → ‖G x - G y‖ ≤ ω := by
  filter_upwards [eventually_kernel_oscillation_uniform_on_compact hK hshrink G hω]
    with i hi
  intro η hη
  have hKae : ∀ᵐ x ∂η, x ∈ K := ae_iff.mpr hη
  filter_upwards [hKae] with x hx
  exact hi x hx

end UniformOscillation

section ProductKernels

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal product kernel shrinks in the product norm when its temporal
support shrinks to zero and its spatial support radius tends to zero. -/
theorem eventually_product_kernel_support_norm_lt
    {χ : ℕ → ℝ → ℝ} {ψ : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hχ : Tendsto (fun n => Function.support (χ n)) atTop (𝓝 0).smallSets)
    (hψ : ∀ n z, ψ n z ≠ 0 → ‖z‖ ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ z : ℝ × E,
      χ n z.1 * ψ n z.2 ≠ 0 → ‖z‖ < R := by
  intro R hR
  have ht : ∀ᶠ n in atTop, Function.support (χ n) ⊆ Metric.ball 0 R :=
    (tendsto_smallSets_iff.mp hχ) _ (Metric.ball_mem_nhds 0 hR)
  have hs : ∀ᶠ n in atTop, r n < R := hr.eventually (eventually_lt_nhds hR)
  filter_upwards [ht, hs] with n hn hrn
  intro z hz
  have hnonzero := mul_ne_zero_iff.mp hz
  rw [Prod.norm_def]
  apply max_lt_iff.mpr
  refine ⟨?_, (hψ n z.2 hnonzero.2).trans_lt hrn⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hn hnonzero.1

end ProductKernels

section Occupation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Every stationary extension is concentrated on the same time-space
compact whenever its time buffer lies in a fixed bounded interval. -/
theorem stationary_occupation_common_compact_concentration
    {a b c d c₀ d₀ : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : c₀ ≤ c) (hd : d ≤ d₀)
    (ν : C(Icc a b, ProbabilityMeasure E))
    {K : Set E} (hK : IsCompact K)
    (hν : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0) :
    let νe : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun s => ν (projIcc a b hab (s : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    occupationMeasure hcd νe (Icc c₀ d₀ ×ˢ K)ᶜ = 0 := by
  intro νe
  have hconc := occupationMeasure_compact_concentration hcd νe hK
    (fun s => hν (projIcc a b hab (s : ℝ)))
  have hsub : Icc c d ×ˢ K ⊆ Icc c₀ d₀ ×ˢ K := by
    intro z hz
    exact ⟨⟨hc.trans hz.1.1, hz.1.2.trans hd⟩, hz.2⟩
  exact measure_mono_null (compl_subset_compl.mpr hsub) hconc

/-- The actual product kernels and varying stationary occupations satisfy
one common-observable oscillation estimate. Its eventual index is chosen from
the fixed time-space compact and the observable, before each input measure. -/
theorem eventually_stationary_product_kernel_oscillation
    {F : Type*} [NormedAddCommGroup F]
    {a b c₀ d₀ : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E))
    {K : Set E} (hK : IsCompact K)
    (hν : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0)
    {c d : ℕ → ℝ} (hcd : ∀ n, c n ≤ d n)
    (hc : ∀ n, c₀ ≤ c n) (hd : ∀ n, d n ≤ d₀)
    {χ : ℕ → ℝ → ℝ} {ψ : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hχ : Tendsto (fun n => Function.support (χ n)) atTop (𝓝 0).smallSets)
    (hψ : ∀ n z, ψ n z ≠ 0 → ‖z‖ ≤ r n)
    (hr : Tendsto r atTop (𝓝 0))
    (G : (ℝ × E) →ᵇ F) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ n in atTop,
      let νe : C(Icc (c n) (d n), ProbabilityMeasure E) :=
        ⟨fun s => ν (projIcc a b hab (s : ℝ)),
          ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
      ∀ᵐ x ∂occupationMeasure (hcd n) νe, ∀ y : ℝ × E,
        χ n (y.1 - x.1) * ψ n (y.2 - x.2) ≠ 0 → ‖G x - G y‖ ≤ ω := by
  have hosc := eventually_kernel_oscillation_for_all_concentrated_measures
    ((isCompact_Icc : IsCompact (Icc c₀ d₀)).prod hK)
    (eventually_product_kernel_support_norm_lt hχ hψ hr) G hω
  filter_upwards [hosc] with n hn
  intro νe
  exact hn (occupationMeasure (hcd n) νe)
    (stationary_occupation_common_compact_concentration hab (hcd n) (hc n) (hd n) ν hK hν)

end Occupation

end SpaceTimeHWI.Kinetic

end
