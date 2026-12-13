/-
Actual transport contraction under measurable Lipschitz pushforwards.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Existence
import Mathlib.Tactic.NormNum

/-!
# Lipschitz maps of the actual Wasserstein laws

The first result pushes an actual coupling through two measurable maps.
An actual optimal source coupling then proves the quadratic cost and W2
contraction inequalities. Extended values are retained throughout, including
the zero Lipschitz constant and infinite original transport cost.

These ordinary providers support spatial projection and the transport
stability argument. They do not assume or assert stability of optimal maps.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.Existence

namespace SpaceTimeHWI.Transport

/-- The product map pushes a genuine coupling to a genuine coupling of
the actual marginal pushforwards. -/
theorem isCoupling_map_prod {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)} (hπ : IsCoupling μ ν π)
    {f : X → Z} {g : Y → W} (hf : Measurable f) (hg : Measurable g) :
    IsCoupling (μ.map f) (ν.map g)
      (π.map (fun p : X × Y => (f p.1, g p.2))) := by
  have hfg : Measurable (fun p : X × Y => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  constructor
  · change (μ : Measure X).map f =
      ((π : Measure (X × Y)).map (fun p => (f p.1, g p.2))).map Prod.fst
    rw [Measure.map_map measurable_fst hfg, hπ.1, Measure.map_map hf measurable_fst]
    rfl
  · change (ν : Measure Y).map g =
      ((π : Measure (X × Y)).map (fun p => (f p.1, g p.2))).map Prod.snd
    rw [Measure.map_map measurable_snd hfg, hπ.2, Measure.map_map hg measurable_snd]
    rfl

variable {X Y : Type*} [MetricSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A K-Lipschitz map contracts the actual quadratic optimal cost by K².
No finite-moment premise is needed for this extended-valued inequality. -/
theorem transportCost_two_map_le {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) (μ ν : ProbabilityMeasure X) :
    transportCost 2 (μ.map f) (ν.map f) ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * transportCost 2 μ ν := by
  obtain ⟨π, hπ, hcost⟩ := exists_isCoupling_lintegral_eq_transportCost 2 μ ν
  have hm := hf.continuous.measurable
  have hmprod : Measurable (fun z : X × X => (f z.1, f z.2)) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have hmap := isCoupling_map_prod hπ hm hm
  have hbound := transportCost_le_of_isCoupling (p := 2) hmap
  change transportCost 2 (μ.map f) (ν.map f) ≤
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂((π : Measure (X × X)).map (fun z => (f z.1, f z.2))) at hbound
  rw [lintegral_map ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ))
    hmprod] at hbound
  calc
    transportCost 2 (μ.map f) (ν.map f) ≤
        ∫⁻ z : X × X, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂(π : Measure (X × X)) := hbound
    _ ≤ ∫⁻ z : X × X, ((K : ℝ≥0∞) * edist z.1 z.2) ^ (2 : ℝ)
        ∂(π : Measure (X × X)) :=
      lintegral_mono fun z => ENNReal.rpow_le_rpow (hf.edist_le_mul z.1 z.2) (by norm_num)
    _ = (K : ℝ≥0∞) ^ (2 : ℝ) * transportCost 2 μ ν := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [lintegral_const_mul _ ((measurable_fst.edist measurable_snd).pow_const (2 : ℝ)), hcost]

/-- The actual W2 distance contracts by the Lipschitz constant, including
zero constants and infinite original distances. -/
theorem wasserstein_two_map_le {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) (μ ν : ProbabilityMeasure X) :
    wasserstein 2 (μ.map f) (ν.map f) ≤ (K : ℝ≥0∞) * wasserstein 2 μ ν := by
  unfold wasserstein
  calc
    transportCost 2 (μ.map f) (ν.map f) ^ (1 / (2 : ℝ)) ≤
        ((K : ℝ≥0∞) ^ (2 : ℝ) * transportCost 2 μ ν) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow (transportCost_two_map_le hf μ ν) (by norm_num)
    _ = (K : ℝ≥0∞) * transportCost 2 μ ν ^ (1 / (2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        ← ENNReal.rpow_mul]
      norm_num

/-- W2 convergence is preserved by the actual pushforward under a fixed
Lipschitz map. This applies to the physical spatial and velocity projections. -/
theorem tendsto_wasserstein_two_map {ι : Type*} {l : Filter ι}
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun i => wasserstein 2 (μ i) ν) l (𝓝 0)) :
    Tendsto (fun i => wasserstein 2 ((μ i).map f) (ν.map f)) l (𝓝 0) := by
  have hupper : Tendsto (fun i => (K : ℝ≥0∞) * wasserstein 2 (μ i) ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun i => wasserstein_two_map_le hf (μ i) ν)

end SpaceTimeHWI.Transport

end
