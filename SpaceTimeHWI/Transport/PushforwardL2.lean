/-
Actual common-law couplings and Wasserstein bounds from L2 convergence.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-!
# Coupling two images of the same probability law

The joint law is the actual pushforward by the pair of measurable maps. Its
marginals give the Wasserstein bound without a pre-existing optimal plan or
finite-moment premise. The distance and L2 norm keep their extended values.

The ambient metric is explicit. Source phase-space applications must use the
Euclidean product carrier, such as `WithLp 2`, for the physical phase cost.
No probability law on controlled trajectories is constructed here.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

/-- The paired image of one probability law is a genuine coupling of its two
separate images. Measurability is proved data for both pushforwards. -/
theorem isCoupling_map_pair {α E F : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [MeasurableSpace F] (μ : ProbabilityMeasure α)
    {f : α → E} {g : α → F} (hf : Measurable f) (hg : Measurable g) :
    IsCoupling (μ.map f) (μ.map g) (μ.map (fun x => (f x, g x))) := by
  refine ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (hf.prodMk hg)]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd (hf.prodMk hg)]
    rfl

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The actual common-law coupling bounds the quadratic transport cost,
including infinite costs. -/
theorem transportCost_two_map_le_lintegral (μ : ProbabilityMeasure α)
    {f g : α → E} (hf : Measurable f) (hg : Measurable g) :
    transportCost 2 (μ.map f) (μ.map g) ≤
      ∫⁻ x, ‖f x - g x‖ₑ ^ 2 ∂(μ : Measure α) := by
  have h := transportCost_le_of_isCoupling (p := 2) (isCoupling_map_pair μ hf hg)
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (by fun_prop) (hf.prodMk hg)] at h
  simpa only [eDist_eq_eNorm_sub, ENNReal.rpow_two] using h

/-- The Wasserstein distance of two images is at most their actual L2
difference under the common law. No finiteness assumption is needed. -/
theorem wasserstein_two_map_le_eLpNorm (μ : ProbabilityMeasure α)
    {f g : α → E} (hf : Measurable f) (hg : Measurable g) :
    wasserstein 2 (μ.map f) (μ.map g) ≤
      eLpNorm (fun x => f x - g x) 2 (μ : Measure α) := by
  have h := wasserstein_le_of_isCoupling (p := 2) (by norm_num)
    (isCoupling_map_pair μ hf hg)
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (by fun_prop) (hf.prodMk hg)] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x => f x - g x) (p := 2)
    (by norm_num) (by norm_num)
    ((hf.sub hg).aestronglyMeasurable)]
  simpa only [ENNReal.toReal_ofNat, eDist_eq_eNorm_sub] using h

/-- An actual L2 random variable gives a finite second moment of its image
law, through the pushforward integral identity. -/
theorem memLp_id_map_two (μ : ProbabilityMeasure α) {f : α → E}
    (hf : Measurable f) (hmem : MemLp f 2 (μ : Measure α)) :
    MemLp id 2 (μ.map f : Measure E) := by
  exact (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).2 hmem

/-- Actual L2 convergence under a common probability law gives Wasserstein
convergence of the image laws along the same filter. -/
theorem tendsto_wasserstein_two_map_of_eLpNorm {ι : Type*} {l : Filter ι}
    (μ : ProbabilityMeasure α) {f : ι → α → E} {g : α → E}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (h : Tendsto (fun i => eLpNorm (fun x => f i x - g x) 2 (μ : Measure α))
      l (𝓝 0)) :
    Tendsto (fun i => wasserstein 2 (μ.map (f i)) (μ.map g)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun i => wasserstein_two_map_le_eLpNorm μ (hf i) hg)

end SpaceTimeHWI.Transport

end
