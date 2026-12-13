/-
Constructed optimal maps and literal weighted strong L2 convergence.
-/
module

public import SpaceTimeHWI.Transport.OptimalDisplacementLimits
public import SpaceTimeHWI.Transport.PhaseDensity
public import SpaceTimeHWI.Kinetic.OccupationDensityAE
public import SpaceTimeHWI.Analysis.DensityWeightedConvergence

/-!
# Actual weighted displacement convergence

The narrowly continuous physical phase laws have finite second moments and
are continuous in W2. Their uniformly converging sequence and original
Lebesgue densities supply every input to the construction. Spatial absolute
continuity is derived from the actual canonical phase volume. Joint optimal
maps are constructed, including at both endpoints of the closed interval.

The supplied densities need only the almost-everywhere measurability inherent
in their genuine L1 convergence. Their actual kernel occupation measures are
identified with the corresponding joint densities. Original-law action and
compact-test pairing limits then give literal square-root-weighted strong
L2 convergence. No uniform moment, selected joint-map, graph-limit, or
normalized-field conclusion is inserted among the source inputs.

This ordinary provider supplies the time-dependent part of Lemma A.8. A
complete exact source interface must also include its fixed-time joint-law
and current conclusions, and undergo independent author-approved freezing.
-/

public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)

/-- The actual source laws and Lebesgue densities construct jointly
measurable optimal maps and imply strong convergence of the literal
square-root-weighted displacements. No graph, action, distributional,
uniform-moment, or raw joint-density measurability conclusion is assumed. -/
theorem exists_optimal_maps_weighted_l2_convergence
    {a b : ℝ} (hab : a ≤ b)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure P)) (ν : C(Icc a b, ProbabilityMeasure P))
    (σ : ProbabilityMeasure V)
    (hνs2 : ∀ n t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(νs n t : Measure P)) < ⊤)
    (hν2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hconts : ∀ n t, Tendsto (fun s => wasserstein 2 (νs n s) (νs n t)) (𝓝 t) (𝓝 0))
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0))
    (hconv : Tendsto (fun n => ⨆ t, wasserstein 2 (νs n t) (ν t)) atTop (𝓝 0))
    {ρs : ℕ → ℝ × P → ℝ} {ρ : ℝ × P → ℝ}
    (hρs : ∀ n, Integrable (ρs n) ((volume.restrict (Ioo a b)).prod volume))
    (hρ : Integrable ρ ((volume.restrict (Ioo a b)).prod volume))
    (hρs0 : ∀ n (t : Icc a b), ∀ᵐ z ∂volume, 0 ≤ ρs n (t, z))
    (hρ0 : ∀ t : Icc a b, ∀ᵐ z ∂volume, 0 ≤ ρ (t, z))
    (hlaws : ∀ n (t : Icc a b), (νs n t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρs n (t, z))))
    (hlaw : ∀ t : Icc a b, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))))
    (hρconv : Tendsto (fun n => (hρs n).toL1 (ρs n)) atTop (𝓝 (hρ.toL1 ρ))) :
    ∃ Hs : ℕ → Icc a b × V → V, ∃ H : Icc a b × V → V,
      (∀ n, StronglyMeasurable (Hs n)) ∧ StronglyMeasurable H ∧
      (∀ n t, ((νs n t).map (fun z => z.fst) : Measure V).map (fun x => Hs n (t, x)) = σ ∧
        (∫⁻ x, edist x (Hs n (t, x)) ^ (2 : ℝ)
          ∂((νs n t).map (fun z => z.fst) : Measure V)) =
            transportCost 2 ((νs n t).map (fun z => z.fst)) σ) ∧
      (∀ t, ((ν t).map (fun z => z.fst) : Measure V).map (fun x => H (t, x)) = σ ∧
        (∫⁻ x, edist x (H (t, x)) ^ (2 : ℝ)
          ∂((ν t).map (fun z => z.fst) : Measure V)) =
            transportCost 2 ((ν t).map (fun z => z.fst)) σ) ∧
      (∀ n, MemLp (fun q : ℝ × P => Real.sqrt (ρs n q) •
        (q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst))) 2
          ((volume.restrict (Ioo a b)).prod volume)) ∧
      MemLp (fun q : ℝ × P => Real.sqrt (ρ q) •
        (q.2.fst - H (projIcc a b hab q.1, q.2.fst))) 2
          ((volume.restrict (Ioo a b)).prod volume) ∧
      Tendsto (fun n => eLpNorm (fun q : ℝ × P =>
        Real.sqrt (ρs n q) • (q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst)) -
          Real.sqrt (ρ q) • (q.2.fst - H (projIcc a b hab q.1, q.2.fst)))
        2 ((volume.restrict (Ioo a b)).prod volume)) atTop (𝓝 0) := by
  have hacs (n : ℕ) (t : Icc a b) :
      ((νs n t).map (fun z => z.fst) : Measure V) ≪ volume := by
    apply spatial_marginal_absolutelyContinuous_of_phase
    rw [hlaws n t]
    exact withDensity_absolutelyContinuous _ _
  have hac (t : Icc a b) : ((ν t).map (fun z => z.fst) : Measure V) ≪ volume := by
    apply spatial_marginal_absolutelyContinuous_of_phase
    rw [hlaw t]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨Hs, H, hHs, hH, hHos, hHo, his, hi, ha, hd⟩ :=
    exists_measurable_optimal_displacement_integral_limits hab νs ν σ
      hνs2 hν2 hσ2 hacs hac hconts hcont hconv
  let μ : Measure (ℝ × P) := (volume.restrict (Ioo a b)).prod volume
  have hms (n : ℕ) : Kinetic.occupationMeasure hab (νs n) =
      μ.withDensity (fun q => ENNReal.ofReal (ρs n q)) :=
    Kinetic.occupationMeasure_eq_withDensity_prod_of_aemeasurable
      hab (νs n) volume (hρs n).aemeasurable (hlaws n)
  have hm : Kinetic.occupationMeasure hab ν =
      μ.withDensity (fun q => ENNReal.ofReal (ρ q)) :=
    Kinetic.occupationMeasure_eq_withDensity_prod_of_aemeasurable
      hab ν volume hρ.aemeasurable hlaw
  have hpos (r : ℝ × P → ℝ) (hr : Integrable r μ)
      (hr0 : ∀ t : Icc a b, ∀ᵐ z ∂volume, 0 ≤ r (t, z)) :
      ∀ᵐ q ∂μ, 0 ≤ r q := by
    apply Kinetic.ae_nonneg_prod_of_slices hr.aemeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hr0 ⟨t, Ioo_subset_Icc_self ht⟩
  have hD (R : Icc a b × V → V) (hR : StronglyMeasurable R) :
      StronglyMeasurable (fun q : ℝ × P => q.2.fst - R (projIcc a b hab q.1, q.2.fst)) :=
    (((WithLp.continuous_fst 2 V V).comp continuous_snd).stronglyMeasurable).sub
      (hR.comp_measurable ((continuous_projIcc.measurable.comp measurable_fst).prodMk
        ((WithLp.continuous_fst 2 V V).measurable.comp measurable_snd)))
  have his' (n : ℕ) : Integrable (fun q : ℝ × P =>
      ‖q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst)‖ ^ 2)
        (μ.withDensity (fun q => ENNReal.ofReal (ρs n q))) := by
    simpa only [hms n] using his n
  have hi' : Integrable (fun q : ℝ × P =>
      ‖q.2.fst - H (projIcc a b hab q.1, q.2.fst)‖ ^ 2)
        (μ.withDensity (fun q => ENNReal.ofReal (ρ q))) := by
    simpa only [hm] using hi
  have ha' : Tendsto (fun n => ∫ q, ‖q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst)‖ ^ 2
      ∂μ.withDensity (fun q => ENNReal.ofReal (ρs n q))) atTop
        (𝓝 (∫ q, ‖q.2.fst - H (projIcc a b hab q.1, q.2.fst)‖ ^ 2
          ∂μ.withDensity (fun q => ENNReal.ofReal (ρ q)))) := by
    simpa only [hms, hm] using ha
  have hd' (ψ : ℝ × P → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      Tendsto (fun n => ∫ q, ψ q • (q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst))
        ∂μ.withDensity (fun q => ENNReal.ofReal (ρs n q))) atTop
          (𝓝 (∫ q, ψ q • (q.2.fst - H (projIcc a b hab q.1, q.2.fst))
            ∂μ.withDensity (fun q => ENNReal.ofReal (ρ q)))) := by
    obtain ⟨M, hM⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    let L : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
    have hL (q : ℝ × P) : ‖ψ q‖ ≤ L :=
      (hM (Set.mem_range_self q)).trans (le_max_right _ _)
    simpa only [hms, hm] using (hd ψ hψ.continuous L hL).2.2
  have hstrong := Analysis.weighted_displacements_of_density_law_integral_limits
    hρs hρ (fun n => hpos (ρs n) (hρs n) (hρs0 n)) (hpos ρ hρ hρ0) hρconv
    (fun n => (hD (Hs n) (hHs n)).aestronglyMeasurable) (hD H hH).aestronglyMeasurable
    his' hi' ha' hd'
  exact ⟨Hs, H, hHs, hH, hHos, hHo, hstrong⟩

end SpaceTimeHWI.Transport
end
