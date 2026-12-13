/-
Representative independence of actual weighted optimal displacements.
-/
module

public import SpaceTimeHWI.Transport.OptimalDisplacementWeighted

/-!
# Measurable representatives of optimal displacement fields

Slice uniqueness is only under the actual spatial law. Kernel Fubini lifts
that uniqueness to the actual occupation measure; the exact supplied density
then yields equality of the literal square-root-weighted fields under
space-time Lebesgue measure. No assertion identifies the bare maps on vacuum.

The constructed strong limit therefore holds for every jointly measurable
family of actual optimal representatives. Joint measurability of at least
one family and all its closed-time optimality properties are established by
the preceding construction, rather than assumed as a source existence claim.
-/

public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)

/-- Any two jointly measurable families of actual optimal maps yield the
same literal square-root-weighted displacement in the original Lebesgue
space-time measure. The unweighted maps are compared only under the
original occupation law; vacuum is removed by the square-root weight. -/
theorem ae_eq_weighted_displacements_of_optimal_maps
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure P))
    (σ : ProbabilityMeasure V)
    (hν2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {ρ : ℝ × P → ℝ}
    (hρ : AEMeasurable ρ ((volume.restrict (Ioo a b)).prod volume))
    (hlaw : ∀ t : Icc a b, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))))
    {H S : Icc a b × V → V} (hH : StronglyMeasurable H) (hS : StronglyMeasurable S)
    (hpH : ∀ t, ((ν t).map (fun z => z.fst) : Measure V).map (fun x => H (t, x)) = σ)
    (hpS : ∀ t, ((ν t).map (fun z => z.fst) : Measure V).map (fun x => S (t, x)) = σ)
    (hoH : ∀ t, (∫⁻ x, edist x (H (t, x)) ^ (2 : ℝ)
      ∂((ν t).map (fun z => z.fst) : Measure V)) =
        transportCost 2 ((ν t).map (fun z => z.fst)) σ)
    (hoS : ∀ t, (∫⁻ x, edist x (S (t, x)) ^ (2 : ℝ)
      ∂((ν t).map (fun z => z.fst) : Measure V)) =
        transportCost 2 ((ν t).map (fun z => z.fst)) σ) :
    (fun q : ℝ × P => Real.sqrt (ρ q) • (q.2.fst - H (projIcc a b hab q.1, q.2.fst)))
      =ᵐ[(volume.restrict (Ioo a b)).prod volume]
        fun q : ℝ × P => Real.sqrt (ρ q) • (q.2.fst - S (projIcc a b hab q.1, q.2.fst)) := by
  have hx : LipschitzWith 1 (fun z : P => z.fst) := by
    intro z w
    simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_fst_le z w
  have hslice (t : Icc a b) : (fun x => H (t, x)) =ᵐ[((ν t).map (fun z => z.fst) : Measure V)]
      fun x => S (t, x) := by
    have hq2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ)
        ∂((ν t).map (fun z => z.fst) : Measure V)) < ⊤ := by
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) hx.continuous.measurable]
      exact lt_of_le_of_lt (lintegral_mono fun z =>
        ENNReal.rpow_le_rpow (WithLp.eNorm_fst_le V z) (by norm_num)) (hν2 t)
    have hac : ((ν t).map (fun z => z.fst) : Measure V) ≪ volume := by
      apply spatial_marginal_absolutelyContinuous_of_phase
      rw [hlaw t]
      exact withDensity_absolutelyContinuous _ _
    obtain ⟨T, _hmT, _hpT, _hoT, huniq⟩ :=
      exists_optimal_map_ae_unique ((ν t).map (fun z => z.fst)) σ hq2 hσ2 hac
    exact (huniq (fun x => H (t, x))
      (hH.measurable.comp (measurable_const.prodMk measurable_id)) (hpH t) (hoH t)).trans
        (huniq (fun x => S (t, x))
          (hS.measurable.comp (measurable_const.prodMk measurable_id)) (hpS t) (hoS t)).symm
  have hM (R : Icc a b × V → V) (hR : StronglyMeasurable R) :
      Measurable (fun q : ℝ × P => R (projIcc a b hab q.1, q.2.fst)) :=
    hR.measurable.comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk
      (hx.continuous.measurable.comp measurable_snd))
  have heq : (fun q : ℝ × P => H (projIcc a b hab q.1, q.2.fst))
      =ᵐ[Kinetic.occupationMeasure hab ν]
        fun q : ℝ × P => S (projIcc a b hab q.1, q.2.fst) := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hM H hH) (hM S hS))
    filter_upwards with t
    exact ae_of_ae_map hx.continuous.measurable.aemeasurable (hslice (projIcc a b hab t))
  rw [Kinetic.occupationMeasure_eq_withDensity_prod_of_aemeasurable hab ν volume hρ hlaw] at heq
  have heq' := (ae_withDensity_iff' hρ.ennreal_ofReal).mp heq
  filter_upwards [heq'] with q hq
  by_cases hpos : 0 < ρ q
  · rw [hq (ENNReal.ofReal_pos.mpr hpos).ne']
  · simp only [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hpos), zero_smul]


/-- Every jointly measurable choice of the actual optimal maps has the
same strong weighted limit; existence of such a choice is proved separately
from the identical original law and density hypotheses. -/
theorem weighted_l2_convergence_of_optimal_map_families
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
    (hρconv : Tendsto (fun n => (hρs n).toL1 (ρs n)) atTop (𝓝 (hρ.toL1 ρ)))
    {Ss : ℕ → Icc a b × V → V} {S : Icc a b × V → V}
    (hSs : ∀ n, StronglyMeasurable (Ss n)) (hS : StronglyMeasurable S)
    (hops : ∀ n t, ((νs n t).map (fun z => z.fst) : Measure V).map (fun x => Ss n (t, x)) = σ ∧
      (∫⁻ x, edist x (Ss n (t, x)) ^ (2 : ℝ)
        ∂((νs n t).map (fun z => z.fst) : Measure V)) =
          transportCost 2 ((νs n t).map (fun z => z.fst)) σ)
    (hop : ∀ t, ((ν t).map (fun z => z.fst) : Measure V).map (fun x => S (t, x)) = σ ∧
      (∫⁻ x, edist x (S (t, x)) ^ (2 : ℝ)
        ∂((ν t).map (fun z => z.fst) : Measure V)) =
          transportCost 2 ((ν t).map (fun z => z.fst)) σ) :
    (∀ n, MemLp (fun q : ℝ × P => Real.sqrt (ρs n q) •
      (q.2.fst - Ss n (projIcc a b hab q.1, q.2.fst))) 2
        ((volume.restrict (Ioo a b)).prod volume)) ∧
    MemLp (fun q : ℝ × P => Real.sqrt (ρ q) •
      (q.2.fst - S (projIcc a b hab q.1, q.2.fst))) 2
        ((volume.restrict (Ioo a b)).prod volume) ∧
    Tendsto (fun n => eLpNorm (fun q : ℝ × P =>
      Real.sqrt (ρs n q) • (q.2.fst - Ss n (projIcc a b hab q.1, q.2.fst)) -
        Real.sqrt (ρ q) • (q.2.fst - S (projIcc a b hab q.1, q.2.fst)))
      2 ((volume.restrict (Ioo a b)).prod volume)) atTop (𝓝 0) := by
  obtain ⟨Hs, H, hHs, hH, hHos, hHo, hQs, hQ, ht⟩ :=
    exists_optimal_maps_weighted_l2_convergence hab νs ν σ hνs2 hν2 hσ2 hconts hcont hconv
      hρs hρ hρs0 hρ0 hlaws hlaw hρconv
  have heqs (n : ℕ) := ae_eq_weighted_displacements_of_optimal_maps
    hab (νs n) σ (hνs2 n) hσ2 (hρs n).aemeasurable (hlaws n) (hHs n) (hSs n)
      (fun t => (hHos n t).1) (fun t => (hops n t).1)
      (fun t => (hHos n t).2) (fun t => (hops n t).2)
  have heq := ae_eq_weighted_displacements_of_optimal_maps
    hab ν σ hν2 hσ2 hρ.aemeasurable hlaw hH hS
      (fun t => (hHo t).1) (fun t => (hop t).1)
      (fun t => (hHo t).2) (fun t => (hop t).2)
  refine ⟨fun n => (memLp_congr_ae (heqs n)).mp (hQs n), (memLp_congr_ae heq).mp hQ, ?_⟩
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    simpa only [Pi.sub_def] using (eLpNorm_congr_ae (p := 2) ((heqs n).sub heq))

end SpaceTimeHWI.Transport
end
