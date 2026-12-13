/-
Complete transport-stability assembly from the actual source laws.
-/
module

public import SpaceTimeHWI.Transport.OptimalCurrentJoint
public import SpaceTimeHWI.Transport.OptimalDisplacementRepresentative

public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)

/-- Full transport stability from the original phase laws and densities,
including construction of optimal representatives and independence of
all conclusions from their measurable choices. -/
theorem transport_stability_from_original_laws (σ : ProbabilityMeasure V)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤) :
    (∀ (νs : ℕ → ProbabilityMeasure P) (ν : ProbabilityMeasure P)
      (_hνs2 : ∀ n, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(νs n : Measure P)) < ⊤)
      (_hν2 : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν : Measure P)) < ⊤)
      (_hacs : ∀ n, ((νs n).map (fun z => z.fst) : Measure V) ≪ volume)
      (_hac : (ν.map (fun z => z.fst) : Measure V) ≪ volume)
      (_hconv : Tendsto (fun n => wasserstein 2 (νs n) ν) atTop (𝓝 0)),
      ∃ Ts : ℕ → V → V, ∃ T : V → V,
        (∀ n, Measurable (Ts n)) ∧ Measurable T ∧
        (∀ n, ((νs n).map (fun z => z.fst) : Measure V).map (Ts n) = σ ∧
          (∫⁻ x, edist x (Ts n x) ^ (2 : ℝ)
            ∂((νs n).map (fun z => z.fst) : Measure V)) =
              transportCost 2 ((νs n).map (fun z => z.fst)) σ) ∧
        ((ν.map (fun z => z.fst) : Measure V).map T = σ ∧
          (∫⁻ x, edist x (T x) ^ (2 : ℝ)
            ∂(ν.map (fun z => z.fst) : Measure V)) =
              transportCost 2 (ν.map (fun z => z.fst)) σ) ∧
        ∀ (Ss : ℕ → V → V) (S : V → V)
          (_hSs : ∀ n, Measurable (Ss n)) (_hS : Measurable S)
          (_hops : ∀ n, ((νs n).map (fun z => z.fst) : Measure V).map (Ss n) = σ ∧
            (∫⁻ x, edist x (Ss n x) ^ (2 : ℝ)
              ∂((νs n).map (fun z => z.fst) : Measure V)) =
                transportCost 2 ((νs n).map (fun z => z.fst)) σ)
          (_hop : (ν.map (fun z => z.fst) : Measure V).map S = σ ∧
            (∫⁻ x, edist x (S x) ^ (2 : ℝ)
              ∂(ν.map (fun z => z.fst) : Measure V)) =
                transportCost 2 (ν.map (fun z => z.fst)) σ),
          Tendsto (fun n => wasserstein 2
            ((νs n).map (fun z => WithLp.toLp 2 (z, Ss n z.fst)))
            (ν.map (fun z => WithLp.toLp 2 (z, S z.fst)))) atTop (𝓝 0) ∧
          (∀ n, Integrable (fun z : P => inner ℝ z.snd (z.fst - Ss n z.fst))
            (νs n : Measure P)) ∧
          Integrable (fun z : P => inner ℝ z.snd (z.fst - S z.fst)) (ν : Measure P) ∧
          Tendsto (fun n => ∫ z : P, inner ℝ z.snd (z.fst - Ss n z.fst) ∂(νs n : Measure P))
            atTop (𝓝 (∫ z : P, inner ℝ z.snd (z.fst - S z.fst) ∂(ν : Measure P)))) ∧
    (∀
    (T : ℝ) (hT : 0 ≤ T)
    (νs : ℕ → C(Icc 0 T, ProbabilityMeasure P)) (ν : C(Icc 0 T, ProbabilityMeasure P))
    (_hνs2 : ∀ n t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(νs n t : Measure P)) < ⊤)
    (_hν2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P)) < ⊤)
    (_hconts : ∀ n t, Tendsto (fun s => wasserstein 2 (νs n s) (νs n t)) (𝓝 t) (𝓝 0))
    (_hcont : ∀ t, Tendsto (fun s => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0))
    (_hconv : Tendsto (fun n => ⨆ t, wasserstein 2 (νs n t) (ν t)) atTop (𝓝 0))
    {ρs : ℕ → ℝ × P → ℝ} {ρ : ℝ × P → ℝ}
    (hρs : ∀ n, Integrable (ρs n) ((volume.restrict (Ioo 0 T)).prod volume))
    (hρ : Integrable ρ ((volume.restrict (Ioo 0 T)).prod volume))
    (_hρs0 : ∀ n (t : Icc 0 T), ∀ᵐ z ∂volume, 0 ≤ ρs n (t, z))
    (_hρ0 : ∀ t : Icc 0 T, ∀ᵐ z ∂volume, 0 ≤ ρ (t, z))
    (_hlaws : ∀ n (t : Icc 0 T), (νs n t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρs n (t, z))))
    (_hlaw : ∀ t : Icc 0 T, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))))
    (_hρconv : Tendsto (fun n => (hρs n).toL1 (ρs n)) atTop (𝓝 (hρ.toL1 ρ))),
    ∃ Hs : ℕ → Icc 0 T × V → V, ∃ H : Icc 0 T × V → V,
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
        (q.2.fst - Hs n (projIcc 0 T hT q.1, q.2.fst))) 2
          ((volume.restrict (Ioo 0 T)).prod volume)) ∧
      MemLp (fun q : ℝ × P => Real.sqrt (ρ q) •
        (q.2.fst - H (projIcc 0 T hT q.1, q.2.fst))) 2
          ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Tendsto (fun n => eLpNorm (fun q : ℝ × P =>
        Real.sqrt (ρs n q) • (q.2.fst - Hs n (projIcc 0 T hT q.1, q.2.fst)) -
          Real.sqrt (ρ q) • (q.2.fst - H (projIcc 0 T hT q.1, q.2.fst)))
        2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) ∧
      ∀
    (Ss : ℕ → Icc 0 T × V → V) (S : Icc 0 T × V → V)
    (_hSs : ∀ n, StronglyMeasurable (Ss n)) (_hS : StronglyMeasurable S)
    (_hops : ∀ n t, ((νs n t).map (fun z => z.fst) : Measure V).map (fun x => Ss n (t, x)) = σ ∧
      (∫⁻ x, edist x (Ss n (t, x)) ^ (2 : ℝ)
        ∂((νs n t).map (fun z => z.fst) : Measure V)) =
          transportCost 2 ((νs n t).map (fun z => z.fst)) σ)
    (_hop : ∀ t, ((ν t).map (fun z => z.fst) : Measure V).map (fun x => S (t, x)) = σ ∧
      (∫⁻ x, edist x (S (t, x)) ^ (2 : ℝ)
        ∂((ν t).map (fun z => z.fst) : Measure V)) =
          transportCost 2 ((ν t).map (fun z => z.fst)) σ),
    (∀ n, MemLp (fun q : ℝ × P => Real.sqrt (ρs n q) •
      (q.2.fst - Ss n (projIcc 0 T hT q.1, q.2.fst))) 2
        ((volume.restrict (Ioo 0 T)).prod volume)) ∧
    MemLp (fun q : ℝ × P => Real.sqrt (ρ q) •
      (q.2.fst - S (projIcc 0 T hT q.1, q.2.fst))) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
    Tendsto (fun n => eLpNorm (fun q : ℝ × P =>
      Real.sqrt (ρs n q) • (q.2.fst - Ss n (projIcc 0 T hT q.1, q.2.fst)) -
        Real.sqrt (ρ q) • (q.2.fst - S (projIcc 0 T hT q.1, q.2.fst)))
      2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0)) := by
  constructor
  · intro νs ν hνs2 hν2 hacs hac hconv
    have hx : LipschitzWith 1 (fun z : P => z.fst) := by
      intro z w
      simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_fst_le z w
    have hq2 (η : ProbabilityMeasure P)
        (hη : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(η : Measure P)) < ⊤) :
        (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(η.map (fun z => z.fst) : Measure V)) < ⊤ := by
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) hx.continuous.measurable]
      exact lt_of_le_of_lt (lintegral_mono fun z =>
        ENNReal.rpow_le_rpow (WithLp.eNorm_fst_le V z) (by norm_num)) hη
    have hex (n : ℕ) := exists_optimal_map_ae_unique
      ((νs n).map (fun z => z.fst)) σ (hq2 (νs n) (hνs2 n)) hσ2 (hacs n)
    choose Ts hTs hps hos _huniq using hex
    obtain ⟨T, hT, hp, ho, _huniq⟩ := exists_optimal_map_ae_unique
      (ν.map (fun z => z.fst)) σ (hq2 ν hν2) hσ2 hac
    refine ⟨Ts, T, hTs, hT, (fun n => ⟨hps n, hos n⟩), ⟨hp, ho⟩, ?_⟩
    intro Ss S hSs hS hops hop
    exact tendsto_joint_and_current_of_optimal_maps σ hνs2 hν2 hσ2 hac hconv
      hSs hS (fun n => (hops n).1) hop.1 (fun n => (hops n).2) hop.2
  · intro T hT νs ν hνs2 hν2 hconts hcont hconv ρs ρ hρs hρ hρs0 hρ0 hlaws hlaw hρconv
    obtain ⟨Hs, H, hHs, hH, hHos, hHo, hQs, hQ, ht⟩ :=
      exists_optimal_maps_weighted_l2_convergence hT νs ν σ hνs2 hν2 hσ2 hconts hcont hconv
        hρs hρ hρs0 hρ0 hlaws hlaw hρconv
    refine ⟨Hs, H, hHs, hH, hHos, hHo, hQs, hQ, ht, ?_⟩
    intro Ss S hSs hS hops hop
    exact weighted_l2_convergence_of_optimal_map_families
      hT νs ν σ hνs2 hν2 hσ2 hconts hcont hconv hρs hρ hρs0 hρ0 hlaws hlaw hρconv
      hSs hS hops hop

end SpaceTimeHWI.Transport
end
