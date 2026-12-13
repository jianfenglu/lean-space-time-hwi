/-
Li--Lu, arXiv:2611.04831v2, Lemma A.8, both parts in one declaration.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Transport.TransportStabilityAssembly

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Paper

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)

/-- Lemma A.8: stability of full transported joint laws and Wasserstein
currents, and strong convergence of the literal density-weighted optimal
displacements. Optimal representatives are constructed and the conclusions
hold for every measurable choice with the stated optimal characterization. -/
theorem transport_stability (σ : ProbabilityMeasure V)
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
      2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Transport.transport_stability_from_original_laws σ hσ2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
