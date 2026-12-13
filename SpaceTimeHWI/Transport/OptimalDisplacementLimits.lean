/-
Constructed physical optimal maps and their actual occupation integral limits.
-/
module

public import SpaceTimeHWI.Transport.OptimalGraphTimeIntegral
public import SpaceTimeHWI.Transport.GraphObservableIntegrability
public import SpaceTimeHWI.Transport.OptimalMapMeasurability

/-!
# Actual displacement integral limits

The source curves construct jointly strongly measurable optimal maps at every
closed-interval time. The spatial projection's finite moments and W2
continuity are derived from the genuine physical `WithLp 2` phase metric.

The literal displacement and its squared norm are quadratic-growth graph
observables. Their integrability under each original occupation law is
proved before Fubini identifies full time-space integrals with the established
graph-observable time limits. Both action convergence and every bounded
continuous vector-test pairing are conclusions. No graph-limit, uniform
moment, or time-integrability premise is substituted for this work.

The target may be singular. Dimension zero and singleton source intervals
are allowed. Conversion to supplied Lebesgue densities and the final strong
weighted L2 conclusion are separate ordinary-provider steps toward source A.8.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (V × V)
local notation "J" => WithLp 2 (P × V)

/-- Actual source curves construct joint optimal maps and give convergence
of their literal displacement pairings and squared displacement integrals.
All integrations use the original occupation laws. -/
theorem exists_measurable_optimal_displacement_integral_limits
    {a b : ℝ} (hab : a ≤ b)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure P)) (ν : C(Icc a b, ProbabilityMeasure P))
    (σ : ProbabilityMeasure V)
    (hνs2 : ∀ n t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(νs n t : Measure P)) < ⊤)
    (hν2 : ∀ t, (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ν t : Measure P)) < ⊤)
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hacs : ∀ n t, ((νs n t).map (fun z => z.fst) : Measure V) ≪ volume)
    (hac : ∀ t, ((ν t).map (fun z => z.fst) : Measure V) ≪ volume)
    (hconts : ∀ n t, Tendsto (fun s => wasserstein 2 (νs n s) (νs n t)) (𝓝 t) (𝓝 0))
    (hcont : ∀ t, Tendsto (fun s => wasserstein 2 (ν s) (ν t)) (𝓝 t) (𝓝 0))
    (hconv : Tendsto (fun n => ⨆ t, wasserstein 2 (νs n t) (ν t)) atTop (𝓝 0)) :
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
      (∀ n, Integrable (fun q : ℝ × P =>
        ‖q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst)‖ ^ 2)
          (Kinetic.occupationMeasure hab (νs n))) ∧
      Integrable (fun q : ℝ × P => ‖q.2.fst - H (projIcc a b hab q.1, q.2.fst)‖ ^ 2)
        (Kinetic.occupationMeasure hab ν) ∧
      Tendsto (fun n => ∫ q, ‖q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst)‖ ^ 2
        ∂Kinetic.occupationMeasure hab (νs n)) atTop
        (𝓝 (∫ q, ‖q.2.fst - H (projIcc a b hab q.1, q.2.fst)‖ ^ 2
          ∂Kinetic.occupationMeasure hab ν)) ∧
      ∀ ψ : ℝ × P → ℝ, Continuous ψ → ∀ L : ℝ≥0, (∀ q, ‖ψ q‖ ≤ L) →
        Integrable (fun q : ℝ × P => ψ q • (q.2.fst - H (projIcc a b hab q.1, q.2.fst)))
          (Kinetic.occupationMeasure hab ν) ∧
        (∀ n, Integrable (fun q : ℝ × P => ψ q • (q.2.fst - Hs n
          (projIcc a b hab q.1, q.2.fst))) (Kinetic.occupationMeasure hab (νs n))) ∧
        Tendsto (fun n => ∫ q, ψ q • (q.2.fst - Hs n (projIcc a b hab q.1, q.2.fst))
          ∂Kinetic.occupationMeasure hab (νs n)) atTop
          (𝓝 (∫ q, ψ q • (q.2.fst - H (projIcc a b hab q.1, q.2.fst))
            ∂Kinetic.occupationMeasure hab ν)) := by
  classical
  let ι := projIcc a b hab
  have hι : Measurable ι := continuous_projIcc.measurable
  have hx : LipschitzWith 1 (fun z : P => z.fst) := by
    intro z w
    simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_fst_le z w
  have hproj (ρ : ProbabilityMeasure P)
      (hρ : (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ρ : Measure P)) < ⊤) :
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(ρ.map (fun z => z.fst) : Measure V)) < ⊤ := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) hx.continuous.measurable]
    exact lt_of_le_of_lt (lintegral_mono fun z =>
      ENNReal.rpow_le_rpow (WithLp.eNorm_fst_le V z) (by norm_num)) hρ
  have hqs2 (n : ℕ) (t : Icc a b) := hproj (νs n t) (hνs2 n t)
  have hq2 (t : Icc a b) := hproj (ν t) (hν2 t)
  have hex (n : ℕ) := exists_stronglyMeasurable_optimal_maps
    (fun t => (νs n t).map (fun z => z.fst)) σ (hqs2 n) hσ2 (hacs n)
    (fun t => tendsto_wasserstein_two_map hx (hconts n t))
  choose Hs hHs hHos using hex
  obtain ⟨H, hH, hHo⟩ := exists_stronglyMeasurable_optimal_maps
    (fun t => (ν t).map (fun z => z.fst)) σ hq2 hσ2 hac
    (fun t => tendsto_wasserstein_two_map hx (hcont t))
  have hHsm (n : ℕ) (t : Icc a b) : Measurable (fun x => Hs n (t, x)) :=
    (hHs n).measurable.comp (measurable_const.prodMk measurable_id)
  have hHm (t : Icc a b) : Measurable (fun x => H (t, x)) :=
    hH.measurable.comp (measurable_const.prodMk measurable_id)
  let N (R : Icc a b × V → V) : ℝ × P → V :=
    fun q => R (ι q.1, q.2.fst)
  let D (R : Icc a b × V → V) : ℝ × P → V :=
    fun q => q.2.fst - N R q
  have hN (R : Icc a b × V → V) (hR : StronglyMeasurable R) :
      StronglyMeasurable (N R) :=
    hR.comp_measurable ((hι.comp measurable_fst).prodMk
      (hx.continuous.measurable.comp measurable_snd))
  have hNp (ω : C(Icc a b, ProbabilityMeasure P))
      (R : Icc a b × V → V) (hR : StronglyMeasurable R)
      (hpR : ∀ t, (ω t |>.map (fun z => z.fst) : Measure V).map (fun x => R (t, x)) = σ)
      (t : ℝ) : (Kinetic.probabilityCurveKernel hab ω t).map (fun z => N R (t, z)) = σ := by
    have hRt : Measurable (fun x => R (ι t, x)) :=
      hR.measurable.comp (measurable_const.prodMk measurable_id)
    exact (Measure.map_map hRt hx.continuous.measurable).symm.trans (hpR (ι t))
  have hdisp : Continuous (fun j : J => j.fst.fst - j.snd) :=
    ((WithLp.continuous_fst 2 V V).comp (WithLp.continuous_fst 2 P V)).sub
      (WithLp.continuous_snd 2 P V)
  let φa : ℝ × J → ℝ := fun q => ‖q.2.fst.fst - q.2.snd‖ ^ 2
  have hφac : Continuous φa := (hdisp.comp continuous_snd).norm.pow 2
  have hφab (t : ℝ) (j : J) : ‖φa (t, j)‖ ≤ ((4 : ℝ≥0) : ℝ) * (1 + ‖j‖ ^ 2) := by
    change ‖‖j.fst.fst - j.snd‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hd := norm_joint_displacement_le_twice_norm j
    have hs := (sq_le_sq₀ (norm_nonneg (j.fst.fst - j.snd)) (by positivity)).mpr hd
    norm_num only [NNReal.coe_ofNat]
    nlinarith
  have hian (n : ℕ) : Integrable (fun q => ‖D (Hs n) q‖ ^ 2)
      (Kinetic.occupationMeasure hab (νs n)) :=
    integrable_graph_observable_on_probability_curve hab (νs n) (hνs2 n) (hconts n)
      σ hσ2 (hN (Hs n) (hHs n))
      (hNp (νs n) (Hs n) (hHs n) (fun t => (hHos n t).1))
      hφac.stronglyMeasurable hφab
  have hia : Integrable (fun q => ‖D H q‖ ^ 2) (Kinetic.occupationMeasure hab ν) :=
    integrable_graph_observable_on_probability_curve hab ν hν2 hcont
      σ hσ2 (hN H hH) (hNp ν H hH (fun t => (hHo t).1)) hφac.stronglyMeasurable hφab
  refine ⟨Hs, H, hHs, hH, hHos, hHo, hian, hia, ?_, ?_⟩
  · have ht := tendsto_integral_optimal_graph_observables
      (volume.restrict (Ioo a b)) ι hι (fun n t => νs n t) (fun t => ν t)
      σ hx hνs2 hν2 hqs2 hq2 hσ2 hacs hac hconts hcont hconv
      hHsm hHm (fun n t => (hHos n t).1) (fun t => (hHo t).1)
      (fun n t => (hHos n t).2) (fun t => (hHo t).2)
      hφac.stronglyMeasurable
      (fun t => hφac.comp (continuous_const.prodMk continuous_id)) hφab
    change Tendsto (fun n => ∫ q, ‖D (Hs n) q‖ ^ 2 ∂Kinetic.occupationMeasure hab (νs n))
      atTop (𝓝 (∫ q, ‖D H q‖ ^ 2 ∂Kinetic.occupationMeasure hab ν))
    simp only [Kinetic.occupationMeasure]
    rw [Measure.integral_compProd hia]
    exact ht.congr' (Eventually.of_forall fun n => (Measure.integral_compProd (hian n)).symm)
  · intro ψ hψ L hL
    let φ : ℝ × J → V := fun q => ψ (q.1, q.2.fst) • (q.2.fst.fst - q.2.snd)
    have hφc : Continuous φ :=
      (hψ.comp (continuous_fst.prodMk ((WithLp.continuous_fst 2 P V).comp continuous_snd))).smul
        (hdisp.comp continuous_snd)
    have hφb (t : ℝ) (j : J) : ‖φ (t, j)‖ ≤ ((2 * L : ℝ≥0) : ℝ) * (1 + ‖j‖ ^ 2) := by
      change ‖ψ (t, j.fst) • (j.fst.fst - j.snd)‖ ≤ _
      rw [norm_smul]
      have hj : ‖j‖ ≤ 1 + ‖j‖ ^ 2 := by nlinarith [sq_nonneg (‖j‖ - (1 / 2 : ℝ))]
      have hd := norm_joint_displacement_le_twice_norm j
      have hb := mul_le_mul (hL (t, j.fst)) hd (norm_nonneg _) L.coe_nonneg
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hj L.coe_nonneg]
    have hipn (n : ℕ) : Integrable (fun q => ψ q • D (Hs n) q)
        (Kinetic.occupationMeasure hab (νs n)) :=
      integrable_graph_observable_on_probability_curve hab (νs n) (hνs2 n) (hconts n)
        σ hσ2 (hN (Hs n) (hHs n))
        (hNp (νs n) (Hs n) (hHs n) (fun t => (hHos n t).1))
        hφc.stronglyMeasurable hφb
    have hip : Integrable (fun q => ψ q • D H q) (Kinetic.occupationMeasure hab ν) :=
      integrable_graph_observable_on_probability_curve hab ν hν2 hcont
        σ hσ2 (hN H hH) (hNp ν H hH (fun t => (hHo t).1)) hφc.stronglyMeasurable hφb
    refine ⟨hip, hipn, ?_⟩
    have ht := tendsto_integral_optimal_graph_observables
      (volume.restrict (Ioo a b)) ι hι (fun n t => νs n t) (fun t => ν t)
      σ hx hνs2 hν2 hqs2 hq2 hσ2 hacs hac hconts hcont hconv
      hHsm hHm (fun n t => (hHos n t).1) (fun t => (hHo t).1)
      (fun n t => (hHos n t).2) (fun t => (hHo t).2)
      hφc.stronglyMeasurable
      (fun t => hφc.comp (continuous_const.prodMk continuous_id)) hφb
    change Tendsto (fun n => ∫ q, ψ q • D (Hs n) q ∂Kinetic.occupationMeasure hab (νs n))
      atTop (𝓝 (∫ q, ψ q • D H q ∂Kinetic.occupationMeasure hab ν))
    simp only [Kinetic.occupationMeasure]
    rw [Measure.integral_compProd hip]
    exact ht.congr' (Eventually.of_forall fun n => (Measure.integral_compProd (hipn n)).symm)

end SpaceTimeHWI.Transport
end
