/-
Quadratic Wasserstein bounds from total-variation moment differences and additive
probability-kernel convolutions.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total-variation and convolution Wasserstein bounds

Two elementary coupling bounds on an arbitrary separable Borel normed additive
group (such as `WithLp 2 (V × V)` or `V`):

* `wasserstein_two_sq_le_two_lintegral_norm_sq_sub`: for two probability
  measures with densities `ρ₁, ρ₂` against a common measure `μ`, keeping the
  common part `min ρ₁ ρ₂` on the diagonal and coupling the remainders independently
  gives `W₂(ν₁, ν₂)² ≤ 2 * ∫⁻ x, ‖x‖ₑ ^ 2 * ENNReal.ofReal |ρ₁ x - ρ₂ x| ∂μ`,
  with no finite-moment or integrability assumption.
* `wasserstein_two_add_convolution_le`: pushing forward `ν ⊗ κ` by addition
  gives `W₂((ν ⊗ κ).map (p ↦ p.1 + p.2), ν) ≤ ENNReal.ofReal r` whenever `κ` is
  a.e. supported in the closed ball of radius `r ≥ 0`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

section TVAndConvolution

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Splitting two density-represented probability measures into their common part
`min ρ₁ ρ₂` (coupled on the diagonal) and independent excess remainders bounds
`W₂(ν₁, ν₂)²` by `2 ∫⁻ ‖x‖ₑ² |ρ₁ - ρ₂| dμ` without assuming finite moments. -/
theorem wasserstein_two_sq_le_two_lintegral_norm_sq_sub
    (μ : Measure X) (ν₁ ν₂ : ProbabilityMeasure X) {ρ₁ ρ₂ : X → ℝ}
    (hρ₁m : Measurable ρ₁) (hρ₂m : Measurable ρ₂)
    (hρ₁0 : ∀ᵐ x ∂μ, 0 ≤ ρ₁ x) (hρ₂0 : ∀ᵐ x ∂μ, 0 ≤ ρ₂ x)
    (hν₁ : (ν₁ : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hν₂ : (ν₂ : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (ρ₂ x))) :
    wasserstein 2 ν₁ ν₂ ^ (2 : ℝ) ≤
      2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ₁ x - ρ₂ x| ∂μ := by
  have hrpow : wasserstein 2 ν₁ ν₂ ^ (2 : ℝ) = transportCost 2 ν₁ ν₂ := by
    rw [wasserstein, ← ENNReal.rpow_mul]
    norm_num
  rw [hrpow]
  let m : X → ℝ := fun x => min (ρ₁ x) (ρ₂ x)
  let r₁ : X → ℝ := fun x => ρ₁ x - m x
  let r₂ : X → ℝ := fun x => ρ₂ x - m x
  have hm_m : Measurable m := hρ₁m.min hρ₂m
  have hr₁_m : Measurable r₁ := hρ₁m.sub hm_m
  have hr₂_m : Measurable r₂ := hρ₂m.sub hm_m
  let M : Measure X := μ.withDensity (fun x => ENNReal.ofReal (m x))
  let R₁ : Measure X := μ.withDensity (fun x => ENNReal.ofReal (r₁ x))
  let R₂ : Measure X := μ.withDensity (fun x => ENNReal.ofReal (r₂ x))
  have hm0 : ∀ᵐ x ∂μ, 0 ≤ m x := by
    filter_upwards [hρ₁0, hρ₂0] with x hx₁ hx₂
    exact le_min hx₁ hx₂
  have hr₁0 : ∀ x, 0 ≤ r₁ x := fun x => sub_nonneg.mpr (min_le_left _ _)
  have hr₂0 : ∀ x, 0 ≤ r₂ x := fun x => sub_nonneg.mpr (min_le_right _ _)
  have hdecomp₁ : (ν₁ : Measure X) = M + R₁ := by
    dsimp only [M, R₁]
    rw [hν₁, ← withDensity_add_left hm_m.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hm0] with x hx
    rw [Pi.add_apply, ← ENNReal.ofReal_add hx (hr₁0 x)]
    simp [r₁]
  have hdecomp₂ : (ν₂ : Measure X) = M + R₂ := by
    dsimp only [M, R₂]
    rw [hν₂, ← withDensity_add_left hm_m.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hm0] with x hx
    rw [Pi.add_apply, ← ENNReal.ofReal_add hx (hr₂0 x)]
    simp [r₂]
  have hM_fin : M univ ≠ ⊤ := by
    have hle : M univ ≤ (ν₁ : Measure X) univ := by
      rw [hdecomp₁]
      exact le_self_add
    rw [measure_univ (μ := (ν₁ : Measure X))] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hmass_eq : R₁ univ = R₂ univ := by
    have h1 : M univ + R₁ univ = 1 := by
      simpa only [← add_apply, ← hdecomp₁] using (measure_univ (μ := (ν₁ : Measure X)))
    have h2 : M univ + R₂ univ = 1 := by
      simpa only [← add_apply, ← hdecomp₂] using (measure_univ (μ := (ν₂ : Measure X)))
    exact (ENNReal.add_right_inj hM_fin).mp (h1.trans h2.symm)
  let α : ℝ≥0∞ := R₁ univ
  have hα_fin : α ≠ ⊤ := by
    have hle : α ≤ (ν₁ : Measure X) univ := by
      change R₁ univ ≤ _
      rw [hdecomp₁]
      exact le_add_self
    rw [measure_univ (μ := (ν₁ : Measure X))] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  by_cases hα0 : α = 0
  · have hR₁0 : R₁ = 0 := Measure.measure_univ_eq_zero.mp hα0
    have hR₂0 : R₂ = 0 := Measure.measure_univ_eq_zero.mp (hmass_eq.symm.trans hα0)
    have hEq_meas : (ν₁ : Measure X) = (ν₂ : Measure X) := by
      rw [hdecomp₁, hdecomp₂, hR₁0, hR₂0]
    have hEq : ν₁ = ν₂ := Subtype.ext hEq_meas
    subst hEq
    have hs := wasserstein_self (X := X) (by norm_num : (0 : ℝ) < 2) ν₁
    have htc : transportCost 2 ν₁ ν₁ = 0 := by
      have : wasserstein 2 ν₁ ν₁ ^ (2 : ℝ) = 0 := by rw [hs]; norm_num
      rwa [hrpow] at this
    rw [htc]
    exact bot_le
  · have hR₁_fin : IsFiniteMeasure R₁ := ⟨lt_of_le_of_ne le_top hα_fin⟩
    have hR₂_fin : IsFiniteMeasure R₂ := ⟨by rw [← hmass_eq]; exact lt_of_le_of_ne le_top hα_fin⟩
    let R₁' : Measure X := α⁻¹ • R₁
    let R₂' : Measure X := α⁻¹ • R₂
    have hR₁'_prob : IsProbabilityMeasure R₁' := by
      refine ⟨?_⟩
      change (α⁻¹ • R₁) univ = 1
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hα0 hα_fin
    have hR₂'_prob : IsProbabilityMeasure R₂' := by
      refine ⟨?_⟩
      change (α⁻¹ • R₂) univ = 1
      rw [smul_apply, smul_eq_mul, ← hmass_eq]
      exact ENNReal.inv_mul_cancel hα0 hα_fin
    let π_M : Measure (X × X) := M.map (fun x => (x, x))
    let π_R : Measure (X × X) := α • (R₁'.prod R₂')
    let π_meas : Measure (X × X) := π_M + π_R
    have hdiag_m : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
    have hfst : π_meas.map Prod.fst = (ν₁ : Measure X) := by
      have hfst_M : π_M.map Prod.fst = M := by
        rw [Measure.map_map measurable_fst hdiag_m]
        exact Measure.map_id
      have hfst_R : π_R.map Prod.fst = R₁ := by
        dsimp only [π_R]
        rw [Measure.map_smul, ← Measure.fst, Measure.fst_prod]
        · dsimp only [R₁']
          rw [smul_smul, ENNReal.mul_inv_cancel hα0 hα_fin, one_smul]
        · exact measurable_fst.aemeasurable
      dsimp only [π_meas]
      rw [Measure.map_add _ _ measurable_fst, hfst_M, hfst_R, hdecomp₁]
    have hsnd : π_meas.map Prod.snd = (ν₂ : Measure X) := by
      have hsnd_M : π_M.map Prod.snd = M := by
        rw [Measure.map_map measurable_snd hdiag_m]
        exact Measure.map_id
      have hsnd_R : π_R.map Prod.snd = R₂ := by
        dsimp only [π_R]
        rw [Measure.map_smul, ← Measure.snd, Measure.snd_prod]
        · dsimp only [R₂']
          rw [smul_smul, ENNReal.mul_inv_cancel hα0 hα_fin, one_smul]
        · exact measurable_snd.aemeasurable
      dsimp only [π_meas]
      rw [Measure.map_add _ _ measurable_snd, hsnd_M, hsnd_R, hdecomp₂]
    have hprob : IsProbabilityMeasure π_meas := by
      refine ⟨?_⟩
      have huniv : π_meas univ = (π_meas.map Prod.fst) univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      rw [huniv, hfst, measure_univ]
    let π : ProbabilityMeasure (X × X) := ⟨π_meas, hprob⟩
    have hcoup : IsCoupling ν₁ ν₂ π := ⟨hfst.symm, hsnd.symm⟩
    have hcost := transportCost_le_of_isCoupling (p := 2) hcoup
    refine hcost.trans ?_
    change (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π_M + π_R)) ≤ _
    rw [lintegral_add_measure]
    have hdiag_zero : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π_M) = 0 := by
      rw [lintegral_map (measurable_edist.pow_const 2) hdiag_m]
      simp [edist_self]
    rw [hdiag_zero, zero_add]
    have hpw (z : X × X) : edist z.1 z.2 ^ (2 : ℝ) ≤ 2 * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
      have hed : edist z.1 z.2 ≤ ‖z.1‖ₑ + ‖z.2‖ₑ := by
        calc
          edist z.1 z.2 ≤ edist z.1 0 + edist 0 z.2 := edist_triangle z.1 0 z.2
          _ = ‖z.1‖ₑ + ‖z.2‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      have hsq : (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤ 2 * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
        simp_rw [ENNReal.rpow_two]
        have h2 : 2 * (‖z.1‖ₑ * ‖z.2‖ₑ) ≤ ‖z.1‖ₑ ^ 2 + ‖z.2‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← mul_assoc, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (two_mul_le_add_sq ‖z.1‖ ‖z.2‖)
        calc
          (‖z.1‖ₑ + ‖z.2‖ₑ) ^ 2 = ‖z.1‖ₑ ^ 2 + 2 * (‖z.1‖ₑ * ‖z.2‖ₑ) + ‖z.2‖ₑ ^ 2 := by ring
          _ ≤ ‖z.1‖ₑ ^ 2 + (‖z.1‖ₑ ^ 2 + ‖z.2‖ₑ ^ 2) + ‖z.2‖ₑ ^ 2 := by gcongr
          _ = 2 * (‖z.1‖ₑ ^ 2 + ‖z.2‖ₑ ^ 2) := by ring
      exact (ENNReal.rpow_le_rpow hed (by norm_num)).trans hsq
    calc
      (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π_R) =
          α * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(R₁'.prod R₂') := by
        dsimp only [π_R]
        rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ α * ∫⁻ z : X × X, 2 * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) ∂(R₁'.prod R₂') := by
        gcongr
        exact hpw _
      _ = α * (2 * ((∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂R₁') + ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R₂')) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]
        have h_in (x : X) : (∫⁻ y : X, ‖x‖ₑ ^ (2 : ℝ) + ‖y‖ₑ ^ (2 : ℝ) ∂R₂') =
            ‖x‖ₑ ^ (2 : ℝ) + ∫⁻ y : X, ‖y‖ₑ ^ (2 : ℝ) ∂R₂' := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        simp_rw [h_in]
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = 2 * ((∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂R₁) + ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R₂) := by
        dsimp only [R₁', R₂']
        rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
        have hmul : α * (2 * (α⁻¹ * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂R₁) +
            α⁻¹ * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R₂))) =
            2 * ((α * α⁻¹) * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂R₁) +
              (α * α⁻¹) * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R₂)) := by ring
        rw [hmul, ENNReal.mul_inv_cancel hα0 hα_fin, one_mul, one_mul]
      _ = 2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ₁ x - ρ₂ x| ∂μ := by
        congr 1
        dsimp only [R₁, R₂]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hr₁_m.ennreal_ofReal.aemeasurable (by fun_prop),
          lintegral_withDensity_eq_lintegral_mul₀ hr₂_m.ennreal_ofReal.aemeasurable (by fun_prop),
          ← lintegral_add_left (by fun_prop)]
        apply lintegral_congr
        intro x
        simp only [Pi.mul_apply]
        rw [mul_comm (ENNReal.ofReal (r₁ x)), mul_comm (ENNReal.ofReal (r₂ x)),
          ← mul_add, ← ENNReal.ofReal_add (hr₁0 x) (hr₂0 x)]
        congr 2
        dsimp only [r₁, r₂, m]
        cases le_total (ρ₁ x) (ρ₂ x) with
        | inl hle =>
          rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        | inr hge =>
          rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]
          ring

/-- Pushing forward a product `ν ⊗ κ` by addition contracts `W₂` distance to
the `L²` norm radius of the displacement kernel `κ`. -/
theorem wasserstein_two_add_convolution_le
    (ν κ : ProbabilityMeasure X) {r : ℝ} (_hr : 0 ≤ r)
    (hκ : ∀ᵐ u ∂(κ : Measure X), ‖u‖ ≤ r) :
    wasserstein 2 ((ν.prod κ).map (fun p : X × X => p.1 + p.2)) ν ≤ ENNReal.ofReal r := by
  let push : X × X → X × X := fun p => (p.1 + p.2, p.1)
  have hpush : Measurable push := (measurable_fst.add measurable_snd).prodMk measurable_fst
  let π : ProbabilityMeasure (X × X) := (ν.prod κ).map push
  have hcoup : IsCoupling ((ν.prod κ).map (fun p : X × X => p.1 + p.2)) ν π := by
    constructor
    · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_fst hpush]
      rfl
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hpush]
      have hfst_prod := congrArg (fun q : ProbabilityMeasure X => (q : Measure X))
        (ProbabilityMeasure.map_fst_prod ν κ)
      rw [ProbabilityMeasure.toMeasure_map] at hfst_prod
      exact hfst_prod.symm
  refine (wasserstein_le_of_isCoupling (by norm_num) hcoup).trans ?_
  change (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂((ν.prod κ : Measure (X × X)).map push)) ^ (1 / (2 : ℝ)) ≤ _
  rw [lintegral_map (measurable_edist.pow_const 2) hpush]
  have hle_prod : (∫⁻ p : X × X, edist (p.1 + p.2) p.1 ^ (2 : ℝ) ∂(ν.prod κ : Measure (X × X))) ≤
      ENNReal.ofReal r ^ (2 : ℝ) := by
    have hae : ∀ᵐ p : X × X ∂(ν.prod κ : Measure (X × X)),
        edist (p.1 + p.2) p.1 ^ (2 : ℝ) ≤ ENNReal.ofReal r ^ (2 : ℝ) := by
      have hsnd : (ν.prod κ : Measure (X × X)).map Prod.snd = (κ : Measure X) := by
        have h := congrArg (fun q : ProbabilityMeasure X => (q : Measure X))
          (ProbabilityMeasure.map_snd_prod ν κ)
        rwa [ProbabilityMeasure.toMeasure_map] at h
      have hκ_prod : ∀ᵐ p : X × X ∂(ν.prod κ : Measure (X × X)), ‖p.2‖ ≤ r := by
        rw [← hsnd] at hκ
        exact ae_of_ae_map measurable_snd.aemeasurable hκ
      filter_upwards [hκ_prod] with p hp
      have hed : edist (p.1 + p.2) p.1 ≤ ENNReal.ofReal r := by
        rw [eDist_eq_eNorm_sub, add_sub_cancel_left, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hp
      exact ENNReal.rpow_le_rpow hed (by norm_num)
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (ENNReal.rpow_le_rpow hle_prod (by norm_num)).trans ?_
  rw [← ENNReal.rpow_mul]
  norm_num

end TVAndConvolution

end SpaceTimeHWI.Transport

end
