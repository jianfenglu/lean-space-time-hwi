/-
Villani's transport Jacobian formula and relative-entropy pushforward identity (Lemma 4.2).
-/
module

public import SpaceTimeHWI.Analysis.ConvexAlexandrov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transport Jacobian and spatial entropy identity

1. `convex_open_eq_univ_of_volume_compl_eq_zero`: an open convex set in `ℝᵈ` with null
   complement equals `univ`.
2. `ae_transport_jacobian`: Villani Theorem 4.8 (`eq:transport-jacobian` in Lemma 4.2,
   `sources/arxiv-2611.04831v2.tex` lines 898–902). If `T =ᵐ[volume] gradient ψ` pushes
   `μ = ρ volume` to `σ volume`, then `μ`-a.e. `0 < det (alexandrovMatrix ψ x)`,
   `0 < σ (T x)`, and `ρ x = σ (T x) * (alexandrovMatrix ψ x).det`.
3. `transport_entropy_identity`: logarithmic change-of-variables entropy identity
   (`eq:transport-entropy`, line 719 & line 902).
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace SpaceTimeHWI.Transport

section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- An open convex subset of `V` whose complement has Lebesgue measure zero must be `univ`. -/
theorem convex_open_eq_univ_of_volume_compl_eq_zero {U : Set V}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (hnull : (volume : Measure V) Uᶜ = 0) :
    U = univ := by
  have hne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, compl_empty] at hnull
    have hpos : 0 < (volume : Measure V) (ball (0 : V) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    have hle : (volume : Measure V) (ball (0 : V) 1) ≤ (volume : Measure V) univ :=
      measure_mono (subset_univ _)
    rw [hnull] at hle
    exact (lt_of_lt_of_le hpos hle).false
  obtain ⟨y, hyU⟩ := hne
  obtain ⟨r, hr, hry⟩ := Metric.isOpen_iff.mp hopen y hyU
  rw [eq_univ_iff_forall]
  intro x
  let B : Set V := ball (2 • x - y) r
  have hBpos : 0 < (volume : Measure V) B := Metric.measure_ball_pos volume (2 • x - y) hr
  have hBU : (B ∩ U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsub : B ⊆ Uᶜ := subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr h)
    have hle : (volume : Measure V) B ≤ (volume : Measure V) Uᶜ := measure_mono hsub
    rw [hnull] at hle
    exact (lt_of_lt_of_le hBpos hle).false
  obtain ⟨z, hzB, hzU⟩ := hBU
  let w : V := 2 • x - z
  have hw_ball : w ∈ ball y r := by
    rw [mem_ball_iff_norm] at hzB ⊢
    have hdiff : w - y = -(z - (2 • x - y)) := by simp [w]; abel
    rw [hdiff, norm_neg]
    exact hzB
  have hwU : w ∈ U := hry hw_ball
  have hx_conv : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z = x := by
    simp only [w]
    module
  rw [← hx_conv]
  exact hconv hwU hzU (by positivity) (by positivity) (by ring)

/-- **Villani's transport Jacobian formula** (`eq:transport-jacobian`):
if `T =ᵐ[volume] gradient ψ` for a convex function `ψ : V → ℝ` pushes `μ = ρ volume`
to `σ volume`, then for `μ`-almost every `x`, `0 < det (alexandrovMatrix ψ x)`,
`0 < σ (T x)`, and `ρ x = σ (T x) * (alexandrovMatrix ψ x).det`. -/
theorem ae_transport_jacobian {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {T : V → V} (hT_meas : Measurable T) (hT_ae : T =ᵐ[volume] gradient ψ)
    {ρ σ : V → ℝ} (hρ_meas : Measurable ρ) (_hρ_nn : ∀ᵐ x ∂(volume : Measure V), 0 ≤ ρ x)
    (hσ_meas : Measurable σ) (hσ_nn : ∀ᵐ y ∂(volume : Measure V), 0 ≤ σ y)
    {μ : Measure V} (hμ_def : μ = (volume : Measure V).withDensity (fun x => ENNReal.ofReal (ρ x)))
    [IsProbabilityMeasure μ]
    (hpush : μ.map T = (volume : Measure V).withDensity (fun y => ENNReal.ofReal (σ y))) :
    ∀ᵐ x ∂μ, 0 < (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det ∧
      0 < σ (T x) ∧ ρ x = σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
  let g := gradient ψ
  let H := SpaceTimeHWI.Analysis.alexandrovHessian ψ
  let A_raw : Set V := SpaceTimeHWI.Analysis.alexandrovSet ψ ∩ {x | T x = g x}
  have hA_raw_compl : (volume : Measure V) A_rawᶜ = 0 := by
    have h1 : A_rawᶜ = (SpaceTimeHWI.Analysis.alexandrovSet ψ)ᶜ ∪ {x | T x ≠ g x} := by
      ext x; simp [A_raw]
    rw [h1]
    exact measure_union_null (SpaceTimeHWI.Analysis.volume_alexandrovSet_compl_eq_zero hψ)
      (ae_iff.mp hT_ae)
  let A₁ : Set V := (toMeasurable (volume : Measure V) A_rawᶜ)ᶜ
  have hA₁_meas : MeasurableSet A₁ := (measurableSet_toMeasurable volume A_rawᶜ).compl
  have hA₁_sub : A₁ ⊆ A_raw := by
    intro x hx
    by_contra hnot
    exact hx (subset_toMeasurable volume A_rawᶜ hnot)
  have hA₁_compl : (volume : Measure V) A₁ᶜ = 0 := by
    simp only [A₁, compl_compl, measure_toMeasurable, hA_raw_compl]
  have hf'_A₁ : ∀ x ∈ A₁, HasFDerivWithinAt g (H x) A₁ x := by
    intro x hx
    have hx_raw : x ∈ SpaceTimeHWI.Analysis.alexandrovSet ψ := (hA₁_sub hx).1
    have hsub : A₁ ⊆ {z | DifferentiableAt ℝ ψ z} := fun z hz => by
      have hz_raw : z ∈ SpaceTimeHWI.Analysis.alexandrovSet ψ := (hA₁_sub hz).1
      exact hz_raw.1
    exact (SpaceTimeHWI.Analysis.hasFDerivWithinAt_gradient_alexandrov hψ hx_raw).mono hsub
  have hae_J : AEMeasurable (fun x => ENNReal.ofReal |(H x).toLinearMap.det|) (volume.restrict A₁) :=
    aemeasurable_ofReal_abs_det_fderivWithin (μ := volume) hA₁_meas hf'_A₁
  let J : V → ℝ≥0∞ := hae_J.mk _
  have hJ_meas : Measurable J := hae_J.measurable_mk
  have hJ_ae : (fun x => ENNReal.ofReal |(H x).toLinearMap.det|) =ᵐ[volume.restrict A₁] J :=
    hae_J.ae_eq_mk
  let E_null : Set V := {x ∈ A₁ | ENNReal.ofReal (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det ≠ J x}
  have hE_null_vol : (volume : Measure V) E_null = 0 := by
    have hsub : E_null ⊆ {x | ENNReal.ofReal |(H x).toLinearMap.det| ≠ J x} ∩ A₁ := by
      intro x ⟨hxA₁, hne⟩
      refine ⟨?_, hxA₁⟩
      change ENNReal.ofReal |(H x).toLinearMap.det| ≠ J x
      dsimp only [H]
      rw [← SpaceTimeHWI.Analysis.det_alexandrovMatrix ψ x,
        abs_of_nonneg (SpaceTimeHWI.Analysis.det_alexandrovMatrix_nonneg hψ x)]
      exact hne
    refine measure_mono_null hsub ?_
    rw [← Measure.restrict_apply' hA₁_meas]
    exact ae_iff.mp hJ_ae
  let A₂ : Set V := A₁ \ toMeasurable (volume : Measure V) E_null
  have hA₂_meas : MeasurableSet A₂ := hA₁_meas.diff (measurableSet_toMeasurable volume E_null)
  have hA₂_sub : A₂ ⊆ A₁ := sdiff_subset
  have hA₂_compl : (volume : Measure V) A₂ᶜ = 0 := by
    have hsub : A₂ᶜ ⊆ A₁ᶜ ∪ toMeasurable (volume : Measure V) E_null := by
      intro x hx
      rw [mem_compl_iff, Set.mem_sdiff, not_and_or] at hx
      exact hx.imp_right fun h => by rwa [not_not] at h
    exact measure_mono_null hsub (measure_union_null hA₁_compl (by rw [measure_toMeasurable, hE_null_vol]))
  have hA₂_eq_J : ∀ x ∈ A₂, ENNReal.ofReal (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det = J x := by
    intro x ⟨hxA₁, hxnot⟩
    by_contra hne
    exact hxnot (subset_toMeasurable volume E_null ⟨hxA₁, hne⟩)
  let S_pos : Set V := A₂ ∩ {x | 0 < J x}
  let S_zero : Set V := A₂ ∩ {x | J x = 0}
  have hS_pos_meas : MeasurableSet S_pos :=
    hA₂_meas.inter (measurableSet_lt measurable_const hJ_meas)
  have hS_zero_meas : MeasurableSet S_zero :=
    hA₂_meas.inter (measurableSet_eq_fun hJ_meas measurable_const)
  have hdet_pos : ∀ x ∈ S_pos, 0 < (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
    intro x ⟨hxA₂, hxJ⟩
    change 0 < J x at hxJ
    rw [← hA₂_eq_J x hxA₂] at hxJ
    exact ENNReal.ofReal_pos.mp hxJ
  have hdet_zero : ∀ x ∈ S_zero, (H x).toLinearMap.det = 0 := by
    intro x ⟨hxA₂, hxJ⟩
    have h1 := hA₂_eq_J x hxA₂
    rw [hxJ, ENNReal.ofReal_eq_zero] at h1
    rw [← SpaceTimeHWI.Analysis.det_alexandrovMatrix ψ x]
    exact le_antisymm h1 (SpaceTimeHWI.Analysis.det_alexandrovMatrix_nonneg hψ x)
  have hg_null_zero : (volume : Measure V) (g '' S_zero) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (f := g)
      (f' := H) (s := S_zero) (fun x hx => (hf'_A₁ x (hA₂_sub hx.1)).mono (fun z hz => hA₂_sub hz.1))
      hdet_zero
  have hμ_ac : μ ≪ volume := by
    rw [hμ_def]
    exact withDensity_absolutelyContinuous _ _
  have hmap_ac : μ.map T ≪ volume := by
    rw [hpush]
    exact withDensity_absolutelyContinuous _ _
  have hμ_zero : μ S_zero = 0 := by
    let G₀ := toMeasurable (volume : Measure V) (g '' S_zero)
    have hG₀_meas : MeasurableSet G₀ := measurableSet_toMeasurable _ _
    have hG₀_vol : (volume : Measure V) G₀ = 0 := by
      simp [G₀, hg_null_zero]
    have hsub : S_zero ⊆ T ⁻¹' G₀ := by
      intro x hx
      have hTx : T x = g x := (hA₁_sub (hA₂_sub hx.1)).2
      rw [mem_preimage, hTx]
      exact subset_toMeasurable _ _ (mem_image_of_mem g hx)
    exact measure_mono_null hsub (by
      rw [← Measure.map_apply hT_meas hG₀_meas]
      exact hmap_ac hG₀_vol)
  have hμ_S_pos_compl : μ S_posᶜ = 0 := by
    have hsub : S_posᶜ ⊆ A₂ᶜ ∪ S_zero := by
      intro x hx
      by_cases hxA₂ : x ∈ A₂
      · right
        refine ⟨hxA₂, ?_⟩
        by_contra hne
        exact hx ⟨hxA₂, pos_iff_ne_zero.mpr hne⟩
      · exact Or.inl hxA₂
    exact measure_mono_null hsub (measure_union_null (hμ_ac hA₂_compl) hμ_zero)
  have hinj : InjOn g S_pos :=
    (SpaceTimeHWI.Analysis.injOn_gradient_of_det_pos hψ).mono
      (fun x hx => by
        have hx_raw : x ∈ SpaceTimeHWI.Analysis.alexandrovSet ψ := (hA₁_sub (hA₂_sub hx.1)).1
        exact ⟨hx_raw, hdet_pos x hx⟩)
  have hσ_ae_T : ∀ᵐ x ∂((volume : Measure V).restrict S_pos), 0 ≤ σ (T x) := by
    let Nσ : Set V := {y | σ y < 0}
    have hNσ_meas : MeasurableSet Nσ := measurableSet_lt hσ_meas measurable_const
    have hNσ_vol : (volume : Measure V) Nσ = 0 := by
      have hae : {y | ¬ (0 ≤ σ y)} = Nσ := by ext y; simp [Nσ]
      rw [← hae]
      exact ae_iff.mp hσ_nn
    let E_bad : Set V := S_pos ∩ T ⁻¹' Nσ
    have hE_bad_meas : MeasurableSet E_bad := hS_pos_meas.inter (hT_meas hNσ_meas)
    have hE_bad_sub : E_bad ⊆ S_pos := inter_subset_left
    have hf'_E : ∀ x ∈ E_bad, HasFDerivWithinAt g (H x) E_bad x := fun x hx =>
      (hf'_A₁ x (hA₂_sub hx.1.1)).mono (fun z hz => hA₂_sub hz.1.1)
    have hImg_sub : g '' E_bad ⊆ Nσ := by
      rintro y ⟨x, hx, rfl⟩
      have hTx : T x = g x := (hA₁_sub (hA₂_sub hx.1.1)).2
      rw [← hTx]
      exact hx.2
    have hlin : ∫⁻ x in E_bad, ENNReal.ofReal |(H x).toLinearMap.det| ∂volume = 0 := by
      have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE_bad_meas hf'_E
        (hinj.mono hE_bad_sub) (fun _ => (1 : ℝ≥0∞))
      simp only [mul_one] at hcov
      rw [← hcov]
      have hImg_meas : MeasurableSet (g '' E_bad) :=
        measurable_image_of_fderivWithin hE_bad_meas hf'_E (hinj.mono hE_bad_sub)
      rw [setLIntegral_one]
      exact measure_mono_null hImg_sub hNσ_vol
    have hpos_ae : ∀ x ∈ E_bad, 0 < ENNReal.ofReal |(H x).toLinearMap.det| := by
      intro x hx
      dsimp only [H]
      rw [← SpaceTimeHWI.Analysis.det_alexandrovMatrix ψ x,
        abs_of_nonneg (SpaceTimeHWI.Analysis.det_alexandrovMatrix_nonneg hψ x)]
      exact ENNReal.ofReal_pos.mpr (hdet_pos x hx.1)
    have hae_zero : ∀ᵐ x ∂(volume.restrict E_bad),
        ENNReal.ofReal |(H x).toLinearMap.det| = 0 :=
      (lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin (μ := volume)
        hE_bad_meas hf'_E)).mp hlin
    rw [ae_restrict_iff' hE_bad_meas] at hae_zero
    have hE_bad_vol : (volume : Measure V) E_bad = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_zero)
      intro x hx hx_zero
      have h0 := hx_zero hx
      exact (hpos_ae x hx).ne' h0
    rw [ae_restrict_iff' hS_pos_meas]
    have hnot_bad : ∀ᵐ x ∂(volume : Measure V), x ∉ E_bad :=
      ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact hE_bad_vol)
    filter_upwards [hnot_bad] with x hx hxS
    exact not_lt.mp fun hlt => hx ⟨hxS, hlt⟩
  let ν : Measure V := (volume : Measure V).restrict S_pos
  have hLHS_meas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) ν :=
    (ENNReal.measurable_ofReal.comp hρ_meas).aemeasurable
  have hRHS_meas : AEMeasurable
      (fun x => ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det)) ν := by
    have h1 : AEMeasurable (fun x => ENNReal.ofReal (σ (T x)) * J x) ν :=
      ((ENNReal.measurable_ofReal.comp (hσ_meas.comp hT_meas)).mul hJ_meas).aemeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hS_pos_meas, hσ_ae_T] with x hxS hσnn
    rw [← hA₂_eq_J x hxS.1, ← ENNReal.ofReal_mul hσnn]
  have hset_eq : ∀ E : Set V, MeasurableSet E → ν E < ∞ →
      ∫⁻ x in E, ENNReal.ofReal (ρ x) ∂ν =
        ∫⁻ x in E, ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) ∂ν := by
    intro E hE_meas _
    let E' := E ∩ S_pos
    have hE'_meas : MeasurableSet E' := hE_meas.inter hS_pos_meas
    have hE'_sub : E' ⊆ S_pos := inter_subset_right
    have hf'_E' : ∀ x ∈ E', HasFDerivWithinAt g (H x) E' x := fun x hx =>
      (hf'_A₁ x (hA₂_sub hx.2.1)).mono (fun z hz => hA₂_sub hz.2.1)
    have hImg_meas : MeasurableSet (g '' E') :=
      measurable_image_of_fderivWithin hE'_meas hf'_E' (hinj.mono hE'_sub)
    have hpre : S_pos ∩ T ⁻¹' (g '' E') = E' := by
      ext x
      constructor
      · rintro ⟨hxS, y, hyE', hy_eq⟩
        have hTx : T x = g x := (hA₁_sub (hA₂_sub hxS.1)).2
        have heq := hinj (hE'_sub hyE') hxS (hy_eq.trans hTx)
        rwa [← heq]
      · intro hxE'
        refine ⟨hE'_sub hxE', ?_⟩
        have hTx : T x = g x := (hA₁_sub (hA₂_sub (hE'_sub hxE').1)).2
        rw [mem_preimage, hTx]
        exact mem_image_of_mem g hxE'
    have hμ_E' : μ E' = μ (T ⁻¹' (g '' E')) := by
      let B := T ⁻¹' (g '' E')
      have hB_meas : MeasurableSet B := hT_meas hImg_meas
      have hle1 : μ E' ≤ μ B := by
        rw [← hpre]
        exact measure_mono inter_subset_right
      have hle2 : μ B ≤ μ E' := by
        have hsub : B ⊆ E' ∪ S_posᶜ := by
          intro x hxB
          by_cases hxS : x ∈ S_pos
          · left; rw [← hpre]; exact ⟨hxS, hxB⟩
          · exact Or.inr hxS
        calc
          μ B ≤ μ (E' ∪ S_posᶜ) := measure_mono hsub
          _ ≤ μ E' + μ S_posᶜ := measure_union_le _ _
          _ = μ E' := by rw [hμ_S_pos_compl, add_zero]
      exact le_antisymm hle1 hle2
    have hμ_lhs : μ E' = ∫⁻ x in E, ENNReal.ofReal (ρ x) ∂ν := by
      rw [hμ_def, withDensity_apply _ hE'_meas]
      dsimp [ν]
      rw [Measure.restrict_restrict hE_meas]
    have hμ_rhs : μ (T ⁻¹' (g '' E')) =
        ∫⁻ x in E, ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) ∂ν := by
      calc
        μ (T ⁻¹' (g '' E')) = (μ.map T) (g '' E') := (Measure.map_apply hT_meas hImg_meas).symm
        _ = ∫⁻ y in g '' E', ENNReal.ofReal (σ y) ∂volume := by
            rw [hpush, withDensity_apply _ hImg_meas]
        _ = ∫⁻ x in E', ENNReal.ofReal |(H x).toLinearMap.det| * ENNReal.ofReal (σ (g x)) ∂volume :=
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE'_meas hf'_E'
              (hinj.mono hE'_sub) (fun y => ENNReal.ofReal (σ y))
        _ = ∫⁻ x in E', ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) ∂volume := by
            refine lintegral_congr_ae ?_
            have hσ_res : ∀ᵐ x ∂((volume : Measure V).restrict E'), 0 ≤ σ (T x) := by
              rw [ae_restrict_iff' hE'_meas]
              filter_upwards [(ae_restrict_iff' hS_pos_meas).mp hσ_ae_T] with x hx hxE'
              exact hx (hE'_sub hxE')
            filter_upwards [ae_restrict_mem hE'_meas, hσ_res] with x hxE' hxσ
            have hTx : T x = g x := (hA₁_sub (hA₂_sub (hE'_sub hxE').1)).2
            dsimp only [H]
            rw [← hTx, ← SpaceTimeHWI.Analysis.det_alexandrovMatrix ψ x,
              abs_of_nonneg (SpaceTimeHWI.Analysis.det_alexandrovMatrix_nonneg hψ x),
              ← ENNReal.ofReal_mul (SpaceTimeHWI.Analysis.det_alexandrovMatrix_nonneg hψ x),
              mul_comm]
        _ = ∫⁻ x in E, ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) ∂ν := by
            dsimp [ν]
            rw [Measure.restrict_restrict hE_meas]
    rw [← hμ_lhs, ← hμ_rhs, hμ_E']
  have heq_ν : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[ν]
      fun x => ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hLHS_meas hRHS_meas hset_eq
  have hμ_ac_ν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
    have hs1 : (volume : Measure V) (s ∩ S_pos) = 0 := by
      rwa [← Measure.restrict_apply hs]
    have hs2 : μ (s ∩ S_pos) = 0 := hμ_ac hs1
    have hsub : s ⊆ (s ∩ S_pos) ∪ S_posᶜ := by
      intro x hx
      by_cases hxS : x ∈ S_pos
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr hxS
    exact measure_mono_null hsub (measure_union_null hs2 hμ_S_pos_compl)
  have hρ_pos : ∀ᵐ x ∂μ, 0 < ρ x := by
    let Nρ : Set V := {x | ρ x ≤ 0}
    have hNρ_meas : MeasurableSet Nρ := measurableSet_le hρ_meas measurable_const
    have hNρ_zero : μ Nρ = 0 := by
      rw [hμ_def, withDensity_apply _ hNρ_meas]
      have hcongr : ∫⁻ x in Nρ, ENNReal.ofReal (ρ x) ∂volume = ∫⁻ _ in Nρ, (0 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun hNρ_meas fun x hx => ENNReal.ofReal_of_nonpos hx
      rw [hcongr]
      simp
    have hnot : ∀ᵐ x ∂μ, ¬ (ρ x ≤ 0) := ae_iff.mpr (by simpa [Nρ] using hNρ_zero)
    filter_upwards [hnot] with x hx
    exact lt_of_not_ge hx
  have hS_pos_ae_μ : ∀ᵐ x ∂μ, x ∈ S_pos := ae_iff.mpr hμ_S_pos_compl
  have hσ_ae_μ : ∀ᵐ x ∂μ, 0 ≤ σ (T x) := hμ_ac_ν.ae_le hσ_ae_T
  have heq_μ : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[μ]
      fun x => ENNReal.ofReal (σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) :=
    hμ_ac_ν.ae_eq heq_ν
  filter_upwards [hS_pos_ae_μ, hρ_pos, hσ_ae_μ, heq_μ] with x hxS hxρ hxσ heq
  have hdetp : 0 < (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := hdet_pos x hxS
  have hprod_nn : 0 ≤ σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det :=
    mul_nonneg hxσ hdetp.le
  have heq_real : ρ x = σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
    have hto := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_ofReal hxρ.le, ENNReal.toReal_ofReal hprod_nn] using hto
  have hprod_pos : 0 < σ (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
    rwa [← heq_real]
  have hσ_pos : 0 < σ (T x) := pos_of_mul_pos_left hprod_pos hdetp.le
  exact ⟨hdetp, hσ_pos, heq_real⟩

/-- **Spatial entropy pushforward identity** (`eq:transport-entropy`, Lemma 4.2):
under `T =ᵐ[volume] gradient ψ` pushing `q μ_x` to `s μ_x` where `μ_x = (exp(-U)/Z_x) dx`,
if `log q`, `log s`, `U`, and `U ∘ T` are integrable, then `log det (alexandrovMatrix ψ)` is
`μ`-integrable and `∫ log q dμ - ∫ log s d(T_# μ) = ∫ (log det(alexandrovMatrix ψ) + U - U ∘ T) dμ`. -/
theorem transport_entropy_identity {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {T : V → V} (hT_meas : Measurable T) (hT_ae : T =ᵐ[volume] gradient ψ)
    {U q s : V → ℝ} {Z_x : ℝ} (hZ_pos : 0 < Z_x)
    (hU_meas : Measurable U) (hq_meas : Measurable q) (hq_nn : ∀ᵐ x ∂(volume : Measure V), 0 ≤ q x)
    (hs_meas : Measurable s) (hs_nn : ∀ᵐ y ∂(volume : Measure V), 0 ≤ s y)
    {μ : Measure V}
    (hμ_def : μ = (volume : Measure V).withDensity
      (fun x => ENNReal.ofReal (q x * (Real.exp (-U x) / Z_x))))
    [IsProbabilityMeasure μ]
    (hpush : μ.map T = (volume : Measure V).withDensity
      (fun y => ENNReal.ofReal (s y * (Real.exp (-U y) / Z_x))))
    (hq_log_int : Integrable (fun x => Real.log (q x)) μ)
    (hs_log_int : Integrable (fun y => Real.log (s y)) (μ.map T))
    (hU_int : Integrable U μ)
    (hUT_int : Integrable (fun x => U (T x)) μ) :
    Integrable (fun x => Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) μ ∧
      (∫ x : V, Real.log (q x) ∂μ - ∫ y : V, Real.log (s y) ∂(μ.map T) =
        ∫ x : V, (Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det + U x - U (T x)) ∂μ) := by
  let ref : V → ℝ := fun x => Real.exp (-U x) / Z_x
  have href_pos : ∀ x : V, 0 < ref x := fun x => div_pos (Real.exp_pos _) hZ_pos
  have href_meas : Measurable ref := ((measurable_neg.comp hU_meas).exp).div_const Z_x
  have hjac := ae_transport_jacobian hψ hT_meas hT_ae
    (hq_meas.mul href_meas) (hq_nn.mono fun x hx => mul_nonneg hx (href_pos x).le)
    (hs_meas.mul href_meas) (hs_nn.mono fun y hy => mul_nonneg hy (href_pos y).le)
    hμ_def hpush
  have hμ_ac : μ ≪ volume := by
    rw [hμ_def]
    exact withDensity_absolutelyContinuous _ _
  have hq_nn_μ : ∀ᵐ x ∂μ, 0 ≤ q x := hμ_ac.ae_le hq_nn
  have hs_T_int : Integrable (fun x => Real.log (s (T x))) μ :=
    (integrable_map_measure hs_log_int.aestronglyMeasurable hT_meas.aemeasurable).mp hs_log_int
  have hlog_ae : (fun x => Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) =ᵐ[μ]
      fun x => Real.log (q x) - Real.log (s (T x)) - U x + U (T x) := by
    filter_upwards [hjac, hq_nn_μ] with x ⟨hdetp, hσp, heq⟩ hqnn
    simp only [Pi.mul_apply] at hσp heq
    have hqp : 0 < q x := by
      by_contra hle
      push Not at hle
      have hq0 : q x = 0 := le_antisymm hle hqnn
      have hpos_rhs : 0 < s (T x) * ref (T x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det :=
        mul_pos hσp hdetp
      rw [hq0, zero_mul] at heq
      linarith
    have hsp : 0 < s (T x) := pos_of_mul_pos_left hσp (href_pos (T x)).le
    have hmul_eq : q x * Real.exp (-U x) =
        s (T x) * Real.exp (-U (T x)) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := by
      have h1 : q x * (Real.exp (-U x) / Z_x) =
          s (T x) * (Real.exp (-U (T x)) / Z_x) * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det := heq
      field_simp [hZ_pos.ne'] at h1 ⊢
      linarith
    have hlog := congrArg Real.log hmul_eq
    rw [Real.log_mul hqp.ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hsp (Real.exp_pos _)).ne' hdetp.ne',
      Real.log_mul hsp.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
    linarith
  have hlog_det_int : Integrable (fun x => Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det) μ :=
    (((hq_log_int.sub hs_T_int).sub hU_int).add hUT_int).congr hlog_ae.symm
  refine ⟨hlog_det_int, ?_⟩
  have hmap_int : ∫ y : V, Real.log (s y) ∂(μ.map T) = ∫ x : V, Real.log (s (T x)) ∂μ :=
    integral_map hT_meas.aemeasurable hs_log_int.aestronglyMeasurable
  have heq_integrand : (fun x => Real.log (q x) - Real.log (s (T x))) =ᵐ[μ]
      fun x => Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det + U x - U (T x) :=
    hlog_ae.mono fun x hx => by linarith
  calc
    ∫ x : V, Real.log (q x) ∂μ - ∫ y : V, Real.log (s y) ∂(μ.map T)
      = ∫ x : V, Real.log (q x) ∂μ - ∫ x : V, Real.log (s (T x)) ∂μ := by rw [hmap_int]
    _ = ∫ x : V, (Real.log (q x) - Real.log (s (T x))) ∂μ := (integral_sub hq_log_int hs_T_int).symm
    _ = ∫ x : V, (Real.log (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).det + U x - U (T x)) ∂μ :=
        integral_congr_ae heq_integrand

end

end SpaceTimeHWI.Transport

end