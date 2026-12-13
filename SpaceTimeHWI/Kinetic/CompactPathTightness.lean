/-
Compactness of characteristic laws from uniform L1 drift tails.
-/
module

public import SpaceTimeHWI.Analysis.PathCompactness
public import SpaceTimeHWI.Kinetic.PathLawCharacteristics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact path-law tightness with integrable velocities

The compact localization of the rough-superposition argument has integrable
full drift, but need not have a square-integrable full drift. Excess drift
tails control an actual characteristic's modulus of continuity. Countably
many tail constraints give a common Arzelà–Ascoli compact set. A finite
weighted tail budget then proves tightness of actual laws.

These ordinary providers concern already constructed localized laws. They
do not replace the source's local full-drift and global radial-integrability
hypotheses by global full-drift integrability on the original law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Topology

namespace SpaceTimeHWI.Kinetic

/-- Integrable velocities give a linear modulus plus their actual excess
tail integral, for every endpoint pair of an absolutely continuous curve. -/
theorem dist_le_linear_add_excess_of_characteristic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z D : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hD : IntervalIntegrable D volume a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t)
    (R : ℝ) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (Z s) (Z t) ≤ R * dist s t + ∫ r in Icc a b, max (‖D r‖ - R) 0 := by
  have htail : IntervalIntegrable (fun r => max (‖D r‖ - R) 0) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    exact (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hD).norm.sub
      (integrable_const R)).sup (integrable_const 0)
  have hordered (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) : dist (Z s) (Z t) ≤
        R * dist s t + ∫ r in Icc a b, max (‖D r‖ - R) 0 := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hsubu : uIcc s t ⊆ uIcc a b := by
      simpa only [uIcc_of_le hst, uIcc_of_le hab] using hsub
    have hDi := hD.mono_set hsubu
    have hti := htail.mono_set hsubu
    have hFTC := Analysis.intervalIntegral_eq_sub_of_ac_ae_hasDerivAt hst
      (hZ.mono hsubu) hDi (ae_restrict_of_ae_restrict_of_subset hsub hODE)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      dist (Z s) (Z t) = ‖∫ r in s..t, D r‖ := by
        rw [dist_comm, dist_eq_norm, hFTC]
      _ ≤ ∫ r in s..t, ‖D r‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ r in s..t, R + max (‖D r‖ - R) 0 :=
        intervalIntegral.integral_mono hst hDi.norm (intervalIntegrable_const.add hti)
          (fun r => by linarith only [le_max_left (‖D r‖ - R) 0])
      _ = R * (t - s) + ∫ r in s..t, max (‖D r‖ - R) 0 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hti]
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ R * (t - s) + ∫ r in a..b, max (‖D r‖ - R) 0 :=
        add_le_add le_rfl (intervalIntegral.integral_mono_interval hs.1 hst ht.2
          (Eventually.of_forall (fun r => le_max_right (‖D r‖ - R) 0)) htail)
      _ = R * (t - s) + ∫ r in Icc a b, max (‖D r‖ - R) 0 := by
        rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · simpa only [dist_comm] using hordered t ht s hs hts

/-- Countably many affine moduli with intercepts tending to zero give an
actual compact set of continuous paths. No quadratic action is required. -/
theorem isCompact_continuousMap_radius_affine_moduli
    {I E : Type*} [PseudoMetricSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [ProperSpace E]
    (R : ℝ) (C r : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hr : Tendsto r atTop (𝓝 0)) :
    IsCompact {γ : C(I, E) | (∀ t, ‖γ t‖ ≤ R) ∧
      ∀ m s t, dist (γ s) (γ t) ≤ C m * dist s t + r m} := by
  let S : Set (BoundedContinuousFunction I E) := {γ | (∀ t, ‖γ t‖ ≤ R) ∧
    ∀ m s t, dist (γ s) (γ t) ≤ C m * dist s t + r m}
  have hclosed : IsClosed S := by
    change IsClosed ({γ : BoundedContinuousFunction I E | ∀ t, ‖γ t‖ ≤ R} ∩
      {γ | ∀ m s t, dist (γ s) (γ t) ≤ C m * dist s t + r m})
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t).norm continuous_const
    · simp only [ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  have hequi : Equicontinuous ((↑) : S → I → E) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := (show ∀ᶠ m in atTop, r m < ε / 2 from
      hr (Iio_mem_nhds (half_pos hε))).exists
    have hCm := hC m
    refine ⟨ε / (2 * (C m + 1)), by positivity, ?_⟩
    intro s t hst γ
    have hbound := γ.property.2 m s t
    have hsmall : C m * dist s t < ε / 2 := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (C m + 1))).1 hst
      nlinarith only [hmul, dist_nonneg (x := s) (y := t)]
    exact lt_of_le_of_lt hbound (by linarith only [hsmall, hm])
  have hcompact : IsCompact S :=
    BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) S hclosed
      (fun γ t hγ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hγ.1 t)
      hequi
  let e := ContinuousMap.isometryEquivBoundedOfCompact I E
  have heq : e.symm '' S = {γ : C(I, E) | (∀ t, ‖γ t‖ ≤ R) ∧
      ∀ m s t, dist (γ s) (γ t) ≤ C m * dist s t + r m} := by
    ext γ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hγ
      exact ⟨e γ, hγ, e.symm_apply_apply γ⟩
  rw [← heq]
  exact hcompact.image e.symm.continuous

section Laws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [ProperSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual characteristic laws with a uniform initial first moment and
geometrically bounded excess-drift tails form a tight family. The compact
sublevels are constructed from their genuine pathwise ODE and all-time
marginals; no square integrability of the full drift is assumed. -/
theorem isTightMeasureSet_characteristic_laws_of_excess_bounds
    {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    (ν : ι → C(Icc a b, ProbabilityMeasure E))
    (P : ι → ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ i t, (P i).map (fun γ : C(Icc a b, E) => γ t) = ν i t)
    {B : ι → ℝ × E → E} (hB : ∀ i, Measurable (B i))
    (hBi : ∀ i, Integrable (B i) (occupationMeasure hab (ν i)))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hinit : ∀ i, (∫⁻ x, ‖x‖ₑ ∂(ν i ⟨a, le_rfl, hab⟩ : Measure E)) ≤ M)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (htail : ∀ m i, (∫⁻ z, ENNReal.ofReal (max (‖B i z‖ - C m) 0)
      ∂occupationMeasure hab (ν i)) ≤ (4⁻¹ : ℝ≥0∞) ^ m)
    (hchar : ∀ i, ∀ᵐ γ ∂(P i : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (B i (t, γ (projIcc a b hab t))) t) :
    IsTightMeasureSet (range (fun i => (P i : Measure C(Icc a b, E)))) := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let J (i : ι) (m : ℕ) (γ : C(Icc a b, E)) :=
    ∫⁻ t in Icc a b, ENNReal.ofReal
      (max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0)
  let F (i : ι) (γ : C(Icc a b, E)) :=
    ‖γ t₀‖ₑ + ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * J i m γ
  have hJ (i : ι) (m : ℕ) : Measurable (J i m) := by
    have he : Continuous (fun p : C(Icc a b, E) × ℝ =>
        p.1 (projIcc a b hab p.2)) := by fun_prop
    exact ((((hB i).comp (measurable_snd.prodMk he.measurable)).norm.sub_const (C m)).max
      measurable_const).ennreal_ofReal.lintegral_prod_right
  have hnorm : Measurable (fun γ : C(Icc a b, E) => ‖γ t₀‖ₑ) :=
    (ContinuousMap.measurable_eval t₀).eNorm
  have hF (i : ι) : Measurable (F i) :=
    hnorm.add (Measurable.tsum fun m => measurable_const.mul (hJ i m))
  have hmeanJ (i : ι) (m : ℕ) :
      (∫⁻ γ, J i m γ ∂(P i : Measure C(Icc a b, E))) ≤ (4⁻¹ : ℝ≥0∞) ^ m := by
    rw [lintegral_clamped_path_eq_occupationMeasure hab (ν i) (P i) (hmarg i)
      (((hB i).norm.sub_const (C m)).max measurable_const).ennreal_ofReal]
    exact htail m i
  have hmeaninit (i : ι) :
      (∫⁻ γ, ‖γ t₀‖ₑ ∂(P i : Measure C(Icc a b, E))) ≤ M := by
    have hi := hinit i
    rw [← hmarg i t₀, ProbabilityMeasure.toMeasure_map,
      lintegral_map (f := fun x : E => ‖x‖ₑ) measurable_id.eNorm
        (ContinuousMap.measurable_eval t₀)] at hi
    exact hi
  have hmeanseries (i : ι) :
      (∫⁻ γ, ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * J i m γ
        ∂(P i : Measure C(Icc a b, E))) ≤ 2 := by
    rw [lintegral_tsum (f := fun m γ => (2 : ℝ≥0∞) ^ m * J i m γ)
      (fun m => (measurable_const.mul (hJ i m)).aemeasurable)]
    calc
      _ = ∑' m : ℕ, (2 : ℝ≥0∞) ^ m *
          ∫⁻ γ, J i m γ ∂(P i : Measure C(Icc a b, E)) := by
        congr 1
        funext m
        exact lintegral_const_mul _ (hJ i m)
      _ ≤ ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * (4⁻¹ : ℝ≥0∞) ^ m := by
        exact tsum_le_tsum (fun m => mul_le_mul' le_rfl (hmeanJ i m))
      _ = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m := by
        congr 1
        funext m
        rw [← mul_pow]
        congr 1
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      _ = 2 := ENNReal.tsum_geometric_two
  apply Analysis.isTightMeasureSet_of_uniform_lintegral_compact_sublevels
    (fun i => (P i : Measure C(Icc a b, E))) (fun i => (hF i).aemeasurable)
    (M := M + 2) (ENNReal.add_ne_top.mpr ⟨hM, by norm_num⟩)
  · intro i
    change (∫⁻ γ, ‖γ t₀‖ₑ + ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * J i m γ
      ∂(P i : Measure C(Icc a b, E))) ≤ M + 2
    rw [lintegral_add_left hnorm]
    exact add_le_add (hmeaninit i) (hmeanseries i)
  · intro n
    let r : ℕ → ℝ := fun m => (n : ℝ) * (1 / 2 : ℝ) ^ m
    have hr : Tendsto r atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    refine ⟨{γ : C(Icc a b, E) | (∀ t, ‖γ t‖ ≤ 2 * (n : ℝ) + C 0 * (b - a)) ∧
      ∀ m s t, dist (γ s) (γ t) ≤ C m * dist s t + r m},
      isCompact_continuousMap_radius_affine_moduli _ C r hC hr, ?_⟩
    intro i
    filter_upwards [hchar i,
      ae_intervalIntegrable_clamped_path_observable hab (ν i) (P i) (hmarg i) (hB i) (hBi i)]
      with γ hγ hγi
    intro hsub
    have hinitγ : ‖γ t₀‖ₑ ≤ (n : ℝ≥0∞) := (le_add_right le_rfl).trans hsub
    have hseriesγ : (∑' m : ℕ, (2 : ℝ≥0∞) ^ m * J i m γ) ≤ n :=
      (le_add_left le_rfl).trans hsub
    have hweighted (m : ℕ) : (2 : ℝ≥0∞) ^ m * J i m γ ≤ n :=
      (le_tsum (fun m : ℕ => (2 : ℝ≥0∞) ^ m * J i m γ) m).trans hseriesγ
    have hinitReal : ‖γ t₀‖ ≤ (n : ℝ) := by
      simpa only [toReal_eNorm, ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (by simp) hinitγ
    have htailReal (m : ℕ) :
        (∫ t in Icc a b, max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0) ≤ r m := by
      have hi : Integrable
          (fun t => max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0)
          (volume.restrict (Icc a b)) :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hγi).norm.sub
          (integrable_const (C m))).sup (integrable_const 0)
      have hnonneg : 0 ≤ ∫ t in Icc a b,
          max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0 :=
        integral_nonneg (fun t => le_max_right _ _)
      have hreal : (J i m γ).toReal = ∫ t in Icc a b,
          max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0 := by
        rw [show J i m γ = ENNReal.ofReal (∫ t in Icc a b,
          max (‖B i (t, γ (projIcc a b hab t))‖ - C m) 0) from
            (ofReal_integral_eq_lintegral_ofReal hi
              (Eventually.of_forall (fun t => le_max_right _ _))).symm,
          ENNReal.toReal_ofReal hnonneg]
      have hw : (2 : ℝ) ^ m * (J i m γ).toReal ≤ n := by
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
          ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) (hweighted m)
      have hdiv := (le_div_iff₀' (pow_pos (by norm_num : (0 : ℝ) < 2) m)).2 hw
      rw [hreal] at hdiv
      simpa only [r, div_eq_mul_inv, inv_pow, one_div, one_mul] using hdiv
    have hmod (m : ℕ) (s t : Icc a b) :
        dist (γ s) (γ t) ≤ C m * dist s t + r m := by
      have h := dist_le_linear_add_excess_of_characteristic hab hγ.1 hγi hγ.2
        (C m) s s.property t t.property
      simp only [projIcc_val, Subtype.dist_eq] at h ⊢
      exact h.trans (add_le_add le_rfl (htailReal m))
    refine ⟨?_, hmod⟩
    intro t
    have htime : dist t t₀ ≤ b - a := by
      change dist (t : ℝ) a ≤ b - a
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      linarith only [t.property.2]
    calc
      ‖γ t‖ ≤ dist (γ t) (γ t₀) + ‖γ t₀‖ := by
        rw [dist_eq_norm]
        exact norm_le_norm_sub_add _ _
      _ ≤ (C 0 * dist t t₀ + r 0) + n := add_le_add (hmod 0 t t₀) hinitReal
      _ ≤ (C 0 * (b - a) + r 0) + n :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left htime (hC 0)) le_rfl) le_rfl
      _ = 2 * (n : ℝ) + C 0 * (b - a) := by simp only [r, pow_zero, mul_one]; ring

/-- Uniform integrability of the full drifts on the already localized
occupation laws gives tightness of their actual characteristic laws. -/
theorem isTightMeasureSet_characteristic_laws_of_uniform_excess_tails
    {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    (ν : ι → C(Icc a b, ProbabilityMeasure E))
    (P : ι → ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ i t, (P i).map (fun γ : C(Icc a b, E) => γ t) = ν i t)
    {B : ι → ℝ × E → E} (hB : ∀ i, Measurable (B i))
    (hBi : ∀ i, Integrable (B i) (occupationMeasure hab (ν i)))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hinit : ∀ i, (∫⁻ x, ‖x‖ₑ ∂(ν i ⟨a, le_rfl, hab⟩ : Measure E)) ≤ M)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ i,
      (∫⁻ z, ENNReal.ofReal (max (‖B i z‖ - R) 0)
        ∂occupationMeasure hab (ν i)) ≤ ε)
    (hchar : ∀ i, ∀ᵐ γ ∂(P i : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (B i (t, γ (projIcc a b hab t))) t) :
    IsTightMeasureSet (range (fun i => (P i : Measure C(Icc a b, E)))) := by
  have hex (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i,
      (∫⁻ z, ENNReal.ofReal (max (‖B i z‖ - R) 0)
        ∂occupationMeasure hab (ν i)) ≤ (4⁻¹ : ℝ≥0∞) ^ m :=
    htail _ (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) m)
  choose C hC htailC using hex
  exact isTightMeasureSet_characteristic_laws_of_excess_bounds hab ν P hmarg hB hBi
    hM hinit C hC htailC hchar

end Laws

end SpaceTimeHWI.Kinetic

end
