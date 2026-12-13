/-
Lower semicontinuity of the extended action under density and distributional convergence.
-/
module

public import SpaceTimeHWI.Analysis.WeightedConvergence
public import SpaceTimeHWI.Analysis.WeightedAction
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lower semicontinuity of weighted quadratic action

These ordinary analytic providers supply the lower semicontinuity step used
in the proof of Lemma A.3 of Li--Lu, arXiv:2611.04831v2. The fields are tested
against genuine compact smooth functions on the original open domain. The
action is extended valued, and neither a zero-density hypothesis nor finite
action of the target is assumed.

The weak limit is identified before comparing its norm to the target action.
Mass of the weak limit on the zero-density set can only increase that norm.
No assertion here is the complete smoothing result of Lemma A.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

section LocalIdentification

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {μ : Measure X} {Ω : Set X}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace F] in
/-- A compactly supported continuous test makes a locally integrable field
integrable on the original open domain. -/
theorem integrable_smul_test_of_locallyIntegrableOn {B : X → F} {φ : X → ℝ}
    (hB : LocallyIntegrableOn B Ω μ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hinside : tsupport φ ⊆ Ω) :
    Integrable (fun x => φ x • B x) (μ.restrict Ω) := by
  have hi : IntegrableOn (fun x => φ x • B x) (tsupport φ) μ :=
    (hB.integrableOn_compact_subset hinside hc).continuousOn_smul hφ.continuousOn hc
  have hg : Integrable (fun x => φ x • B x) μ :=
    hi.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  exact hg.integrableOn

/-- The distributional identification step also holds when the target field
is only locally integrable. Compact test integrals are proved integrable. -/
theorem ae_sqrt_smul_eq_of_local_distributional_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ}
    {q : ℕ → Lp F 2 (μ.restrict Ω)} {b : Lp F 2 (μ.restrict Ω)}
    {B : X → F} {c : ℝ}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hq : ∀ n, ‖q n‖ ≤ c)
    (hweak : ∀ w : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n => ⟪q n, w⟫_ℝ) atTop (𝓝 ⟪b, w⟫_ℝ))
    (hB : LocallyIntegrableOn B Ω μ)
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r n x) • q n x) ∂μ.restrict Ω) atTop
        (𝓝 (∫ x, φ x • B x ∂μ.restrict Ω))) :
    ∀ᵐ x ∂μ.restrict Ω, Real.sqrt (s x) • b x = B x := by
  let ν := μ.restrict Ω
  have hprod : Integrable (fun x => Real.sqrt (s x) • b x) ν :=
    memLp_one_iff_integrable.mp ((memLp_sqrt_of_integrable hs hsn).smul (Lp.memLp b))
  have heq : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x • (Real.sqrt (s x) • b x) ∂ν) = ∫ x, φ x • B x ∂ν := by
    intro φ hφ hc hsupport
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hφa : AEStronglyMeasurable φ ν := hφ.continuous.aestronglyMeasurable
    have hφb : ∀ᵐ x ∂ν, ‖φ x‖ ≤ M :=
      Eventually.of_forall fun x => hM (Set.mem_range_self x)
    apply ext_inner_left ℝ
    intro w
    let g : X → F := fun x => φ x • w
    have hg : AEStronglyMeasurable g ν := hφa.smul aestronglyMeasurable_const
    have hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ M * ‖w‖ := by
      filter_upwards [hφb] with x hx
      change ‖φ x • w‖ ≤ M * ‖w‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have htests := tendsto_smul_toLp_of_tendsto
      (fun n => memLp_sqrt_of_integrable (hr n) (hrn n))
      (memLp_sqrt_of_integrable hs hsn) hg hb
      (tendsto_sqrt_toLp_of_tendsto_toL1 hr hs hrn hsn hrconv)
    have hw := tendsto_inner_moving_test (Eventually.of_forall hq) htests (hweak _)
    have hpair (f : X → ℝ) (hf : MemLp f 2 ν) (a : Lp F 2 ν) :
        ⟪a, (memLp_smul_of_bounded hf hg hb).toLp (fun x => f x • g x)⟫_ℝ =
          ⟪w, ∫ x, φ x • (f x • a x) ∂ν⟫_ℝ := by
      have hp : Integrable (fun x => f x • a x) ν :=
        memLp_one_iff_integrable.mp (hf.smul (Lp.memLp a))
      have hpt : Integrable (fun x => φ x • (f x • a x)) ν := by
        simpa only [Pi.smul_def'] using hp.bdd_smul M hφa hφb
      rw [← integral_inner (𝕜 := ℝ) hpt w, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(memLp_smul_of_bounded hf hg hb).coeFn_toLp] with x hx
      rw [hx]
      change ⟪a x, f x • (φ x • w)⟫_ℝ = ⟪w, φ x • (f x • a x)⟫_ℝ
      simp only [inner_smul_right, real_inner_comm (a x) w]
      ring
    have hp := hw.congr' (Eventually.of_forall fun n =>
      hpair (fun x => Real.sqrt (r n x)) (memLp_sqrt_of_integrable (hr n) (hrn n)) (q n))
    rw [hpair (fun x => Real.sqrt (s x)) (memLp_sqrt_of_integrable hs hsn) b] at hp
    have hd := (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w)).inner
      (𝕜 := ℝ) (hdist φ hφ hc hsupport)
    exact tendsto_nhds_unique hp hd
  have hz : ∀ᵐ x ∂μ, x ∈ Ω → Real.sqrt (s x) • b x - B x = 0 := by
    have hpOn : IntegrableOn (fun x => Real.sqrt (s x) • b x) Ω μ := hprod
    have hlocal : LocallyIntegrableOn (fun x => Real.sqrt (s x) • b x - B x) Ω μ := by
      simpa only [Pi.sub_def] using hpOn.locallyIntegrableOn.sub hB
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hc hsupport
    have hout : ∀ x, x ∉ Ω → φ x • (Real.sqrt (s x) • b x - B x) = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsupport ht)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hout]
    simp_rw [smul_sub]
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hφa : AEStronglyMeasurable φ ν := hφ.continuous.aestronglyMeasurable
    have hφb : ∀ᵐ x ∂ν, ‖φ x‖ ≤ M :=
      Eventually.of_forall fun x => hM (Set.mem_range_self x)
    have hpi : Integrable (fun x => φ x • (Real.sqrt (s x) • b x)) ν := by
      simpa only [Pi.smul_def'] using hprod.bdd_smul M hφa hφb
    have hBi : Integrable (fun x => φ x • B x) ν :=
      integrable_smul_test_of_locallyIntegrableOn hB hφ.continuous hc hsupport
    rw [integral_sub hpi hBi, sub_eq_zero]
    exact heq φ hφ hc hsupport
  exact ((ae_restrict_iff' hΩ.measurableSet).mpr hz).mono fun x hx => sub_eq_zero.mp hx

end LocalIdentification

section ActionBound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A field represented as square-root density times a vector has action
bounded by that vector's squared norm, including at zero density. -/
theorem quadraticAction_sqrt_smul_le {r : ℝ} (hr : 0 ≤ r) (b : F) :
    quadraticAction r.toNNReal (Real.sqrt r • b) ≤ ENNReal.ofReal (‖b‖ ^ 2) := by
  by_cases hz : r = 0
  · simp only [hz, Real.sqrt_zero, zero_smul, quadraticAction_zero]
    exact bot_le
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have hsqrt : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hzero : r.toNNReal = 0 → Real.sqrt r • b = 0 := by
      intro h
      exact (hz (le_antisymm (Real.toNNReal_eq_zero.mp h) hr)).elim
    rw [← ofReal_norm_sq_inv_sqrt_smul_eq hzero, Real.coe_toNNReal _ hr,
      inv_smul_smul₀ hsqrt]

/-- A density-weighted weak limit controls the extended target action.
The limiting normalized field need not agree with the weak limit on vacuum. -/
theorem lintegral_real_action_le_norm_sq_of_ae_sqrt_smul_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : α → ℝ} {B : α → F}
    (b : Lp F 2 μ) (hn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (heq : ∀ᵐ x ∂μ, Real.sqrt (s x) • b x = B x) :
    (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≤ ENNReal.ofReal (‖b‖ ^ 2) := by
  calc
    (∫⁻ x, quadraticAction (s x).toNNReal (B x) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (‖b x‖ ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hn, heq] with x hx hxeq
      rw [← hxeq]
      exact quadraticAction_sqrt_smul_le hx (b x)
    _ = ENNReal.ofReal (‖b‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b))
        (Eventually.of_forall fun x => sq_nonneg ‖b x‖),
        ← norm_toLp_sq_eq_integral_norm_sq (Lp.memLp b), Lp.toLp_coeFn]

end ActionBound

section LowerSemicontinuity

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [TopologicalSpace.SeparableSpace F]
variable {μ : Measure X} [SFinite μ] {Ω : Set X}

/-- Any finite limit of extended actions bounds the action of the
distributional limit. Initial terms of infinite action are permitted. -/
theorem lintegral_real_action_le_of_action_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ} {B : ℕ → X → F} {B₀ : X → F} {a : ℝ≥0∞}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hB : ∀ n, LocallyIntegrableOn (B n) Ω μ)
    (hB₀ : LocallyIntegrableOn B₀ Ω μ)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, φ x • B n x ∂μ) atTop
        (𝓝 (∫ x in Ω, φ x • B₀ x ∂μ)))
    (henergy : Tendsto
      (fun n => ∫⁻ x in Ω, quadraticAction (r n x).toNNReal (B n x) ∂μ) atTop (𝓝 a))
    (ha : a ≠ ⊤) :
    (∫⁻ x in Ω, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≤ a := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let ν := μ.restrict Ω
  let A (n : ℕ) := ∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂ν
  have htail : ∀ᶠ n in atTop, A n < ⊤ :=
    henergy.eventually (eventually_lt_nhds (lt_top_iff_ne_top.mpr ha))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let hf : ∀ n, A (n + N) ≠ ⊤ :=
    fun n => (hN (n + N) (Nat.le_add_left N n)).ne
  let hm (n : ℕ) : MemLp (fun x => (Real.sqrt (r (n + N) x))⁻¹ • B (n + N) x) 2 ν :=
    memLp_inv_sqrt_smul_of_real_action (hr (n + N)).aestronglyMeasurable.aemeasurable
      (hrn (n + N)) (hB (n + N)).aestronglyMeasurable (hf n)
  let q (n : ℕ) : Lp F 2 ν := (hm n).toLp
    (fun x => (Real.sqrt (r (n + N) x))⁻¹ • B (n + N) x)
  have hqeq (n : ℕ) : ‖q n‖ ^ 2 = (A (n + N)).toReal :=
    norm_toLp_inv_sqrt_smul_sq_eq_real_action
      (hr (n + N)).aestronglyMeasurable.aemeasurable (hrn (n + N))
      (hB (n + N)).aestronglyMeasurable (hf n)
  have hreal : Tendsto (fun n => (A n).toReal) atTop (𝓝 a.toReal) :=
    (ENNReal.tendsto_toReal ha).comp henergy
  have hsq : Tendsto (fun n => ‖q n‖ ^ 2) atTop (𝓝 a.toReal) :=
    (hreal.comp (tendsto_add_atTop_nat N)).congr'
      (Eventually.of_forall fun n => (hqeq n).symm)
  have hnorm : Tendsto (fun n => ‖q n‖) atTop (𝓝 (Real.sqrt a.toReal)) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hsq.sqrt
  obtain ⟨c, hc⟩ := hnorm.bddAbove_range
  have hq : ∀ n, ‖q n‖ ≤ c := fun n => hc (Set.mem_range_self n)
  obtain ⟨b, σ, hσ, -, hweak⟩ := exists_subseq_inner_tendsto_of_norm_bounded q c hq
  have hindices : Tendsto (fun n => σ n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hσ.tendsto_atTop
  have hd : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x, φ x • (Real.sqrt (r (σ n + N) x) • q (σ n) x) ∂ν)
        atTop (𝓝 (∫ x, φ x • B₀ x ∂ν)) := by
    intro φ hφ hc hinside
    have heq (n : ℕ) :
        (∫ x, φ x • (Real.sqrt (r (σ n + N) x) • q (σ n) x) ∂ν) =
          ∫ x, φ x • B (σ n + N) x ∂ν := by
      apply integral_congr_ae
      filter_upwards [(hm (σ n)).coeFn_toLp,
        ae_sqrt_smul_inv_sqrt_smul_of_real_action
          (hr (σ n + N)).aestronglyMeasurable.aemeasurable (hrn (σ n + N))
          (hB (σ n + N)).aestronglyMeasurable (hf (σ n))] with x hx hprod
      change φ x • (Real.sqrt (r (σ n + N) x) • (hm (σ n)).toLp
        (fun y => (Real.sqrt (r (σ n + N) y))⁻¹ • B (σ n + N) y) x) = _
      rw [hx, hprod]
    exact ((hdist φ hφ hc hinside).comp hindices).congr'
      (Eventually.of_forall fun n => (heq n).symm)
  have hid : ∀ᵐ x ∂ν, Real.sqrt (s x) • b x = B₀ x :=
    ae_sqrt_smul_eq_of_local_distributional_tendsto hΩ
      (fun n => hr (σ n + N)) hs (fun n => hrn (σ n + N)) hsn
      (hrconv.comp hindices) (fun n => hq (σ n)) hweak hB₀ hd
  have hinner : Tendsto (fun n => ⟪q (σ n), b⟫_ℝ) atTop (𝓝 (‖b‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using hweak b
  have hbound : ‖b‖ ^ 2 ≤ a.toReal :=
    norm_sq_le_of_tendsto_norm_sq_and_inner (hsq.comp hσ.tendsto_atTop) hinner
  calc
    (∫⁻ x in Ω, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≤
        ENNReal.ofReal (‖b‖ ^ 2) :=
      lintegral_real_action_le_norm_sq_of_ae_sqrt_smul_eq b hsn hid
    _ ≤ ENNReal.ofReal a.toReal := ENNReal.ofReal_le_ofReal hbound
    _ = a := ENNReal.ofReal_toReal ha

/-- The extended quadratic action is lower semicontinuous under strong L1
density convergence and local distributional convergence of the vector fields.
No vacuum or finiteness assumption is added. -/
theorem lintegral_real_action_le_liminf_of_distributional_tendsto (hΩ : IsOpen Ω)
    {r : ℕ → X → ℝ} {s : X → ℝ} {B : ℕ → X → F} {B₀ : X → F}
    (hr : ∀ n, Integrable (r n) (μ.restrict Ω))
    (hs : Integrable s (μ.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ s x)
    (hB : ∀ n, LocallyIntegrableOn (B n) Ω μ)
    (hB₀ : LocallyIntegrableOn B₀ Ω μ)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, φ x • B n x ∂μ) atTop
        (𝓝 (∫ x in Ω, φ x • B₀ x ∂μ))) :
    (∫⁻ x in Ω, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≤
      liminf (fun n => ∫⁻ x in Ω, quadraticAction (r n x).toNNReal (B n x) ∂μ) atTop := by
  let A (n : ℕ) := ∫⁻ x in Ω, quadraticAction (r n x).toNNReal (B n x) ∂μ
  by_cases ha : liminf A atTop = ⊤
  · change _ ≤ liminf A atTop
    rw [ha]
    exact le_top
  · obtain ⟨σ, hσlim, hσ⟩ := exists_seq_tendsto_liminf (u := A) (f := atTop)
    exact lintegral_real_action_le_of_action_tendsto hΩ
      (fun n => hr (σ n)) hs (fun n => hrn (σ n)) hsn
      (fun n => hB (σ n)) hB₀ (hrconv.comp hσ)
      (fun φ hφ hc hinside => (hdist φ hφ hc hinside).comp hσ) hσlim ha

end LowerSemicontinuity

end SpaceTimeHWI.Analysis

end
