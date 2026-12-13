/-
Strong convergence of the actual normalized fields under Galilean smoothing.
-/
module

public import SpaceTimeHWI.Analysis.WeightedActionAveraging
public import SpaceTimeHWI.Analysis.WeightedActionConvergence
public import SpaceTimeHWI.Analysis.WeightedActionLowerSemicontinuity
public import SpaceTimeHWI.Analysis.GalileanApproximation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Action convergence for genuine smoothing

Strong L1 convergence of the actual density and current gives distributional
convergence against compact smooth tests. The previously proved lower
semicontinuity and the action bound then give action convergence. Finite
action supplies the vacuum identities and L2 membership used to prove strong
convergence of the literal normalized currents.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff Convolution

namespace SpaceTimeHWI.Analysis

section TestConvergence

variable {X F ι : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure X} {l : Filter ι} {B : ι → X → F} {B₀ : X → F}

/-- Actual L1 convergence implies convergence of integrals against every
bounded measurable scalar multiplier. -/
theorem tendsto_integral_smul_of_tendsto_toL1
    (hB : ∀ i, Integrable (B i) μ) (hB₀ : Integrable B₀ μ)
    (hconv : Tendsto (fun i => (hB i).toL1 (B i)) l (𝓝 (hB₀.toL1 B₀)))
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {M : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) :
    Tendsto (fun i => ∫ x, φ x • B i x ∂μ) l
      (𝓝 (∫ x, φ x • B₀ x ∂μ)) := by
  have hi (i : ι) : Integrable (fun x => φ x • B i x) μ := by
    simpa only [Pi.smul_def'] using (hB i).bdd_smul M hφ hbound
  have hi₀ : Integrable (fun x => φ x • B₀ x) μ := by
    simpa only [Pi.smul_def'] using hB₀.bdd_smul M hφ hbound
  have hn (i : ι) :
      ‖(∫ x, φ x • B i x ∂μ) - ∫ x, φ x • B₀ x ∂μ‖ ≤
        M * ‖(hB i).toL1 (B i) - hB₀.toL1 B₀‖ := by
    rw [← integral_sub (hi i) hi₀, ← Integrable.toL1_sub _ _ _ hB₀,
      L1.norm_of_fun_eq_integral_norm, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae ((hi i).sub hi₀).norm (((hB i).sub hB₀).norm.const_mul M)
    filter_upwards [hbound] with x hx
    simp only [← smul_sub, norm_smul, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hn
    (by simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hconv)))

end TestConvergence

section ActionConvergence

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable [TopologicalSpace.SeparableSpace F]
variable {μ : Measure X} [SFinite μ]
variable {r : ℕ → X → ℝ} {s : X → ℝ} {B : ℕ → X → F} {B₀ : X → F}

/-- Strong L1 convergence of the actual density and current, together with
an upper action bound by the limiting action, forces convergence of the
extended actions. Infinite limiting action is included. -/
theorem tendsto_action_of_toL1_and_le
    (hr : ∀ n, Integrable (r n) μ) (hs : Integrable s μ)
    (hrn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ r n x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hB : ∀ n, Integrable (B n) μ) (hB₀ : Integrable B₀ μ)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hBconv : Tendsto (fun n => (hB n).toL1 (B n)) atTop (𝓝 (hB₀.toL1 B₀)))
    (hupper : ∀ n, (∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂μ) ≤
      ∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ) :
    Tendsto (fun n => ∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂μ) atTop
      (𝓝 (∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ)) := by
  have hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ →
      Tendsto (fun n => ∫ x in Set.univ, φ x • B n x ∂μ) atTop
        (𝓝 (∫ x in Set.univ, φ x • B₀ x ∂μ)) := by
    intro φ hφ hc _
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    simpa only [Measure.restrict_univ] using
      tendsto_integral_smul_of_tendsto_toL1 hB hB₀ hBconv
        hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hM (Set.mem_range_self x))
  have hlower : (∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≤
      liminf (fun n => ∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂μ) atTop := by
    have hl := lintegral_real_action_le_liminf_of_distributional_tendsto
      (μ := μ) (r := r) (s := s) (B := B) (B₀ := B₀) isOpen_univ
    simp only [Measure.restrict_univ] at hl
    exact hl hr hs hrn hsn
      (fun n => (hB n).locallyIntegrable.locallyIntegrableOn _)
      (hB₀.locallyIntegrable.locallyIntegrableOn _) (by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        simpa only [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm,
          Measure.restrict_univ] using tendsto_iff_norm_sub_tendsto_zero.mp hrconv)
      (by simpa only [Measure.restrict_univ] using hdist)
  exact tendsto_of_le_liminf_of_limsup_le hlower
    (limsup_le_of_le (h := Eventually.of_forall hupper))

/-- On a finite-action family, L1 density and current convergence and
convergence of the genuine actions imply strong convergence of the literal
normalized currents. The vacuum conditions are consequences of finite action. -/
theorem tendsto_normalized_fields_of_toL1_and_action
    (hr : ∀ n, Integrable (r n) μ) (hs : Integrable s μ)
    (hrn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ r n x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hB : ∀ n, Integrable (B n) μ) (hB₀ : Integrable B₀ μ)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hBconv : Tendsto (fun n => (hB n).toL1 (B n)) atTop (𝓝 (hB₀.toL1 B₀)))
    (hfinite : ∀ n, (∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂μ) ≠ ⊤)
    (hfinite₀ : (∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≠ ⊤)
    (henergy : Tendsto
      (fun n => ∫⁻ x, quadraticAction (r n x).toNNReal (B n x) ∂μ) atTop
      (𝓝 (∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ))) :
    Tendsto (fun n => eLpNorm
      (fun x => (Real.sqrt (r n x))⁻¹ • B n x - (Real.sqrt (s x))⁻¹ • B₀ x)
      2 μ) atTop (𝓝 0) := by
  have heq (f : X → ℝ) (V : X → F) (hf : Integrable f μ)
      (hV : Integrable V μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
      (ha : (∫⁻ x, quadraticAction (f x).toNNReal (V x) ∂μ) ≠ ⊤) :
      eLpNorm (fun x => (Real.sqrt (f x))⁻¹ • V x) 2 μ =
        (∫⁻ x, quadraticAction (f x).toNNReal (V x) ∂μ) ^ (1 / 2 : ℝ) := by
    have hm : AEStronglyMeasurable (fun x => (Real.sqrt (f x))⁻¹ • V x) μ := by
      simpa only [Pi.smul_def', Pi.inv_apply] using
        hf.aestronglyMeasurable.aemeasurable.sqrt.inv.aestronglyMeasurable.smul
          hV.aestronglyMeasurable
    rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hm,
      ← lintegral_real_action_eq_lintegral_norm_sq hn
        (ae_zero_of_real_action_ne_top hf.aestronglyMeasurable.aemeasurable hn
          hV.aestronglyMeasurable ha)]
  have hq₀ := memLp_inv_sqrt_smul_of_real_action hs.aestronglyMeasurable.aemeasurable
    hsn hB₀.aestronglyMeasurable hfinite₀
  have hzero : ∀ᵐ x ∂μ, s x = 0 → (Real.sqrt (s x))⁻¹ • B₀ x = 0 := by
    filter_upwards with x
    intro hx
    rw [hx, Real.sqrt_zero, inv_zero, zero_smul]
  have hnorm : Tendsto
      (fun n => eLpNorm (fun x => (Real.sqrt (r n x))⁻¹ • B n x) 2 μ) atTop
      (𝓝 (eLpNorm (fun x => (Real.sqrt (s x))⁻¹ • B₀ x) 2 μ)) := by
    rw [heq s B₀ hs hB₀ hsn hfinite₀]
    exact ((ENNReal.continuous_rpow_const.tendsto _).comp henergy).congr'
      (Eventually.of_forall fun n => (heq (r n) (B n) (hr n) (hB n) (hrn n) (hfinite n)).symm)
  have hdist : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ →
      Tendsto (fun n => ∫ x, φ x •
        (Real.sqrt (r n x) • ((Real.sqrt (r n x))⁻¹ • B n x)) ∂μ) atTop
        (𝓝 (∫ x, φ x • (Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B₀ x)) ∂μ)) := by
    intro φ hφ hc _
    obtain ⟨M, hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hn (n : ℕ) :
        (∫ x, φ x • (Real.sqrt (r n x) • ((Real.sqrt (r n x))⁻¹ • B n x)) ∂μ) =
          ∫ x, φ x • B n x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_sqrt_smul_inv_sqrt_smul_of_real_action
        (hr n).aestronglyMeasurable.aemeasurable (hrn n) (hB n).aestronglyMeasurable
        (hfinite n)] with x hx
      rw [hx]
    have hlim :
        (∫ x, φ x • (Real.sqrt (s x) • ((Real.sqrt (s x))⁻¹ • B₀ x)) ∂μ) =
          ∫ x, φ x • B₀ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_sqrt_smul_inv_sqrt_smul_of_real_action
        hs.aestronglyMeasurable.aemeasurable hsn hB₀.aestronglyMeasurable hfinite₀]
        with x hx
      rw [hx]
    rw [hlim]
    exact (tendsto_integral_smul_of_tendsto_toL1 hB hB₀ hBconv
      hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => hM (Set.mem_range_self x))).congr'
        (Eventually.of_forall fun n => (hn n).symm)
  have ht := eLpNorm_sub_tendsto_zero_of_weighted_distributional_tendsto
    (μ := μ) (r := r) (s := s)
    (q := fun n x => (Real.sqrt (r n x))⁻¹ • B n x)
    (q₀ := fun x => (Real.sqrt (s x))⁻¹ • B₀ x) isOpen_univ
  simp only [Measure.restrict_univ, Pi.sub_def] at ht
  exact ht hr hs hrn hsn (by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm,
      Measure.restrict_univ] using tendsto_iff_norm_sub_tendsto_zero.mp hrconv)
    hq₀ hzero hnorm hdist

/-- The finite-action conclusion holds along any countably generated
parameter filter. Neither action convergence nor vacuum identities are
assumed: the former follows from L1 convergence and the action bound, and
the latter from finiteness. -/
theorem tendsto_normalized_fields_of_toL1_and_le
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {r : ι → X → ℝ} {B : ι → X → F}
    (hr : ∀ i, Integrable (r i) μ) (hs : Integrable s μ)
    (hrn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ r i x) (hsn : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hB : ∀ i, Integrable (B i) μ) (hB₀ : Integrable B₀ μ)
    (hrconv : Tendsto (fun i => (hr i).toL1 (r i)) l (𝓝 (hs.toL1 s)))
    (hBconv : Tendsto (fun i => (hB i).toL1 (B i)) l (𝓝 (hB₀.toL1 B₀)))
    (hupper : ∀ i, (∫⁻ x, quadraticAction (r i x).toNNReal (B i x) ∂μ) ≤
      ∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ)
    (hfinite : (∫⁻ x, quadraticAction (s x).toNNReal (B₀ x) ∂μ) ≠ ⊤) :
    Tendsto (fun i => eLpNorm
      (fun x => (Real.sqrt (r i x))⁻¹ • B i x - (Real.sqrt (s x))⁻¹ • B₀ x)
      2 μ) l (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  exact tendsto_normalized_fields_of_toL1_and_action
    (fun n => hr (u n)) hs (fun n => hrn (u n)) hsn
    (fun n => hB (u n)) hB₀ (hrconv.comp hu) (hBconv.comp hu)
    (fun n => ne_top_of_le_ne_top hfinite (hupper (u n))) hfinite
    (tendsto_action_of_toL1_and_le (fun n => hr (u n)) hs (fun n => hrn (u n)) hsn
      (fun n => hB (u n)) hB₀ (hrconv.comp hu) (hBconv.comp hu)
      (fun n => hupper (u n)))

end ActionConvergence

section Galilean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
variable {ν : Measure ℝ} [SFinite ν] [IsLocallyFiniteMeasure ν]

/-- The source's literal scaled Galilean convolution of a finite-action
density-current pair has globally strongly convergent normalized currents.
All approximation properties and action convergence are proved. The field
itself is assumed only measurable; its L1 integrability follows from action. -/
theorem tendsto_normalized_scaled_galilean_convolution
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) (hεconv : Tendsto ε l (𝓝 0))
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    {B : Z → F} (hB : AEStronglyMeasurable B (ν.prod volume))
    (hfinite : (∫⁻ z, quadraticAction (r z).toNNReal (B z) ∂ν.prod volume) ≠ ⊤) :
    Tendsto (fun i => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - z.1 • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      (((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - z.1 • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2) -
      (Real.sqrt (r z))⁻¹ • B z) 2 (ν.prod volume)) l (𝓝 0) := by
  have hBi : Integrable B (ν.prod volume) := integrable_field_of_real_action hr hrn hB hfinite
  let R (i : ι) (z : Z) :=
    ((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - z.1 • y.2, y.2))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C (i : ι) (z : Z) :=
    ((fun y : P => scaledPhaseKernel θ (ε i) (y.1 - z.1 • y.2, y.2))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2
  have hk (i : ι) : Integrable (scaledPhaseKernel θ (ε i)) volume :=
    integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) (hε i)
  have hRi (i : ι) : Integrable (R i) (ν.prod volume) :=
    integrable_galilean_convolution (hk i) hr
  have hCi (i : ι) : Integrable (C i) (ν.prod volume) :=
    integrable_galilean_convolution (hk i) hBi
  have hRn (i : ι) : ∀ᵐ z ∂ν.prod volume, 0 ≤ R i z := by
    simpa only [R, galilean_convolution_eq_average, smul_eq_mul] using
      ae_nonneg_weighted_average continuous_galileanTranslation.measurable
        (measurePreserving_galileanTranslation ν)
        (Eventually.of_forall (scaledPhaseKernel_nonneg hθn (hε i))) hrn
  have hupper (i : ι) :
      (∫⁻ z, quadraticAction (R i z).toNNReal (C i z) ∂ν.prod volume) ≤
        ∫⁻ z, quadraticAction (r z).toNNReal (B z) ∂ν.prod volume :=
    lintegral_action_galilean_convolution_le (hk i)
      (Eventually.of_forall (scaledPhaseKernel_nonneg hθn (hε i)))
      (integral_scaledPhaseKernel hmass (hε i)) hr hrn hBi
  exact tendsto_normalized_fields_of_toL1_and_le hRi hr hRn hrn hCi hBi
    (tendsto_toL1_scaled_galilean_convolution hθ hc hθn hmass hε hεconv hr)
    (tendsto_toL1_scaled_galilean_convolution hθ hc hθn hmass hε hεconv hBi)
    hupper hfinite

/-- Strong convergence of the normalized uncorrected source currents along
the full positive epsilon limit, with the literal scaled kernel displayed. -/
theorem tendsto_normalized_galilean_convolution_zero_right
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    {B : Z → F} (hB : AEStronglyMeasurable B (ν.prod volume))
    (hfinite : (∫⁻ z, quadraticAction (r z).toNNReal (B z) ∂ν.prod volume) ≠ ⊤) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2) -
      (Real.sqrt (r z))⁻¹ • B z) 2 (ν.prod volume)) (𝓝[>] 0) (𝓝 0) := by
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have h := tendsto_normalized_scaled_galilean_convolution hθ hc hθn hmass
    (fun a : {a : ℝ // 0 < a} => a.property) hconv hr hrn hB hfinite
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  rw [← hmap]
  exact tendsto_map'_iff.mpr h

end Galilean

end SpaceTimeHWI.Analysis

end
