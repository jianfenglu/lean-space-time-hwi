/-
Convex stress integration by parts via smooth mollification and radial cutoffs.
-/
module

public import SpaceTimeHWI.Analysis.ConvexAlexandrov
public import SpaceTimeHWI.Analysis.ConvexMollifyHessian
public import SpaceTimeHWI.Analysis.EnergyCutoff
public import SpaceTimeHWI.Analysis.StandardMollifier
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex stress integration by parts (`eq:bv-stress`, `eq:bv-stress2`)

This file builds the static BV/Alexandrov integration-by-parts bounds needed for
Section 4 (`lem:regular-comparison`):

1. PSD matrix trace and entry bounds (`trace_mul_nonneg_of_posSemidef`,
   `trace_mul_le_mul_trace`, `abs_entry_le_avg_diag_of_posSemidef`,
   `sum_abs_entry_le_mul_trace`).
2. Matrix divergence `divMat` and smooth compactly supported IBP
   (`integral_inner_divMat_eq_neg_integral_trace`).
3. Compactly supported convex stress IBP (`convex_stress_ibp_compact_le`) via
   mollified Hessians and Fatou's lemma.
4. Global cutoff convex stress IBP (`convex_stress_ibp_le`) and its displacement
   form (`convex_displacement_stress_ibp_le`).
-/

public section

open MeasureTheory Filter Set Metric Matrix
open scoped BigOperators RealInnerProductSpace Topology ContDiff Matrix NNReal

namespace SpaceTimeHWI.Transport

section MatrixBounds

variable {d : ℕ}

theorem trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * diagonal ev * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using h
  have hcyc : (A * B).trace = (diagonal ev * (Uᴴ * B * U)).trace := by
    rw [hspec]
    calc
      (U * diagonal ev * Uᴴ * B).trace
        = (U * (diagonal ev * Uᴴ * B)).trace := by simp [Matrix.mul_assoc]
      _ = (diagonal ev * Uᴴ * B * U).trace := Matrix.trace_mul_comm _ _
      _ = (diagonal ev * (Uᴴ * B * U)).trace := by simp [Matrix.mul_assoc]
  have hC : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hB.conjTranspose_mul_mul_same U
  rw [hcyc]
  dsimp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diagonal_mul]
  exact mul_nonneg (hA.eigenvalues_nonneg i) hC.diag_nonneg

theorem trace_mul_le_mul_trace {A B : Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hA : (C • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace ≤ C * B.trace := by
  have hnn := trace_mul_nonneg_of_posSemidef hA hB
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at hnn
  linarith

theorem abs_entry_le_avg_diag_of_posSemidef {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (i j : Fin d) : |A i j| ≤ (A i i + A j j) / 2 := by
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg hA.diag_nonneg]
    linarith
  · have hsym : A j i = A i j := by
      have h := congrFun (congrFun hA.isHermitian.eq i) j
      simpa using h
    have hplus := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j 1)
    have hminus := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j 1)
    have hcalc1 : (star (Pi.single i (1 : ℝ) + Pi.single j 1)) ⬝ᵥ
        (A *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1)) = A i i + A j j + 2 * A i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, add_mul, mul_add,
        Finset.sum_add_distrib, hsym]
      ring
    have hcalc2 : (star (Pi.single i (1 : ℝ) - Pi.single j 1)) ⬝ᵥ
        (A *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1)) = A i i + A j j - 2 * A i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, sub_mul, mul_sub,
        Finset.sum_sub_distrib, hsym]
      ring
    rw [hcalc1] at hplus
    rw [hcalc2] at hminus
    rw [abs_le]
    constructor <;> linarith

theorem sum_abs_entry_le_mul_trace {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ∑ i : Fin d, ∑ j : Fin d, |A i j| ≤ (d : ℝ) * A.trace := by
  calc
    ∑ i : Fin d, ∑ j : Fin d, |A i j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (A i i + A j j) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact abs_entry_le_avg_diag_of_posSemidef hA i j
    _ = (d : ℝ) * A.trace := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_comm (s := Finset.univ)]
        simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag]
        ring

private lemma posSemidef_smul_nonneg {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hA.isHermitian.smul (IsSelfAdjoint.all c), fun x => by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)⟩

end MatrixBounds

section Helpers

private lemma continuous_finsetSum {α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finsetSum {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {ι : Type*} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Helpers

section Fatou

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma measurable_gradient_euclid {ψ : V → ℝ} : Measurable (gradient ψ : V → V) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ ψ)

private lemma gradient_bound_on_closedBall {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (x₀ : V) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall x₀ R, ‖gradient ψ z‖ ≤ K := by
  have hloc : ∀ y : V, ∃ K_y : ℝ≥0, ∃ r_y : ℝ, 0 < r_y ∧
      LipschitzOnWith K_y ψ (ball y r_y) := by
    intro y
    obtain ⟨K_y, t, ht, hLip⟩ := hψ.locallyLipschitzOn isOpen_univ (mem_univ y)
    rw [nhdsWithin_univ] at ht
    obtain ⟨r_y, hr_y, hrt⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨K_y, r_y, hr_y, hLip.mono hrt⟩
  choose K_y r_y hr_y hLip_y using hloc
  have hcov : closedBall x₀ R ⊆ ⋃ y : V, ball y (r_y y) := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, mem_ball_self (hr_y z)⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun y : V => ball y (r_y y)) (fun y => isOpen_ball) hcov
  refine ⟨((s.sup K_y : ℝ≥0) : ℝ), NNReal.coe_nonneg _, fun z hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hf := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hzy) (hLip_y y)
  have hle : (K_y y : ℝ) ≤ (s.sup K_y : ℝ≥0) := NNReal.coe_le_coe.mpr (Finset.le_sup hy)
  refine le_trans ?_ hle
  simpa [gradient, LinearIsometryEquiv.norm_map] using hf

private theorem integrable_and_integral_le_of_tendsto_nonneg
    (f_n : ℕ → V → ℝ) (f : V → ℝ) (b : ℕ → ℝ) (B : ℝ)
    (hf_int : ∀ n, Integrable (f_n n) (volume : Measure V))
    (hf_nn : ∀ n x, 0 ≤ f_n n x)
    (htend : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun n => f_n n x) atTop (𝓝 (f x)))
    (hle : ∀ n, ∫ x, f_n n x ≤ b n)
    (hb : Tendsto b atTop (𝓝 B)) :
    Integrable f (volume : Measure V) ∧ ∫ x, f x ≤ B := by
  have hB_nn : 0 ≤ B := ge_of_tendsto hb
    (Eventually.of_forall fun n => (integral_nonneg (hf_nn n)).trans (hle n))
  have hf_nn_ae : ∀ᵐ x ∂(volume : Measure V), 0 ≤ f x :=
    htend.mono fun x hx => ge_of_tendsto hx (Eventually.of_forall fun n => hf_nn n x)
  have hf_meas : AEStronglyMeasurable f (volume : Measure V) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf_int n).aestronglyMeasurable) htend
  have hfatou : ∫⁻ x, ENNReal.ofReal (f x) ∂(volume : Measure V) ≤ ENNReal.ofReal B := by
    have h_ae_eq : (fun x => ENNReal.ofReal (f x)) =ᵐ[(volume : Measure V)]
        fun x => liminf (fun n => ENNReal.ofReal (f_n n x)) atTop := by
      filter_upwards [htend] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto (f x)).comp hx).liminf_eq.symm
    have h_aem : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (f_n n x)) (volume : Measure V) :=
      fun n => (hf_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have h_lim : liminf (fun n => ∫⁻ x, ENNReal.ofReal (f_n n x) ∂(volume : Measure V)) atTop ≤
        ENNReal.ofReal B := by
      have h_b : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 (ENNReal.ofReal B)) :=
        (ENNReal.continuous_ofReal.tendsto B).comp hb
      rw [← h_b.liminf_eq]
      refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n))]
      exact ENNReal.ofReal_le_ofReal (hle n)
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂(volume : Measure V)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f_n n x)) atTop ∂(volume : Measure V) :=
          lintegral_congr_ae h_ae_eq
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f_n n x) ∂(volume : Measure V)) atTop :=
          lintegral_liminf_le' h_aem
      _ ≤ ENNReal.ofReal B := h_lim
  have hfin : HasFiniteIntegral f (volume : Measure V) := by
    rw [hasFiniteIntegral_iff_norm]
    have h_enorm : (fun x => ENNReal.ofReal ‖f x‖) =ᵐ[(volume : Measure V)]
        fun x => ENNReal.ofReal (f x) :=
      hf_nn_ae.mono fun x hx => by simp only [Real.norm_of_nonneg hx]
    rw [lintegral_congr_ae h_enorm]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf_meas, hfin⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal ⟨hf_meas, hfin⟩ hf_nn_ae]
  exact hfatou

end Fatou

section MatrixDivergence

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

@[expose] noncomputable def divMat (M : V → Matrix (Fin d) (Fin d) ℝ) (x : V) : V :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i =>
    ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ))

private lemma divMat_apply (M : V → Matrix (Fin d) (Fin d) ℝ) (x : V) (i : Fin d) :
    divMat M x i = ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ)) :=
  rfl

private lemma continuous_divMat {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j)) :
    Continuous (divMat M) := by
  rw [show divMat M = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i =>
      ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ)) from rfl]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((hM i j).continuous_fderiv (by simp)).clm_apply continuous_const

private lemma divMat_eq_zero_of_notMem_tsupport {M : V → Matrix (Fin d) (Fin d) ℝ} {x : V}
    (hx : x ∉ tsupport M) : divMat M x = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  have hzero : ∀ i j : Fin d, fderiv ℝ (fun y : V => M y i j) x = 0 := by
    intro i j
    have hev : (fun y : V => M y i j) =ᶠ[𝓝 x] 0 :=
      hx.mono fun y hy => by simp [hy]
    rw [hev.fderiv_eq]
    simp
  ext i
  simp [divMat_apply, hzero]

private lemma tsupport_divMat_subset {M : V → Matrix (Fin d) (Fin d) ℝ} :
    tsupport (divMat M) ⊆ tsupport M := by
  intro x hx
  by_contra hxM
  rw [notMem_tsupport_iff_eventuallyEq] at hxM
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hxM
  have hev : divMat M =ᶠ[𝓝 x] 0 := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => ?_
    refine divMat_eq_zero_of_notMem_tsupport ?_
    rw [notMem_tsupport_iff_eventuallyEq]
    exact Filter.eventually_of_mem (hU_open.mem_nhds hy) fun z hz => hU_sub hz
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx

private lemma fderiv_eq_zero_of_notMem_tsupport {g : V → ℝ} {x : V} (hx : x ∉ tsupport g) :
    fderiv ℝ g x = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  rw [hx.fderiv_eq]
  simp

private lemma integral_mul_fderiv_eq_neg_integral_fderiv_mul
    {f g : V → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hg_supp : HasCompactSupport g) (w : V) :
    ∫ x : V, f x * fderiv ℝ g x w = - ∫ x : V, fderiv ℝ f x w * g x := by
  obtain ⟨R, hK_sub⟩ := hg_supp.isCompact.isBounded.subset_ball (0 : V)
  let R₁ : ℝ := max R 0 + ‖w‖
  let K₁ : Set V := closedBall (0 : V) R₁
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall (0 : V) R₁
  have hK₁_meas : MeasurableSet K₁ := measurableSet_closedBall
  have hK₁_fin : (volume : Measure V) K₁ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hout_g : ∀ t ∈ ball (0 : ℝ) 1, ∀ x ∉ K₁, x - t • w ∉ tsupport g := by
    intro t ht x hx hmem
    have hxb : ‖x - t • w‖ < R := mem_ball_zero_iff.mp (hK_sub hmem)
    have ht1 : ‖t‖ < 1 := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht
    have htri : ‖x‖ ≤ ‖x - t • w‖ + ‖t • w‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - t • w) (t • w)
    have htw : ‖t • w‖ ≤ ‖w‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg w) ht1.le
    have hle : ‖x‖ ≤ R₁ := by linarith [le_max_left R 0]
    exact hx (mem_closedBall_zero_iff.mpr hle)
  have hout_g0 : ∀ x ∉ K₁, x ∉ tsupport g := by
    intro x hx
    simpa [zero_smul, sub_zero] using hout_g 0 (mem_ball_self one_pos) x hx
  let G : ℝ → V → ℝ := fun t x => f (x + t • w) * g x
  have hG_deriv : HasDerivAt (fun t : ℝ => ∫ x : V, G t x)
      (∫ x : V, fderiv ℝ f x w * g x) 0 := by
    have hF1 : ContinuousOn G.uncurry (ball (0 : ℝ) 1 ×ˢ K₁) := by
      refine Continuous.continuousOn ?_
      exact (hf.continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))).mul
        (hg.continuous.comp continuous_snd)
    have hF2 : ∀ x ∈ K₁, DifferentiableOn ℝ (fun t : ℝ => G t x) (ball (0 : ℝ) 1) := by
      intro x _
      exact (((hf.differentiable (by simp)).comp
        (differentiable_id.smul_const w |>.const_add x)).mul_const (g x)).differentiableOn
    have hF3_eq : ∀ p : ℝ × V, fderiv ℝ (fun t : ℝ => G t p.2) p.1 =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ f (p.2 + p.1 • w) w * g p.2) := by
      intro p
      have hlin : HasDerivAt (fun t : ℝ => p.2 + t • w) w p.1 := by
        simpa using ((hasDerivAt_id p.1).smul_const w).const_add p.2
      have hdf := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.1 hlin).mul_const
        (g p.2)
      have hdf' : HasDerivAt (fun t : ℝ => G t p.2) ((fderiv ℝ f (p.2 + p.1 • w)) w * g p.2) p.1 :=
        hdf
      rw [hdf'.hasFDerivAt.fderiv]
      ext
      simp [mul_comm]
    have hF3 : ContinuousOn (fun p : ℝ × V => fderiv ℝ (fun t : ℝ => G t p.2) p.1)
        (ball (0 : ℝ) 1 ×ˢ K₁) := by
      rw [show (fun p : ℝ × V => fderiv ℝ (fun t : ℝ => G t p.2) p.1) =
          fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight
            (fderiv ℝ f (p.2 + p.1 • w) w * g p.2) from funext hF3_eq]
      refine Continuous.continuousOn ?_
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous).comp ?_
      exact (((hf.continuous_fderiv (by simp)).comp
            (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
          continuous_const).mul (hg.continuous.comp continuous_snd)
    have hres := hasFDerivAt_integral_of_continuousOn_fderiv (ball_mem_nhds (0 : ℝ) one_pos)
      hK₁_comp hK₁_meas hK₁_fin Subset.rfl hF1 hF2 hF3
    have h_eq : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ x : V, G t x = ∫ x in K₁, G t x := by
      refine Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) one_pos) fun t _ => ?_
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      simp [G, image_eq_zero_of_notMem_tsupport (hout_g0 x hx)]
    have hderiv_res := hres.hasDerivAt.congr_of_eventuallyEq h_eq
    convert hderiv_res using 1
    rw [ContinuousLinearMap.integral_apply]
    · have hid_int : (fun x : V => (fderiv ℝ (fun t : ℝ => G t x) 0) (1 : ℝ)) =
          fun x => fderiv ℝ f x w * g x := by
        funext x
        rw [hF3_eq (0, x)]
        simp [zero_smul]
      rw [setIntegral_congr_fun hK₁_meas fun x _ => congrFun hid_int x]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (hout_g0 x hx)]).symm
    · have hcont_p : ContinuousOn (fun x : V => fderiv ℝ (fun t : ℝ => G t x) 0) K₁ :=
        hF3.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun x hx =>
          ⟨mem_ball_self one_pos, hx⟩
      exact hcont_p.integrableOn_compact hK₁_comp
  let H : ℝ → V → ℝ := fun t x => f x * g (x - t • w)
  have hH_deriv : HasDerivAt (fun t : ℝ => ∫ x : V, H t x)
      (- ∫ x : V, f x * fderiv ℝ g x w) 0 := by
    have hF1 : ContinuousOn H.uncurry (ball (0 : ℝ) 1 ×ˢ K₁) := by
      refine Continuous.continuousOn ?_
      exact (hf.continuous.comp continuous_snd).mul
        (hg.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const)))
    have hF2 : ∀ x ∈ K₁, DifferentiableOn ℝ (fun t : ℝ => H t x) (ball (0 : ℝ) 1) := by
      intro x _
      exact ((hg.differentiable (by simp)).comp
        ((differentiable_id.smul_const w).const_sub x) |>.const_mul (f x)).differentiableOn
    have hF3_eq : ∀ p : ℝ × V, fderiv ℝ (fun t : ℝ => H t p.2) p.1 =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (-(f p.2 * fderiv ℝ g (p.2 - p.1 • w) w)) := by
      intro p
      have hlin : HasDerivAt (fun t : ℝ => p.2 - t • w) (-w) p.1 := by
        simpa using ((hasDerivAt_id p.1).smul_const w).const_sub p.2
      have hdf := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.1 hlin).const_mul
        (f p.2)
      have hdf' : HasDerivAt (fun t : ℝ => H t p.2) (f p.2 * (fderiv ℝ g (p.2 - p.1 • w)) (-w)) p.1 :=
        hdf
      rw [hdf'.hasFDerivAt.fderiv]
      ext
      simp [map_neg]
    have hF3 : ContinuousOn (fun p : ℝ × V => fderiv ℝ (fun t : ℝ => H t p.2) p.1)
        (ball (0 : ℝ) 1 ×ˢ K₁) := by
      rw [show (fun p : ℝ × V => fderiv ℝ (fun t : ℝ => H t p.2) p.1) =
          fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight
            (-(f p.2 * fderiv ℝ g (p.2 - p.1 • w) w)) from funext hF3_eq]
      refine Continuous.continuousOn ?_
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous).comp ?_
      exact ((hf.continuous.comp continuous_snd).mul
        (((hg.continuous_fderiv (by simp)).comp
          (continuous_snd.sub (continuous_fst.smul continuous_const))).clm_apply
            continuous_const)).neg
    have hres := hasFDerivAt_integral_of_continuousOn_fderiv (ball_mem_nhds (0 : ℝ) one_pos)
      hK₁_comp hK₁_meas hK₁_fin Subset.rfl hF1 hF2 hF3
    have h_eq : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ x : V, H t x = ∫ x in K₁, H t x := by
      refine Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) one_pos) fun t ht => ?_
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      simp [H, image_eq_zero_of_notMem_tsupport (hout_g t ht x hx)]
    have hderiv_res := hres.hasDerivAt.congr_of_eventuallyEq h_eq
    convert hderiv_res using 1
    rw [ContinuousLinearMap.integral_apply]
    · have hid_int : (fun x : V => (fderiv ℝ (fun t : ℝ => H t x) 0) (1 : ℝ)) =
          fun x => -(f x * fderiv ℝ g x w) := by
        funext x
        rw [hF3_eq (0, x)]
        simp [zero_smul]
      rw [setIntegral_congr_fun hK₁_meas fun x _ => congrFun hid_int x, integral_neg]
      congr 1
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [fderiv_eq_zero_of_notMem_tsupport (hout_g0 x hx)]).symm
    · have hcont_p : ContinuousOn (fun x : V => fderiv ℝ (fun t : ℝ => H t x) 0) K₁ :=
        hF3.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun x hx =>
          ⟨mem_ball_self one_pos, hx⟩
      exact hcont_p.integrableOn_compact hK₁_comp
  have heq_GH : (fun t : ℝ => ∫ x : V, G t x) = fun t => ∫ x : V, H t x := by
    funext t
    calc
      ∫ x : V, f (x + t • w) * g x
        = ∫ x : V, f (x + t • w) * g ((x + t • w) - t • w) := by
          congr 1; funext x; rw [add_sub_cancel_right]
      _ = ∫ y : V, f y * g (y - t • w) :=
          integral_add_right_eq_self (fun y => f y * g (y - t • w)) (t • w)
  rw [heq_GH] at hG_deriv
  linarith [hG_deriv.unique hH_deriv]

theorem integral_inner_divMat_eq_neg_integral_trace
    {F : V → V} (hF : ContDiff ℝ 1 F)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j))
    (hM_supp : HasCompactSupport M) (hM_symm : ∀ x, (M x).IsSymm) :
    ∫ x : V, ⟪F x, divMat M x⟫ =
      - ∫ x : V, (M x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ F x)).trace := by
  have hF_coord : ∀ i : Fin d, ContDiff ℝ 1 (fun x : V => F x i) := fun i => by
    change ContDiff ℝ 1 ((EuclideanSpace.proj i) ∘ F)
    exact (EuclideanSpace.proj i).contDiff.comp hF
  have hM_supp_coord : ∀ i j : Fin d, HasCompactSupport (fun x : V => M x i j) := by
    intro i j
    change HasCompactSupport ((fun A : Matrix (Fin d) (Fin d) ℝ => A i j) ∘ M)
    exact hM_supp.comp_left rfl
  have hLHS_int : ∀ i j : Fin d,
      Integrable (fun x : V => F x i * fderiv ℝ (fun y => M y i j) x (EuclideanSpace.single j (1 : ℝ)))
        volume := by
    intro i j
    have hc : Continuous (fun x : V =>
        F x i * fderiv ℝ (fun y => M y i j) x (EuclideanSpace.single j (1 : ℝ))) :=
      (hF_coord i).continuous.mul
        (((hM i j).continuous_fderiv (by simp)).clm_apply continuous_const)
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hM_supp.isCompact ?_)
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    exact hx (by
      have hev : (fun y : V => M y i j) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hmem).mono fun y hy => by simp [hy]
      simp [hev.fderiv_eq])
  have hRHS_int : ∀ i j : Fin d,
      Integrable (fun x : V =>
        fderiv ℝ (fun y => F y i) x (EuclideanSpace.single j (1 : ℝ)) * M x i j) volume := by
    intro i j
    have hc : Continuous (fun x : V =>
        fderiv ℝ (fun y => F y i) x (EuclideanSpace.single j (1 : ℝ)) * M x i j) :=
      (((hF_coord i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (hM i j).continuous
    exact hc.integrable_of_hasCompactSupport ((hM_supp_coord i j).mul_left)
  have hLHS_sum :
      ∫ x : V, ⟪F x, divMat M x⟫ =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : V, F x i * fderiv ℝ (fun y => M y i j) x (EuclideanSpace.single j (1 : ℝ)) := by
    have hpt : (fun x : V => ⟪F x, divMat M x⟫) = fun x =>
        ∑ i : Fin d, ∑ j : Fin d,
          F x i * fderiv ℝ (fun y => M y i j) x (EuclideanSpace.single j (1 : ℝ)) := by
      funext x
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, divMat_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hLHS_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ => hLHS_int i j
  have hRHS_sum :
      ∫ x : V, (M x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ F x)).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : V, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single j (1 : ℝ)) * M x i j := by
    have hpt : (fun x : V =>
        (M x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ F x)).trace) = fun x =>
        ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fun y => F y i) x (EuclideanSpace.single j (1 : ℝ)) * M x i j := by
      funext x
      dsimp only [Matrix.trace, Matrix.diag]
      simp only [Matrix.mul_apply, SpaceTimeHWI.Analysis.toMatrixEuclidean_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : M x j i = M x i j := (congrFun (congrFun (hM_symm x).eq j) i).symm
      have hcoord : fderiv ℝ (fun y : V => F y i) x =
          (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp (fderiv ℝ F x) := by
        change fderiv ℝ (fun y : V => (EuclideanSpace.proj i : V →L[ℝ] ℝ) (F y)) x = _
        exact ((EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x
          ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
      rw [hsym, hcoord]
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      exact mul_comm _ _
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hRHS_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ => hRHS_int i j
  rw [hLHS_sum, hRHS_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_mul_fderiv_eq_neg_integral_fderiv_mul (hF_coord i) (hM i j)
    (hM_supp_coord i j) (EuclideanSpace.single j (1 : ℝ))

end MatrixDivergence

section CompactConvexStressIBP

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

theorem convex_stress_ibp_compact_le {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j))
    (hM_supp : HasCompactSupport M) (hM_psd : ∀ x, (M x).PosSemidef) :
    Integrable (fun x : V => (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) volume ∧
      ∫ x : V, (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace ≤
        - ∫ x : V, ⟪gradient ψ x, divMat M x⟫ := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let F : ℕ → V → V := fun n => SpaceTimeHWI.Analysis.mollifyGradient ψ (ε n)
  let f_n : ℕ → V → ℝ := fun n x =>
    (M x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (F n) x)).trace
  let f : V → ℝ := fun x => (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace
  let b : ℕ → ℝ := fun n => - ∫ x : V, ⟪F n x, divMat M x⟫
  let B : ℝ := - ∫ x : V, ⟪gradient ψ x, divMat M x⟫
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε_pos⟩
  have hM_symm : ∀ x, (M x).IsSymm := fun x => (hM_psd x).isHermitian
  have hdiv_cont : Continuous (divMat M) := continuous_divMat hM
  have hdiv_supp : HasCompactSupport (divMat M) :=
    HasCompactSupport.of_support_subset_isCompact hM_supp.isCompact
      ((subset_tsupport (divMat M)).trans tsupport_divMat_subset)
  have hFn_c1 : ∀ n, ContDiff ℝ 1 (F n) := fun n =>
    SpaceTimeHWI.Analysis.contDiff_one_mollifyGradient hψ (hε_pos n)
  have hf_n_int : ∀ n, Integrable (f_n n) (volume : Measure V) := by
    intro n
    have hc : Continuous (f_n n) := by
      rw [show f_n n = fun x =>
          ∑ i : Fin d, ∑ j : Fin d,
            M x i j * (SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (F n) x)) j i by
        funext x; simp [f_n, Matrix.trace, Matrix.diag, Matrix.mul_apply]]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      refine (hM i j).continuous.mul ?_
      have hfd := (hFn_c1 n).continuous_fderiv (by simp)
      rw [show (fun x => (SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (F n) x)) j i) =
          fun x => ⟪EuclideanSpace.basisFun (Fin d) ℝ j,
            (fderiv ℝ (F n) x) (EuclideanSpace.basisFun (Fin d) ℝ i)⟫ from funext fun x =>
          SpaceTimeHWI.Analysis.toMatrixEuclidean_apply _ j i]
      exact continuous_inner.comp (continuous_const.prodMk (hfd.clm_apply continuous_const))
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hM_supp.isCompact ?_)
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxM
    exact hx (by simp [f_n, image_eq_zero_of_notMem_tsupport hxM])
  have hf_n_nn : ∀ n x, 0 ≤ f_n n x := fun n x =>
    trace_mul_nonneg_of_posSemidef (hM_psd x)
      (SpaceTimeHWI.Analysis.posSemidef_toMatrixEuclidean_fderiv_mollifyGradient hψ (hε_pos n) x)
  have htend_fn : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun n => f_n n x) atTop (𝓝 (f x)) := by
    filter_upwards [SpaceTimeHWI.Analysis.volume_alexandrovSet_compl_eq_zero hψ] with x hx
    have hgrad_lim : Tendsto
        (fun n => SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (F n) x))
        atTop (𝓝 (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x)) :=
      (SpaceTimeHWI.Analysis.tendsto_toMatrixEuclidean_fderiv_mollifyGradient hψ
        (by simpa using hx)).comp hε_tend
    change Tendsto (fun n => ∑ i : Fin d, ∑ j : Fin d,
        M x i j * (SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ (F n) x)) j i)
      atTop (𝓝 (∑ i : Fin d, ∑ j : Fin d,
        M x i j * (SpaceTimeHWI.Analysis.alexandrovMatrix ψ x) j i))
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hcont_ji : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A j i) :=
      (continuous_apply i).comp (continuous_apply j : Continuous fun A : Fin d → (Fin d → ℝ) => A j)
    exact tendsto_const_nhds.mul ((hcont_ji.tendsto _).comp hgrad_lim)
  have hle_fn : ∀ n, ∫ x, f_n n x ≤ b n := fun n => by
    have hibp := integral_inner_divMat_eq_neg_integral_trace (hFn_c1 n) hM hM_supp hM_symm
    linarith
  obtain ⟨K, hK_bd⟩ : ∃ C : ℝ, ∀ x : V, ‖divMat M x‖ ≤ C :=
    hdiv_cont.bounded_above_of_compact_support hdiv_supp
  have hK_nn : 0 ≤ K := (norm_nonneg (divMat M 0)).trans (hK_bd 0)
  have hF_int_inner : ∀ n, Integrable (fun x : V => ⟪F n x, divMat M x⟫) volume := by
    intro n
    exact ((hFn_c1 n).continuous.inner hdiv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hM_supp.isCompact fun x hx => by
        rw [Function.mem_support] at hx
        by_contra hxM
        exact hx (by simp [divMat_eq_zero_of_notMem_tsupport hxM]))
  have hg_int_inner : Integrable (fun x : V => ⟪gradient ψ x, divMat M x⟫) volume := by
    obtain ⟨R, hR_sub⟩ := hM_supp.isCompact.isBounded.subset_ball (0 : V)
    obtain ⟨Kg, hKg_nn, hKg⟩ := gradient_bound_on_closedBall hψ (0 : V) (max R 0) (le_max_right _ _)
    have hm : Measurable (fun x : V => ⟪gradient ψ x, divMat M x⟫) :=
      continuous_inner.measurable.comp
        ((measurable_gradient_euclid (d := d)).prodMk hdiv_cont.measurable)
    have hbd : Integrable (Set.indicator (tsupport M) (fun _ => Kg * K)) volume :=
      (integrableOn_const (hs := hM_supp.isCompact.measure_lt_top.ne)).integrable_indicator
        hM_supp.isCompact.measurableSet
    refine hbd.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hxM : x ∈ tsupport M
    · have hxb : x ∈ closedBall (0 : V) (max R 0) :=
        closedBall_subset_closedBall (le_max_left R 0)
          (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hR_sub hxM)).le)
      rw [Set.indicator_of_mem hxM, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hKg x hxb) (hK_bd x) (norm_nonneg _) hKg_nn)
    · rw [divMat_eq_zero_of_notMem_tsupport hxM, inner_zero_right, norm_zero,
        Set.indicator_of_notMem hxM]
  have hg_intOn : IntegrableOn (fun x : V => gradient ψ x) (tsupport M) volume := by
    obtain ⟨R, hR_sub⟩ := hM_supp.isCompact.isBounded.subset_ball (0 : V)
    obtain ⟨Kg, hKg_nn, hKg⟩ := gradient_bound_on_closedBall hψ (0 : V) (max R 0) (le_max_right _ _)
    refine (integrableOn_const (hs := hM_supp.isCompact.measure_lt_top.ne) (C := Kg)).mono'
      (measurable_gradient_euclid (d := d)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hM_supp.isCompact.measurableSet] with x hxM
    have hxb : x ∈ closedBall (0 : V) (max R 0) :=
      closedBall_subset_closedBall (le_max_left R 0)
        (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hR_sub hxM)).le)
    exact hKg x hxb
  have hF_intOn : ∀ n, IntegrableOn (fun x : V => K * ‖F n x - gradient ψ x‖) (tsupport M) volume := by
    intro n
    have hFn_intOn : IntegrableOn (F n) (tsupport M) volume :=
      (hFn_c1 n).continuous.continuousOn.integrableOn_compact hM_supp.isCompact
    exact (hFn_intOn.sub hg_intOn).norm.const_mul K
  have hb_tend : Tendsto b atTop (𝓝 B) := by
    have hset_tend : Tendsto (fun n => ∫ x in tsupport M, ‖F n x - gradient ψ x‖)
        atTop (𝓝 0) :=
      (SpaceTimeHWI.Analysis.tendsto_setIntegral_norm_mollifyGradient_sub hψ hM_supp.isCompact).comp
        hε_tend
    have hmul_tend : Tendsto (fun n => K * ∫ x in tsupport M, ‖F n x - gradient ψ x‖)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hset_tend
    rw [Metric.tendsto_atTop] at hmul_tend ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hmul_tend δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hdiff_bd : dist (b n) B ≤ K * ∫ x in tsupport M, ‖F n x - gradient ψ x‖ := by
      rw [Real.dist_eq]
      have hsub_eq : b n - B = ∫ x : V, ⟪gradient ψ x - F n x, divMat M x⟫ := by
        dsimp [b, B]
        rw [neg_sub_neg, ← integral_sub hg_int_inner (hF_int_inner n)]
        congr 1; funext x; rw [inner_sub_left]
      rw [hsub_eq]
      calc
        |∫ x : V, ⟪gradient ψ x - F n x, divMat M x⟫|
          ≤ ∫ x : V, ‖⟪gradient ψ x - F n x, divMat M x⟫‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ = ∫ x in tsupport M, ‖⟪gradient ψ x - F n x, divMat M x⟫‖ := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxM => ?_).symm
            simp [divMat_eq_zero_of_notMem_tsupport hxM]
        _ ≤ ∫ x in tsupport M, K * ‖F n x - gradient ψ x‖ := by
            refine setIntegral_mono_on ?_ (hF_intOn n) hM_supp.isCompact.measurableSet fun x _ => ?_
            · exact ((hg_int_inner.sub (hF_int_inner n)).congr
                (Eventually.of_forall fun x => (inner_sub_left _ _ _).symm)).norm.integrableOn
            · rw [Real.norm_eq_abs, ← norm_neg (F n x - gradient ψ x), neg_sub]
              exact (abs_real_inner_le_norm _ _).trans
                ((mul_le_mul_of_nonneg_left (hK_bd x) (norm_nonneg _)).trans_eq (mul_comm _ _))
        _ = K * ∫ x in tsupport M, ‖F n x - gradient ψ x‖ := integral_const_mul _ _
    have hn_lt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hK_nn (setIntegral_nonneg hM_supp.isCompact.measurableSet fun _ _ => norm_nonneg _))] at hn_lt
    exact hdiff_bd.trans_lt hn_lt
  exact integrable_and_integral_le_of_tendsto_nonneg f_n f b B hf_n_int hf_n_nn htend_fn hle_fn hb_tend

end CompactConvexStressIBP

section GlobalConvexStressIBP

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private lemma exists_radial_cutoff_seq :
    ∃ χ : ℕ → V → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ContDiff ℝ 1 (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ (n : ℕ) (x : V), 2 * (n + 1 : ℝ) ≤ ‖x‖ → χ n x = 0) ∧
      (∀ n, HasCompactSupport (χ n)) ∧
      (∀ x, ∀ᶠ n in atTop, χ n x = 1) ∧
      (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C / (n + 1 : ℝ)) := by
  obtain ⟨φ, K, hK, hφ_c, _, hφ01, hφ1, hφ0, hφd0, hφdb⟩ :=
    SpaceTimeHWI.Analysis.exists_smooth_energy_cutoff_profile
  let χ : ℕ → V → ℝ := fun n x => φ (‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2)
  refine ⟨χ, 4 * K, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hid : ContDiff ℝ ∞ (fun x : V => ⟪x, x⟫) := ContDiff.inner ℝ contDiff_id contDiff_id
    have hq : ContDiff ℝ ∞ (fun x : V => ‖x‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
      convert hid.div_const ((n + 1 : ℝ) ^ 2) using 1
      funext x
      rw [real_inner_self_eq_norm_sq]
    exact (hφ_c.comp hq).of_le (by simp)
  · exact fun n x => hφ01 _
  · intro n x hx
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hsq : 2 ≤ ‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    exact hφ0 _ hsq
  · intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (2 * (n + 1 : ℝ)))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hsq : 2 ≤ ‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    exact hx (hφ0 _ hsq)
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hRn : ‖x‖ ≤ (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hR : (0 : ℝ) < n + 1 := by positivity
    have hsq : ‖x‖ ^ 2 / (n + 1 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]
      nlinarith [norm_nonneg x]
    exact hφ1 _ hsq
  · intro n x
    let R : ℝ := (n + 1 : ℝ)
    have hR : 0 < R := by positivity
    let q : V → ℝ := fun y => ‖y‖ ^ 2 / R ^ 2
    have hsq_deriv : HasFDerivAt (fun y : V => ‖y‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x)) x := by
      have h1 := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
      convert h1 using 1
      · funext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext v
        simp [two_smul, real_inner_comm]
    have hq_deriv : HasFDerivAt q ((R ^ 2)⁻¹ • ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x))) x := by
      simpa [q, div_eq_inv_mul] using hsq_deriv.const_mul (R ^ 2)⁻¹
    have hφ_deriv : HasDerivAt φ (deriv φ (q x)) (q x) :=
      (hφ_c.differentiable (by simp) _).hasDerivAt
    have hχ_deriv : HasFDerivAt (χ n)
        (deriv φ (q x) • ((R ^ 2)⁻¹ • ((2 : ℝ) • (InnerProductSpace.toDual ℝ V x)))) x :=
      hφ_deriv.comp_hasFDerivAt x hq_deriv
    rw [hχ_deriv.fderiv]
    by_cases hgt : 2 < q x
    · rw [hφd0 (q x) (Or.inr hgt), zero_smul, norm_zero]
      positivity
    · push Not at hgt
      have hx_le : ‖x‖ ≤ 2 * R := by
        have h1 : ‖x‖ ^ 2 ≤ 2 * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hgt
        have h2 : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
        nlinarith [norm_nonneg x]
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
      calc
        |deriv φ (q x)| * ((R ^ 2)⁻¹ * (2 * ‖x‖))
          ≤ K * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by
            gcongr
            exact hφdb _
        _ = (4 * K) / R := by field_simp; ring

private lemma divMat_smul_cutoff {χ : V → ℝ} (hχ : ContDiff ℝ 1 χ)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j)) (x : V) :
    divMat (fun y => χ y • M y) x = χ x • divMat M x +
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i =>
        ∑ j : Fin d, M x i j * fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ))) := by
  ext i
  have hχd : DifferentiableAt ℝ χ x := (hχ.differentiable (by simp)) x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, divMat_apply]
  change ∑ j : Fin d, fderiv ℝ (fun y : V => (χ y • M y) i j) x (EuclideanSpace.single j (1 : ℝ)) =
    χ x * ∑ j : Fin d, fderiv ℝ (fun y : V => M y i j) x (EuclideanSpace.single j (1 : ℝ)) +
      ∑ j : Fin d, M x i j * fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hMd : DifferentiableAt ℝ (fun y : V => M y i j) x :=
    ((hM i j).differentiable (by simp)) x
  have hprod : HasFDerivAt (fun y : V => χ y * M y i j)
      (χ x • fderiv ℝ (fun y => M y i j) x + M x i j • fderiv ℝ χ x) x :=
    hχd.hasFDerivAt.mul hMd.hasFDerivAt
  have heq : (fun y : V => (χ y • M y) i j) = fun y => χ y * M y i j := by
    funext y; simp
  rw [heq, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma abs_inner_cutoffError_le {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {f' : V →L[ℝ] ℝ} {B : ℝ} (hB : ‖f'‖ ≤ B) (w : V) :
    |⟪w, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i =>
        ∑ j : Fin d, M i j * f' (EuclideanSpace.single j (1 : ℝ)))⟫| ≤
      ((d : ℝ) * B) * (M.trace * ‖w‖) := by
  have heq : ⟪w, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i =>
      ∑ j : Fin d, M i j * f' (EuclideanSpace.single j (1 : ℝ)))⟫ =
      ∑ i : Fin d, ∑ j : Fin d, w i * (M i j * f' (EuclideanSpace.single j (1 : ℝ))) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j : Fin d, M i j * f' (EuclideanSpace.single j (1 : ℝ))) * w i =
      ∑ j : Fin d, w i * (M i j * f' (EuclideanSpace.single j (1 : ℝ)))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  have hsingle : ∀ j : Fin d, ‖(EuclideanSpace.single j (1 : ℝ) : V)‖ ≤ 1 := by
    intro j
    rw [← EuclideanSpace.basisFun_apply]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one j |>.le
  calc
    |∑ i : Fin d, ∑ j : Fin d, w i * (M i j * f' (EuclideanSpace.single j (1 : ℝ)))|
      ≤ ∑ i : Fin d, |∑ j : Fin d, w i * (M i j * f' (EuclideanSpace.single j (1 : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |w i * (M i j * f' (EuclideanSpace.single j (1 : ℝ)))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (‖w‖ * B) * |M i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hwi : |w i| ≤ ‖w‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
        have hfi : |f' (EuclideanSpace.single j (1 : ℝ))| ≤ B := by
          have h1 := f'.le_opNorm (EuclideanSpace.single j (1 : ℝ))
          rw [Real.norm_eq_abs] at h1
          exact h1.trans ((mul_le_of_le_one_right (norm_nonneg f') (hsingle j)).trans hB)
        have hB_nn : 0 ≤ B := (norm_nonneg f').trans hB
        calc
          |w i| * (|M i j| * |f' (EuclideanSpace.single j (1 : ℝ))|)
            ≤ ‖w‖ * (|M i j| * B) :=
              mul_le_mul hwi (mul_le_mul_of_nonneg_left hfi (abs_nonneg _)) (by positivity)
                (norm_nonneg w)
          _ = (‖w‖ * B) * |M i j| := by ring
    _ = (‖w‖ * B) * ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (‖w‖ * B) * ((d : ℝ) * M.trace) := by
        have hB_nn : 0 ≤ B := (norm_nonneg f').trans hB
        exact mul_le_mul_of_nonneg_left (sum_abs_entry_le_mul_trace hM) (by positivity)
    _ = ((d : ℝ) * B) * (M.trace * ‖w‖) := by ring

private lemma tendsto_inner_divMat_cutoff
    {F : V → V} (hF_meas : Measurable F)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j))
    (hM_psd : ∀ x, (M x).PosSemidef)
    (hF_div : Integrable (fun x : V => ⟪F x, divMat M x⟫) volume)
    (hF_tr : Integrable (fun x : V => (M x).trace * ‖F x‖) volume)
    {χ : ℕ → V → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hχ_c1 : ∀ n, ContDiff ℝ 1 (χ n))
    (hχ_bd : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχ_one : ∀ x, ∀ᶠ n in atTop, χ n x = 1)
    (hχ_grad : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C / (n + 1 : ℝ)) :
    Tendsto (fun n : ℕ => ∫ x : V, ⟪F x, divMat (fun y => χ n y • M y) x⟫)
      atTop (𝓝 (∫ x : V, ⟪F x, divMat M x⟫)) := by
  let err : ℕ → V → ℝ := fun n x =>
    ⟪F x, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i =>
      ∑ j : Fin d, M x i j * fderiv ℝ (χ n) x (EuclideanSpace.single j (1 : ℝ)))⟫
  have hmain_int : ∀ n, Integrable (fun x : V => χ n x * ⟪F x, divMat M x⟫) volume := by
    intro n
    refine hF_div.norm.mono'
      (((hχ_c1 n).continuous.aestronglyMeasurable).mul hF_div.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd n x).2
  have herr_meas : ∀ n, Measurable (err n) := by
    intro n
    refine continuous_inner.measurable.comp (hF_meas.prodMk ?_)
    refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable).comp ?_
    refine measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun j _ => ?_
    exact (hM i j).continuous.measurable.mul
      ((((hχ_c1 n).continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
  have herr_int : ∀ n, Integrable (err n) volume := by
    intro n
    refine (hF_tr.const_mul ((d : ℝ) * (C / (n + 1 : ℝ)))).mono' (herr_meas n).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_inner_cutoffError_le (hM_psd x) (hχ_grad n x) (F x)
  have hsplit : (fun n : ℕ => ∫ x : V, ⟪F x, divMat (fun y => χ n y • M y) x⟫) =
      fun n => (∫ x : V, χ n x * ⟪F x, divMat M x⟫) + ∫ x : V, err n x := by
    funext n
    have hpt : (fun x : V => ⟪F x, divMat (fun y => χ n y • M y) x⟫) =
        fun x => χ n x * ⟪F x, divMat M x⟫ + err n x := by
      funext x
      rw [divMat_smul_cutoff (hχ_c1 n) hM x, inner_add_right, inner_smul_right]
    rw [hpt, integral_add (hmain_int n) (herr_int n)]
  have hmain_tend : Tendsto (fun n : ℕ => ∫ x : V, χ n x * ⟪F x, divMat M x⟫)
      atTop (𝓝 (∫ x : V, ⟪F x, divMat M x⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖⟪F x, divMat M x⟫‖)
      (fun n => (hmain_int n).aestronglyMeasurable) hF_div.norm ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd n x).2
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_one x] with n hn
      rw [hn, one_mul]
  have herr_tend : Tendsto (fun n : ℕ => ∫ x : V, err n x) atTop (𝓝 0) := by
    have hbd_tend : Tendsto (fun n : ℕ => ((d : ℝ) * (C / (n + 1 : ℝ))) * ∫ x : V, (M x).trace * ‖F x‖)
        atTop (𝓝 0) := by
      have hrate : Tendsto (fun n : ℕ => (d : ℝ) * (C / (n + 1 : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => (d : ℝ) * (C * (1 / (n + 1 : ℝ)))) atTop
            (𝓝 ((d : ℝ) * (C * 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [mul_zero, mul_zero] at h0
        refine h0.congr fun n => ?_
        ring
      simpa using hrate.mul_const (∫ x : V, (M x).trace * ‖F x‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbd_tend)
    calc
      ‖∫ x : V, err n x‖
        ≤ ∫ x : V, ‖err n x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : V, ((d : ℝ) * (C / (n + 1 : ℝ))) * ((M x).trace * ‖F x‖) := by
          refine integral_mono (herr_int n).norm (hF_tr.const_mul _) fun x => ?_
          rw [Real.norm_eq_abs]
          exact abs_inner_cutoffError_le (hM_psd x) (hχ_grad n x) (F x)
      _ = ((d : ℝ) * (C / (n + 1 : ℝ))) * ∫ x : V, (M x).trace * ‖F x‖ := integral_const_mul _ _
  rw [hsplit]
  simpa using hmain_tend.add herr_tend

theorem convex_stress_ibp_le {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j))
    (hM_psd : ∀ x, (M x).PosSemidef)
    (hT_div : Integrable (fun x : V => ⟪gradient ψ x, divMat M x⟫) volume)
    (hT_trace : Integrable (fun x : V => (M x).trace * ‖gradient ψ x‖) volume) :
    Integrable (fun x : V => (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) volume ∧
      ∫ x : V, (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace ≤
        - ∫ x : V, ⟪gradient ψ x, divMat M x⟫ := by
  obtain ⟨χ, C, hC, hχ_c1, hχ_bd, _, hχ_supp, hχ_one, hχ_grad⟩ :=
    exists_radial_cutoff_seq (d := d)
  let M_n : ℕ → V → Matrix (Fin d) (Fin d) ℝ := fun n x => χ n x • M x
  have hMn_c1 : ∀ (n : ℕ) (i j : Fin d), ContDiff ℝ 1 (fun y : V => M_n n y i j) := fun n i j => by
    change ContDiff ℝ 1 (fun y : V => χ n y * M y i j)
    exact (hχ_c1 n).mul (hM i j)
  have hMn_supp : ∀ n, HasCompactSupport (M_n n) := fun n => (hχ_supp n).smul_right
  have hMn_psd : ∀ n x, (M_n n x).PosSemidef := fun n x =>
    posSemidef_smul_nonneg (hM_psd x) (hχ_bd n x).1
  let f_n : ℕ → V → ℝ := fun n x => (M_n n x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace
  let f : V → ℝ := fun x => (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace
  let b : ℕ → ℝ := fun n => - ∫ x : V, ⟪gradient ψ x, divMat (M_n n) x⟫
  let B : ℝ := - ∫ x : V, ⟪gradient ψ x, divMat M x⟫
  have hcompact : ∀ n, Integrable (f_n n) volume ∧ ∫ x, f_n n x ≤ b n := fun n =>
    convex_stress_ibp_compact_le hψ (hMn_c1 n) (hMn_supp n) (hMn_psd n)
  have hf_n_nn : ∀ n x, 0 ≤ f_n n x := fun n x =>
    trace_mul_nonneg_of_posSemidef (hMn_psd n x)
      (SpaceTimeHWI.Analysis.alexandrovMatrix_posSemidef hψ x)
  have htend_fn : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun n => f_n n x) atTop (𝓝 (f x)) := by
    refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ_one x] with n hn
    simp [f_n, M_n, hn, f]
  have hb_tend : Tendsto b atTop (𝓝 B) :=
    (tendsto_inner_divMat_cutoff (measurable_gradient_euclid (d := d))
      hM hM_psd hT_div hT_trace hC hχ_c1 hχ_bd hχ_one hχ_grad).neg
  exact integrable_and_integral_le_of_tendsto_nonneg f_n f b B
    (fun n => (hcompact n).1) hf_n_nn htend_fn (fun n => (hcompact n).2) hb_tend

theorem convex_displacement_stress_ibp_le {ψ : V → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {M : V → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun y : V => M y i j))
    (hM_psd : ∀ x, (M x).PosSemidef)
    (hT_div : Integrable (fun x : V => ⟪gradient ψ x, divMat M x⟫) volume)
    (hT_trace : Integrable (fun x : V => (M x).trace * ‖gradient ψ x‖) volume)
    (hid_div : Integrable (fun x : V => ⟪x, divMat M x⟫) volume)
    (hM_tr_int : Integrable (fun x : V => (M x).trace) volume)
    (hM_tr_norm : Integrable (fun x : V => (M x).trace * ‖x‖) volume) :
    Integrable (fun x : V => (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) volume ∧
      ∫ x : V, ⟪x - gradient ψ x, -divMat M x⟫ ≤
        ∫ x : V, ((M x).trace - (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) := by
  obtain ⟨hMA_int, hMA_le⟩ := convex_stress_ibp_le hψ hM hM_psd hT_div hT_trace
  obtain ⟨χ, C, hC, hχ_c1, hχ_bd, _, hχ_supp, hχ_one, hχ_grad⟩ :=
    exists_radial_cutoff_seq (d := d)
  let M_n : ℕ → V → Matrix (Fin d) (Fin d) ℝ := fun n x => χ n x • M x
  have hMn_c1 : ∀ (n : ℕ) (i j : Fin d), ContDiff ℝ 1 (fun y : V => M_n n y i j) := fun n i j => by
    change ContDiff ℝ 1 (fun y : V => χ n y * M y i j)
    exact (hχ_c1 n).mul (hM i j)
  have hMn_supp : ∀ n, HasCompactSupport (M_n n) := fun n => (hχ_supp n).smul_right
  have hMn_symm : ∀ n x, (M_n n x).IsSymm := fun n x =>
    (posSemidef_smul_nonneg (hM_psd x) (hχ_bd n x).1).isHermitian
  have hLHS_tend : Tendsto (fun n : ℕ => ∫ x : V, ⟪x, divMat (M_n n) x⟫)
      atTop (𝓝 (∫ x : V, ⟪x, divMat M x⟫)) :=
    tendsto_inner_divMat_cutoff measurable_id hM hM_psd hid_div hM_tr_norm
      hC hχ_c1 hχ_bd hχ_one hχ_grad
  have htoMat_id : ∀ x : V, SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ id x) = 1 := by
    intro x
    ext i j
    rw [SpaceTimeHWI.Analysis.toMatrixEuclidean_apply, fderiv_id, ContinuousLinearMap.id_apply,
      Matrix.one_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul, EuclideanSpace.basisFun_apply]
    simp only [EuclideanSpace.single, PiLp.single_apply]
  have hRHS_eq : ∀ n : ℕ,
      ∫ x : V, (M_n n x * SpaceTimeHWI.Analysis.toMatrixEuclidean (fderiv ℝ id x)).trace =
        ∫ x : V, χ n x * (M x).trace := by
    intro n
    congr 1; funext x
    rw [htoMat_id x, Matrix.mul_one]
    simp [M_n, Matrix.trace_smul, smul_eq_mul]
  have hRHS_tend : Tendsto (fun n : ℕ => - ∫ x : V, χ n x * (M x).trace)
      atTop (𝓝 (- ∫ x : V, (M x).trace)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(M x).trace‖)
      (fun n => (((hχ_c1 n).continuous.aestronglyMeasurable).mul hM_tr_int.aestronglyMeasurable))
      hM_tr_int.norm ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd n x).2
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_one x] with n hn
      rw [hn, one_mul]
  have heq_n : ∀ n : ℕ, ∫ x : V, ⟪x, divMat (M_n n) x⟫ = - ∫ x : V, χ n x * (M x).trace := by
    intro n
    have hibp := integral_inner_divMat_eq_neg_integral_trace (contDiff_id) (hMn_c1 n)
      (hMn_supp n) (hMn_symm n)
    rw [hRHS_eq n] at hibp
    exact hibp
  have hid_eq : ∫ x : V, ⟪x, divMat M x⟫ = - ∫ x : V, (M x).trace :=
    tendsto_nhds_unique hLHS_tend (by simpa only [heq_n] using hRHS_tend)
  refine ⟨hMA_int, ?_⟩
  have h_sub_lhs : ∫ x : V, ⟪x - gradient ψ x, -divMat M x⟫ =
      (∫ x : V, ⟪gradient ψ x, divMat M x⟫) - ∫ x : V, ⟪x, divMat M x⟫ := by
    have hpt : (fun x : V => ⟪x - gradient ψ x, -divMat M x⟫) =
        fun x => ⟪gradient ψ x, divMat M x⟫ - ⟪x, divMat M x⟫ := by
      funext x
      rw [inner_neg_right, inner_sub_left]
      ring
    rw [hpt, integral_sub hT_div hid_div]
  have h_sub_rhs : ∫ x : V, ((M x).trace - (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace) =
      (∫ x : V, (M x).trace) - ∫ x : V, (M x * SpaceTimeHWI.Analysis.alexandrovMatrix ψ x).trace :=
    integral_sub hM_tr_int hMA_int
  rw [h_sub_lhs, h_sub_rhs, hid_eq]
  linarith

end GlobalConvexStressIBP

end SpaceTimeHWI.Transport

end
