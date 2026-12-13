/-
Actual input-current/observation derivative identities for Galilean kernels.
-/
module

public import SpaceTimeHWI.Analysis.HamiltonianIntegration
public import SpaceTimeHWI.Analysis.GalileanKernelIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Galilean kernel adjoint identities

The time-dependent input kernel is differentiated along the literal kinetic
current. Its input velocity cancels against the time shear, giving the
negative observation derivative. Compact spatial integration by parts and
actual product integrability then justify both Fubini interchanges.

Only local integrability of the original acceleration is needed. The joint
compact support is an explicit image of the observation and kernel supports.
No spatial equation at a fixed time, global force moment, or regularity of
an original density is assumed.

These ordinary providers establish the raw spatial pairing used in local
renormalization. The weak time equation, Gibbs identity, and smoothing limit
must still be supplied by their separate proved providers. In particular,
the final result asserts integrability of the displayed test-weighted outer
integral; it does not replace a separate all-point inner-integrability proof
for the raw derivative by a totalized integral convention.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal moving input derivative along the kinetic current is the
negative observation derivative along `(v,b)`. The input velocity cancels
against the time derivative of the shear. This is pointwise calculus, not
an assumed distributional commutation identity. -/
theorem fderiv_galilean_kernel_kinetic_current
    {k : P → ℝ} (hk : ContDiff ℝ 1 k) (t : ℝ) (z y : P) (b : V) :
    fderiv ℝ (fun q : Z =>
      k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
      (t, y) (1, (y.2, b)) =
      -fderiv ℝ (fun p : P =>
        k (p.1 - y.1 - t • (p.2 - y.2), p.2 - y.2)) z (z.2, b) := by
  let Lt := ContinuousLinearMap.fst ℝ ℝ P
  let Lx := (ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ ℝ P)
  let Lv := (ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ ℝ P)
  have ht : HasFDerivAt (fun q : Z => q.1) Lt (t, y) := hasFDerivAt_fst
  have hx : HasFDerivAt (fun q : Z => q.2.1) Lx (t, y) :=
    hasFDerivAt_fst.comp (t, y) hasFDerivAt_snd
  have hv : HasFDerivAt (fun q : Z => q.2.2) Lv (t, y) :=
    hasFDerivAt_snd.comp (t, y) hasFDerivAt_snd
  have hq := (hk.differentiable one_ne_zero
    (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)).hasFDerivAt.comp (t, y)
      (((hx.const_sub z.1).sub (ht.smul (hv.const_sub z.2))).prodMk
        (hv.const_sub z.2))
  have hz := (hk.differentiable one_ne_zero
    (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)).hasFDerivAt.comp z
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const y.1).sub
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const y.2).const_smul t)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const y.2))
  simp only [Function.comp_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply'] at hq hz
  rw [hq.fderiv, hz.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    sub_apply, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Lt, Lx, Lv, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul]
  change fderiv ℝ k _ (-y.2 - (t • -b + (z.2 - y.2)), -b) =
    -fderiv ℝ k _ (z.2 - t • b, b)
  rw [show (-y.2 - (t • -b + (z.2 - y.2)), -b) =
      -(z.2 - t • b, b) by
    apply Prod.ext
    · simp only [smul_neg, Prod.fst_neg]
      abel
    · rfl]
  exact map_neg _ _

private theorem compact_fderiv_pairing {f : P → ℝ}
    (hc : HasCompactSupport f) (B : P → P) :
    HasCompactSupport (fun z => fderiv ℝ f z (B z)) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro z hz
  by_contra hn
  exact hz (by
    change fderiv ℝ f z (B z) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply])

/-- At each original source point, the actual moving-kernel derivative
admits a compact spatial adjoint identity. Both integrals are genuinely
integrable. No smoothness of an original density/current or compactness of
the kernel is needed for this fixed-source identity. -/
theorem integrable_and_integral_galilean_kernel_adjoint
    {k φ : P → ℝ} (hk : ContDiff ℝ 1 k)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (t : ℝ) (y : P) (b : V) :
    Integrable (fun z : P => φ z *
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, b))) volume ∧
    Integrable (fun z : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
        fderiv ℝ φ z (z.2, b)) volume ∧
    (∫ z, φ z *
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, b))) =
      ∫ z, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
        fderiv ℝ φ z (z.2, b) := by
  let K : P → ℝ := fun z =>
    k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
  have hK : ContDiff ℝ 1 K := hk.comp
    (((contDiff_fst.sub contDiff_const).sub
      ((contDiff_snd.sub contDiff_const).const_smul t)).prodMk
        (contDiff_snd.sub contDiff_const))
  have hH : Continuous (fun z : P => (z.2, b)) :=
    continuous_snd.prodMk continuous_const
  have hleft : Integrable (fun z => φ z * fderiv ℝ K z (z.2, b)) volume :=
    (hφ.continuous.mul
      ((hK.continuous_fderiv one_ne_zero).clm_apply hH)).integrable_of_hasCompactSupport
        (hcφ.mul_right)
  have hright : Integrable (fun z => K z * fderiv ℝ φ z (z.2, b)) volume :=
    (hK.continuous.mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply hH)).integrable_of_hasCompactSupport
        ((compact_fderiv_pairing hcφ _).mul_left)
  have hz := (integrable_and_integral_fderiv_separated_drift_eq_zero
    (A := fun _ : V => b) continuous_const
      (hφ.mul hK) (hcφ.mul_right (f' := K))).2
  have hprod (z : P) :
      fderiv ℝ (fun q => φ q * K q) z (z.2, b) =
        K z * fderiv ℝ φ z (z.2, b) + φ z * fderiv ℝ K z (z.2, b) := by
    rw [fderiv_fun_mul (hφ.differentiable one_ne_zero z)
      (hK.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod] at hz
  rw [integral_add hright hleft] at hz
  have heq (z : P) :
      φ z * fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, b)) = -(φ z * fderiv ℝ K z (z.2, b)) := by
    rw [fderiv_galilean_kernel_kinetic_current hk]
    exact mul_neg _ _
  constructor
  · exact hleft.neg.congr (Eventually.of_forall fun z => (heq z).symm)
  refine ⟨hright, ?_⟩
  simp_rw [heq]
  rw [integral_neg]
  linarith only [hz]

private theorem hasCompactSupport_galilean_kernel_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : P → ℝ} (hck : HasCompactSupport k)
    {a : P → F} (hca : HasCompactSupport a) (t : ℝ) :
    HasCompactSupport (fun p : P × P =>
      k (p.1.1 - p.2.1 - t • (p.1.2 - p.2.2), p.1.2 - p.2.2) • a p.1) := by
  let C : P × P → P × P := fun p =>
    (p.1, (p.1.1 - p.2.1 - t • p.2.2, p.1.2 - p.2.2))
  have hC : Continuous C := continuous_fst.prodMk
    (((continuous_fst.fst.sub continuous_snd.fst).sub
      (continuous_snd.snd.const_smul t)).prodMk
        (continuous_fst.snd.sub continuous_snd.snd))
  apply HasCompactSupport.of_support_subset_isCompact ((hca.prod hck).image hC)
  intro p hp
  let s : P := (p.1.1 - p.2.1 - t • (p.1.2 - p.2.2), p.1.2 - p.2.2)
  have ha : a p.1 ≠ 0 := fun heq => hp (by
    change k s • a p.1 = 0
    rw [heq, smul_zero])
  have hk : k s ≠ 0 := fun heq => hp (by
    change k s • a p.1 = 0
    rw [heq, zero_smul])
  refine ⟨(p.1, s), ⟨subset_tsupport a ha, subset_tsupport k hk⟩, ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · dsimp [C, s]
      abel
    · dsimp [C, s]
      abel

private theorem integrable_separated_compact_clm_family
    {μ : Measure P} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {A : P × P → P →L[ℝ] ℝ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    {B : P → V} (hB : LocallyIntegrable B μ) :
    Integrable (fun p : P × P => A p (p.1.2, B p.2)) (volume.prod μ) := by
  let Q : Set P := Prod.fst '' tsupport A
  let L : Set P := Prod.snd '' tsupport A
  have hQ : IsCompact Q := hcA.image continuous_fst
  have hL : IsCompact L := hcA.image continuous_snd
  have hzeroQ (z y : P) (hz : z ∉ Q) : A (z, y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzy
    exact hz ⟨(z, y), hzy, rfl⟩
  have hzeroL (z y : P) (hy : y ∉ L) : A (z, y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzy
    exact hy ⟨(z, y), hzy, rfl⟩
  have hJ : LocallyIntegrable (fun y : P => ((0 : V), B y)) μ := fun y =>
    (((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)).integrableAtFilter_comp (hB y))
  have hi : Integrable (fun p : P × P => A p (0, B p.2))
      ((volume.restrict Q).prod μ) :=
    integrable_compact_family_clm_apply hA hQ hL
      (fun z _hz y hy => hzeroL z y hy) hJ
  have hiOn : IntegrableOn (fun p : P × P => A p (0, B p.2))
      (Q ×ˢ univ) (volume.prod μ) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hi
  have hiB : Integrable (fun p : P × P => A p (0, B p.2)) (volume.prod μ) := by
    apply hiOn.integrable_of_forall_notMem_eq_zero
    intro p hp
    have hq : p.1 ∉ Q := fun hq => hp ⟨hq, mem_univ _⟩
    rw [hzeroQ p.1 p.2 hq, zero_apply]
  have hifree : Integrable (fun p : P × P => A p (p.1.2, 0)) (volume.prod μ) := by
    apply (hA.clm_apply (continuous_fst.snd.prodMk continuous_const)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hcA
    intro p hp
    by_contra hn
    exact hp (by
      change A p (p.1.2, 0) = 0
      rw [image_eq_zero_of_notMem_tsupport hn, zero_apply])
  exact (hifree.add hiB).congr (Eventually.of_forall fun p => by
    change A p (p.1.2, 0) + A p (0, B p.2) = A p (p.1.2, B p.2)
    rw [← map_add]
    congr 1
    simp)

/-- Both sides of the raw Galilean-kernel adjoint identity are genuinely
jointly integrable against the original phase measure and observation
Lebesgue measure. The original acceleration is only locally integrable;
the common compact region is derived from the two actual supports. -/
theorem integrable_galilean_kernel_adjoint_pair
    {μ : Measure P} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {B : P → V} (hB : LocallyIntegrable B μ)
    {k φ : P → ℝ} (hk : ContDiff ℝ 1 k) (hck : HasCompactSupport k)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun p : P × P => φ p.1 *
      fderiv ℝ (fun q : Z =>
        k (p.1.1 - q.2.1 - q.1 • (p.1.2 - q.2.2), p.1.2 - q.2.2))
        (t, p.2) (1, (p.2.2, B p.2))) (volume.prod μ) ∧
    Integrable (fun p : P × P =>
      k (p.1.1 - p.2.1 - t • (p.1.2 - p.2.2), p.1.2 - p.2.2) *
        fderiv ℝ φ p.1 (p.1.2, B p.2)) (volume.prod μ) := by
  let K : P × P → ℝ := fun p =>
    k (p.1.1 - p.2.1 - t • (p.1.2 - p.2.2), p.1.2 - p.2.2)
  have hK : ContDiff ℝ 1 K := hk.comp
    (((contDiff_fst.fst.sub contDiff_snd.fst).sub
      ((contDiff_fst.snd.sub contDiff_snd.snd).const_smul t)).prodMk
        (contDiff_fst.snd.sub contDiff_snd.snd))
  let F : P × P → ℝ := fun p => K p * φ p.1
  have hF : ContDiff ℝ 1 F := hK.mul (hφ.comp contDiff_fst)
  have hcF : HasCompactSupport F := by
    simpa only [smul_eq_mul] using hasCompactSupport_galilean_kernel_smul hck hcφ t
  let I : P →L[ℝ] P × P :=
    (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] P)
  let C : P × P → P →L[ℝ] ℝ := fun p => (fderiv ℝ F p).comp I
  have hC : Continuous C := (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hcC : HasCompactSupport C := by
    apply HasCompactSupport.of_support_subset_isCompact hcF
    intro p hp
    by_contra hn
    exact hp (by
      change (fderiv ℝ F p).comp I = 0
      rw [fderiv_of_notMem_tsupport ℝ hn]
      apply ContinuousLinearMap.ext
      intro q
      rfl)
  let A : P × P → P →L[ℝ] ℝ := fun p => K p • fderiv ℝ φ p.1
  have hA : Continuous A := hK.continuous.smul
    ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst)
  have hcA : HasCompactSupport A :=
    hasCompactSupport_galilean_kernel_smul hck (hcφ.fderiv ℝ) t
  have hiA := integrable_separated_compact_clm_family hA hcA hB
  have hiC := integrable_separated_compact_clm_family hC hcC hB
  have hCeq (z y : P) (v : P) : C (z, y) v =
      φ z * fderiv ℝ (fun p : P => K (p, y)) z v +
        K (z, y) * fderiv ℝ φ z v := by
    have hs : HasFDerivAt (fun p : P => (p, y)) I z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
    have h := (hF.differentiable one_ne_zero (z, y)).hasFDerivAt.comp z
      hs
    have hpartial : fderiv ℝ (fun p : P => F (p, y)) z = C (z, y) := by
      exact h.fderiv
    rw [← hpartial]
    change fderiv ℝ ((fun p : P => K (p, y)) * φ) z v = _
    have hdK : DifferentiableAt ℝ (fun p : P => K (p, y)) z :=
      DifferentiableAt.comp (f := fun p : P => (p, y)) (g := K) z
        (hK.differentiable one_ne_zero (z, y)) hs.differentiableAt
    rw [fderiv_mul hdK (hφ.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hinput (p : P × P) :
      φ p.1 * fderiv ℝ (fun q : Z =>
        k (p.1.1 - q.2.1 - q.1 • (p.1.2 - q.2.2), p.1.2 - q.2.2))
        (t, p.2) (1, (p.2.2, B p.2)) =
        A p (p.1.2, B p.2) - C p (p.1.2, B p.2) := by
    rw [fderiv_galilean_kernel_kinetic_current hk, hCeq]
    change φ p.1 * -fderiv ℝ (fun z => K (z, p.2)) p.1 (p.1.2, B p.2) =
      K p * fderiv ℝ φ p.1 (p.1.2, B p.2) -
        (φ p.1 * fderiv ℝ (fun z => K (z, p.2)) p.1 (p.1.2, B p.2) +
          K p * fderiv ℝ φ p.1 (p.1.2, B p.2))
    ring
  constructor
  · exact (hiA.sub hiC).congr (Eventually.of_forall fun p => (hinput p).symm)
  · exact hiA

/-- Fubini applied to the proved compact adjoint identity gives the actual
spatial pairing of the raw time-derivative integral. Genuine integrability
of both iterated integrands is part of the conclusion, including for
locally integrable forces with no global first moment. -/
theorem integral_galilean_kernel_time_derivative_eq_spatial_pairing
    {μ : Measure P} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {B : P → V} (hB : LocallyIntegrable B μ)
    {k φ : P → ℝ} (hk : ContDiff ℝ 1 k) (hck : HasCompactSupport k)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun z : P => φ z * ∫ y,
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ) volume ∧
    Integrable (fun z : P => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
        fderiv ℝ φ z (z.2, B y) ∂μ) volume ∧
    (∫ z, φ z * ∫ y,
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ) =
      ∫ z, ∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
        fderiv ℝ φ z (z.2, B y) ∂μ := by
  obtain ⟨hi, hj⟩ := integrable_galilean_kernel_adjoint_pair hB hk hck hφ hcφ t
  have hmul (z : P) :
      φ z * (∫ y, fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ) =
      ∫ y, φ z * fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ := by
    exact (integral_const_mul _ _).symm
  constructor
  · exact hi.integral_prod_left.congr (Eventually.of_forall fun z => (hmul z).symm)
  refine ⟨hj.integral_prod_left, ?_⟩
  simp_rw [hmul]
  rw [integral_integral_swap hi]
  calc
    _ = ∫ y, (∫ z,
        k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
          fderiv ℝ φ z (z.2, B y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      exact (integrable_and_integral_galilean_kernel_adjoint hk hφ hcφ t y (B y)).2.2
    _ = _ := (integral_integral_swap hj).symm

end SpaceTimeHWI.Analysis

end
