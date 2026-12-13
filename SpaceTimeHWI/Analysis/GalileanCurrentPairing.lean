/-
Literal smoothed density/current integrals in the Galilean spatial pairing.
-/
module

public import SpaceTimeHWI.Analysis.GalileanKernelAdjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel

/-!
# Actual Galilean density and current pairings

The kernel's input support is an explicit compact affine image. This proves
existence of the actual scalar density and vector current integrals at every
observation point from only local current integrability. Continuous linear
maps then commute with those genuine integrals.

The preceding compact adjoint/Fubini theorem consequently has the literal
smoothed density/current expression as its spatial side. No pointwise PDE,
global force moment, or smoothed current identity is assumed. This is an
ordinary provider for local renormalization; the weak time equation and
nonlinear Gibbs/entropy assembly remain separate.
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

private theorem hasCompactSupport_galilean_input_kernel
    {k : P → ℝ} (hck : HasCompactSupport k) (t : ℝ) (z : P) :
    HasCompactSupport (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) := by
  let C : P → P := fun s => (z.1 - s.1 - t • s.2, z.2 - s.2)
  have hC : Continuous C :=
    (((continuous_const.sub continuous_fst).sub
      (continuous_snd.const_smul t)).prodMk
        (continuous_const.sub continuous_snd))
  apply HasCompactSupport.of_support_subset_isCompact (hck.image hC)
  intro y hy
  let s : P := (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
  refine ⟨s, subset_tsupport k hy, ?_⟩
  apply Prod.ext
  · dsimp [C, s]
    abel
  · dsimp [C, s]
    abel

/-- The actual smoothed density and vector current integrals exist at
every observation point. Compact input support is proved from the literal
kernel, so only local current integrability is used. -/
theorem integrable_galilean_phase_kernel_and_current
    {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {B : P → V} (hB : LocallyIntegrable B μ)
    {k : P → ℝ} (hk : Continuous k) (hck : HasCompactSupport k)
    (t : ℝ) (z : P) :
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) μ ∧
    Integrable (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y) μ := by
  have hc : Continuous (fun y : P =>
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)) := hk.comp
    (((continuous_const.sub continuous_fst).sub
      ((continuous_const.sub continuous_snd).const_smul t)).prodMk
        (continuous_const.sub continuous_snd))
  have hs := hasCompactSupport_galilean_input_kernel hck t z
  exact ⟨hc.integrable_of_hasCompactSupport hs,
    hB.integrable_smul_left_of_hasCompactSupport hc hs⟩

private theorem integral_separated_kernel_pairing
    {μ : Measure P} {k : P → ℝ} {B : P → V}
    (hk : Integrable k μ) (hB : Integrable (fun y => k y • B y) μ)
    (ℓ : P →L[ℝ] ℝ) (v : V) :
    Integrable (fun y => k y * ℓ (v, B y)) μ ∧
      (∫ y, k y * ℓ (v, B y) ∂μ) =
        (∫ y, k y ∂μ) * ℓ (v, 0) + ℓ (0, ∫ y, k y • B y ∂μ) := by
  let L : V →L[ℝ] ℝ := ℓ.comp
    ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V))
  have hforce : Integrable (fun y => L (k y • B y)) μ := L.integrable_comp hB
  have hsplit (y : P) : k y * ℓ (v, B y) =
      k y * ℓ (v, 0) + L (k y • B y) := by
    rw [show (v, B y) = ((v, (0 : V)) + (0, B y)) by simp,
      map_add, mul_add, map_smul]
    rfl
  constructor
  · exact ((hk.mul_const _).add hforce).congr
      (Eventually.of_forall fun y => (hsplit y).symm)
  · simp_rw [hsplit]
    rw [integral_add (hk.mul_const _) hforce, integral_mul_const,
      L.integral_comp_comm hB]
    rfl

/-- The actual raw time derivative pairs with the literal smoothed density
and vector current. Every inner density/current integral is genuinely
integrable, while the outer paired terms are justified by the preceding
compact adjoint/Fubini theorem. -/
theorem integral_galilean_kernel_time_derivative_eq_averaged_current
    {μ : Measure P} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {B : P → V} (hB : LocallyIntegrable B μ)
    {k φ : P → ℝ} (hk : ContDiff ℝ 1 k) (hck : HasCompactSupport k)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (t : ℝ) :
    let R : P → ℝ := fun z => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂μ
    let M : P → V := fun z => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y ∂μ
    Integrable (fun z : P => φ z * ∫ y,
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ) volume ∧
    Integrable (fun z : P => R z * fderiv ℝ φ z (z.2, 0) +
      fderiv ℝ φ z (0, M z)) volume ∧
    (∫ z, φ z * ∫ y,
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂μ) =
      ∫ z, R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z) := by
  intro R M
  have h := integral_galilean_kernel_time_derivative_eq_spatial_pairing
    hB hk hck hφ hcφ t
  have heq (z : P) :
      (∫ y, k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) *
        fderiv ℝ φ z (z.2, B y) ∂μ) =
      R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z) := by
    obtain ⟨hki, hBi⟩ := integrable_galilean_phase_kernel_and_current hB hk.continuous hck t z
    exact (integral_separated_kernel_pairing hki hBi (fderiv ℝ φ z) z.2).2
  refine ⟨h.1, h.2.1.congr (Eventually.of_forall heq), ?_⟩
  exact h.2.2.trans (integral_congr_ae (Eventually.of_forall heq))

end SpaceTimeHWI.Analysis

end
