/-
Literal normalized-field form of the Gibbs renormalized velocity integrand.
-/
module

public import SpaceTimeHWI.Probability.GalileanGibbsPairing
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalized mixed-field identity

The actual Gibbs density's velocity derivative identifies the classical
velocity derivative of a smooth density ratio. The nonlinear compact test
then expands into the ordinary current term and the normalized score/current
product displayed in the proof of local renormalization.

For actual nonnegative Galilean kernels, zero smoothed density forces the
actual kernel to vanish almost everywhere under the original law. Its
current integral and corrected force therefore vanish too. The normalized
identity consequently includes vacuum points, without assuming strict
positivity of the smoothed density or a separate vacuum condition.

These are pointwise ordinary providers. Their use for an original weak
density requires the genuine smoothed construction, and the smoothing and
entropy limit arguments remain separate.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Probability

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private theorem normalized_pairing_identity
    (r w c : ℝ) (F S : V) (hr : 0 ≤ r) (hw : w ≠ 0)
    (hzero : r = 0 → F = 0) :
    w * c * ⟪w⁻¹ • S, w⁻¹ • F⟫ =
      (r / w * c) * ⟪(Real.sqrt r)⁻¹ • F, (Real.sqrt r)⁻¹ • S⟫ := by
  by_cases hr0 : r = 0
  · simp only [hr0, hzero hr0, smul_zero, inner_zero_right, inner_zero_left,
      mul_zero]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm S F]
  field_simp [hw, hs]
  ring_nf
  rw [Real.sq_sqrt hr]

private theorem fderiv_renormalized_test
    {ψ g : P → ℝ} {β : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hg : ContDiff ℝ 1 g) (hβ : ContDiff ℝ ∞ β)
    (z q : P) :
    fderiv ℝ (fun y => ψ y * deriv β (g y)) z q =
      deriv β (g z) * fderiv ℝ ψ z q +
        ψ z * deriv (deriv β) (g z) * fderiv ℝ g z q := by
  have hβd : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.mp hβ).2
  have hcomp := ((hβd.differentiable (by simp) (g z)).hasDerivAt).comp_hasFDerivAt z
    (hg.differentiable one_ne_zero z).hasFDerivAt
  have hprod := (hψ.differentiable one_ne_zero z).hasFDerivAt.mul hcomp
  change HasFDerivAt (fun y => ψ y * deriv β (g y))
    (ψ z • (deriv (deriv β) (g z) • fderiv ℝ g z) + deriv β (g z) • fderiv ℝ ψ z) z at hprod
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The actual velocity derivative of a smooth density divided by the
literal Gibbs weight is the ordinary score divided by that weight. -/
theorem fderiv_gibbs_density_ratio_velocity
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {R : P → ℝ} (hR : ContDiff ℝ 1 R) (z : P) (b : V) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal q.2
    fderiv ℝ (fun q => R q / w q) z (0, b) =
      ⟪(w z)⁻¹ • (gradient (fun v => R (z.1, v)) z.2 + R z • z.2), b⟫ := by
  intro w
  let g : P → ℝ := fun q => R q / w q
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (q : P) : 0 < w q := gibbs_phase_density_pos U hZ q
  have hg : ContDiff ℝ 1 g := hR.div (hw.of_le (by simp)) (fun q => (hw0 q).ne')
  have hwg (q : P) : w q * g q = R q := by
    change w q * (R q / w q) = R q
    rw [mul_comm, div_mul_cancel₀ _ (hw0 q).ne']
  have hwgfun : (fun q => w q * g q) = R := funext hwg
  have hprod := fderiv_fun_mul (hw.differentiable (by simp) z)
    (hg.differentiable one_ne_zero z)
  rw [hwgfun] at hprod
  have hval := congrArg (fun L : P →L[ℝ] ℝ => L (0, b)) hprod
  simp only [add_apply, smul_apply, smul_eq_mul] at hval
  have hweight : fderiv ℝ w z (0, b) = -w z * ⟪z.2, b⟫ :=
    fderiv_gibbs_phase_density_velocity U hU z b
  rw [hweight] at hval
  have hval' : fderiv ℝ R z (0, b) =
      w z * fderiv ℝ g z (0, b) - R z * ⟪z.2, b⟫ := by
    rw [hval, ← hwg z]
    ring
  have hslice : HasFDerivAt (fun v : V => R (z.1, v))
      ((fderiv ℝ R z).comp (ContinuousLinearMap.inr ℝ V V)) z.2 := by
    simpa only [Function.comp_def] using
      (hR.differentiable one_ne_zero z).hasFDerivAt.comp z.2
        (hasFDerivAt_prodMk_right z.1 z.2)
  have hinner : ⟪gradient (fun v => R (z.1, v)) z.2, b⟫ = fderiv ℝ R z (0, b) := by
    rw [inner_gradient_left, hslice.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  change fderiv ℝ g z (0, b) = _
  rw [inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial, hinner]
  apply mul_left_cancel₀ (hw0 z).ne'
  rw [← mul_assoc, mul_inv_cancel₀ (hw0 z).ne', one_mul]
  linarith only [hval']

/-- The literal nonlinear velocity term equals the ordinary force term
plus the normalized current/score product. Only the actual force needs to
vanish at vacuum; no positive-density assumption is imposed. -/
theorem gibbs_renormalized_velocity_integrand
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {R : P → ℝ} (hR : ContDiff ℝ 1 R) (z : P) (hR0 : 0 ≤ R z)
    (F : V) (hzero : R z = 0 → F = 0)
    {β a : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (ha : ∀ s, s * deriv (deriv β) s = a s)
    (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal q.2
    let g : P → ℝ := fun q => R q / w q
    let S : V := gradient (fun v => R (z.1, v)) z.2 + R z • z.2
    w z * fderiv ℝ (fun q => ψ q * deriv β (g q)) z (0, (w z)⁻¹ • F) =
      deriv β (g z) * fderiv ℝ ψ z (0, F) +
        ψ z * a (g z) * ⟪(Real.sqrt (R z))⁻¹ • F, (Real.sqrt (R z))⁻¹ • S⟫ := by
  intro w g S
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (q : P) : 0 < w q := gibbs_phase_density_pos U hZ q
  have hg : ContDiff ℝ 1 g := hR.div (hw.of_le (by simp)) (fun q => (hw0 q).ne')
  have hvel : fderiv ℝ g z (0, (w z)⁻¹ • F) =
      ⟪(w z)⁻¹ • S, (w z)⁻¹ • F⟫ :=
    fderiv_gibbs_density_ratio_velocity U hU hZ hR z ((w z)⁻¹ • F)
  have hψW : w z * fderiv ℝ ψ z (0, (w z)⁻¹ • F) = fderiv ℝ ψ z (0, F) := by
    calc
      _ = fderiv ℝ ψ z (w z • ((0 : V), (w z)⁻¹ • F)) :=
        ((fderiv ℝ ψ z).map_smul (w z) ((0 : V), (w z)⁻¹ • F)).symm
      _ = _ := by
        simp only [Prod.smul_mk, smul_zero, smul_smul, mul_inv_cancel₀ (hw0 z).ne', one_smul]
  have hmix : w z * deriv (deriv β) (g z) * fderiv ℝ g z (0, (w z)⁻¹ • F) =
      a (g z) * ⟪(Real.sqrt (R z))⁻¹ • F, (Real.sqrt (R z))⁻¹ • S⟫ := by
    rw [hvel, normalized_pairing_identity (R z) (w z) (deriv (deriv β) (g z))
      F S hR0 (hw0 z).ne' hzero]
    change (g z * deriv (deriv β) (g z)) * _ = _
    rw [ha]
  calc
    _ = deriv β (g z) * (w z * fderiv ℝ ψ z (0, (w z)⁻¹ • F)) +
        ψ z * (w z * deriv (deriv β) (g z) * fderiv ℝ g z (0, (w z)⁻¹ • F)) := by
      rw [fderiv_renormalized_test (ψ.contDiff.of_le (by simp)) hg hβ]
      ring
    _ = _ := by rw [hψW, hmix]; ring

/-- The actual nonnegative Galilean smoothing satisfies the full normalized
velocity-integrand identity, including at zero smoothed density. Kernel
and current integrability, smoothness and vacuum vanishing are derived
from the original law/density and only local acceleration integrability. -/
theorem gibbs_galilean_normalized_velocity_integrand
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : ProbabilityMeasure P) {r : P → ℝ} (hr : Integrable r volume)
    (hr0 : ∀ᵐ z ∂volume, 0 ≤ r z)
    (hν : (ν : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r z)))
    {B : P → V} (hB : LocallyIntegrable B (ν : Measure P))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) (hkn : ∀ y, 0 ≤ k y)
    (t : ℝ) (z : P) {β a : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (ha : ∀ s, s * deriv (deriv β) s = a s)
    (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal q.2
    let R : P → ℝ := fun q => ∫ y,
      k (q.1 - y.1 - t • (q.2 - y.2), q.2 - y.2) ∂(ν : Measure P)
    let M : P → V := fun q => ∫ y,
      k (q.1 - y.1 - t • (q.2 - y.2), q.2 - y.2) • B y ∂(ν : Measure P)
    let F : V := M z + R z • gradient U z.1
    let S : V := gradient (fun v => R (z.1, v)) z.2 + R z • z.2
    let g : P → ℝ := fun q => R q / w q
    (R z = 0 → F = 0) ∧
    w z * fderiv ℝ (fun q => ψ q * deriv β (g q)) z (0, (w z)⁻¹ • F) =
      deriv β (g z) * fderiv ℝ ψ z (0, F) +
        ψ z * a (g z) * ⟪(Real.sqrt (R z))⁻¹ • F, (Real.sqrt (R z))⁻¹ • S⟫ := by
  intro w R M F S g
  have hRi : Integrable (fun y : P => k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2))
      (ν : Measure P) := (integrable_galilean_phase_kernel_and_current hB hk.continuous hck t z).1
  have hRnonneg : 0 ≤ R z := integral_nonneg (fun y => hkn _)
  have hzero : R z = 0 → F = 0 := by
    intro hz
    have hkzero := (integral_eq_zero_iff_of_nonneg (fun y => hkn _) hRi).mp hz
    have hMzero : M z = 0 := by
      calc
        M z = ∫ y, (0 : V) ∂(ν : Measure P) := by
          apply integral_congr_ae
          filter_upwards [hkzero] with y hy
          rw [show k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) = 0 from hy, zero_smul]
        _ = 0 := integral_zero _ _
    change M z + R z • gradient U z.1 = 0
    rw [hMzero, hz, zero_smul, add_zero]
  have hR : ContDiff ℝ ∞ R :=
    contDiff_galilean_kernel_integral_of_density (ν : Measure P) hr hr0 hν hk hck t
  exact ⟨hzero, gibbs_renormalized_velocity_integrand U hU hZ (hR.of_le (by simp)) z
    hRnonneg F hzero hβ ha ψ⟩

end SpaceTimeHWI.Probability

end
