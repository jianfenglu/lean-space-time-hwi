/-
Smooth radial localization with an extra Euclidean coordinate.
-/
module

public import SpaceTimeHWI.Analysis.EnergyCutoff
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A compact radial cap preserving the observed region

The map sends a point z to (χ(‖z‖²/R²) z, (1−χ(‖z‖²/R²)) R) in
the genuine L2 product. It agrees with the identity plus a zero coordinate
on the inner ball, becomes constant outside a larger ball, never increases
the norm, and keeps all points outside the inner ball at squared distance
at least R²/2 from the origin. Its differential is compactly supported.

The exact radial differential identity gives a radial-integrability bound
with a constant independent of R. Thus this map can localize a current
without pretending that the original full drift is globally integrable.
The weak equation and conditional current of a pushed law are separate
measure-theoretic providers.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A radial cap which uses an extra Euclidean coordinate to keep the far
region separated from the origin while making the map constant at infinity. -/
@[expose] noncomputable def radialCap (χ : ℝ → ℝ) (R : ℝ) (z : H) : WithLp 2 (H × ℝ) :=
  WithLp.toLp 2 (χ (‖z‖ ^ 2 / R ^ 2) • z, (1 - χ (‖z‖ ^ 2 / R ^ 2)) * R)

/-- The cap has its literal Euclidean squared norm. -/
theorem radialCap_norm_sq (χ : ℝ → ℝ) (R : ℝ) (z : H) :
    ‖radialCap χ R z‖ ^ 2 =
      (χ (‖z‖ ^ 2 / R ^ 2)) ^ 2 * ‖z‖ ^ 2 +
        (1 - χ (‖z‖ ^ 2 / R ^ 2)) ^ 2 * R ^ 2 := by
  rw [radialCap, WithLp.prod_norm_sq_eq_of_L2]
  change ‖χ (‖z‖ ^ 2 / R ^ 2) • z‖ ^ 2 +
    ‖(1 - χ (‖z‖ ^ 2 / R ^ 2)) * R‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- A smooth scalar cutoff gives an everywhere smooth cap. -/
theorem contDiff_radialCap {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (radialCap (H := H) χ R) := by
  have hq := hχ.comp ((contDiff_norm_sq ℝ (E := H)).div_const (R ^ 2))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.contDiff.comp
    ((hq.smul contDiff_id).prodMk ((contDiff_const.sub hq).mul contDiff_const))

/-- The original point is unchanged on the inner ball, with added coordinate zero. -/
theorem radialCap_eq_inner {χ : ℝ → ℝ} (hχ1 : ∀ s, s ≤ 1 → χ s = 1)
    {R : ℝ} (hR : 0 < R) {z : H} (hz : ‖z‖ ≤ R) :
    radialCap χ R z = WithLp.toLp 2 (z, (0 : ℝ)) := by
  have hq : χ (‖z‖ ^ 2 / R ^ 2) = 1 := hχ1 _
    ((div_le_one (sq_pos_of_pos hR)).mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hz))
  simp only [radialCap, hq, one_smul, sub_self, zero_mul]

/-- The far exterior is mapped to one fixed point, including at its boundary. -/
theorem radialCap_eq_outer {χ : ℝ → ℝ} (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    {R : ℝ} (hR : 0 < R) {z : H} (hz : 2 * R ≤ ‖z‖) :
    radialCap χ R z = WithLp.toLp 2 ((0 : H), R) := by
  have hq : χ (‖z‖ ^ 2 / R ^ 2) = 0 := hχ0 _
    ((le_div_iff₀ (sq_pos_of_pos hR)).mpr (by
      nlinarith [sq_nonneg (‖z‖ - 2 * R)]))
  simp only [radialCap, hq, zero_smul, sub_zero, one_mul]

/-- The cap never increases the norm. -/
theorem norm_radialCap_le {χ : ℝ → ℝ} (hχ : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) {R : ℝ} (hR : 0 < R) (z : H) :
    ‖radialCap χ R z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [radialCap_norm_sq]
  let q := χ (‖z‖ ^ 2 / R ^ 2)
  change q ^ 2 * ‖z‖ ^ 2 + (1 - q) ^ 2 * R ^ 2 ≤ ‖z‖ ^ 2
  by_cases hz : ‖z‖ ≤ R
  · have hq : q = 1 := hχ1 _
      ((div_le_one (sq_pos_of_pos hR)).mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hz))
    rw [hq]
    simp only [one_pow, one_mul, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    exact le_rfl
  · have hRz : R ^ 2 ≤ ‖z‖ ^ 2 :=
      (sq_le_sq₀ hR.le (norm_nonneg _)).mpr (le_of_not_ge hz)
    calc
      _ ≤ q ^ 2 * ‖z‖ ^ 2 + (1 - q) ^ 2 * ‖z‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hRz (sq_nonneg (1 - q)))
      _ ≤ ‖z‖ ^ 2 := by
        have hq := hχ (‖z‖ ^ 2 / R ^ 2)
        have hprod : 0 ≤ q * (1 - q) * ‖z‖ ^ 2 :=
          mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (sq_nonneg _)
        nlinarith only [hprod]

/-- Outside the inner ball, the added coordinate prevents the image from
approaching the origin. This holds for every scalar cutoff value. -/
theorem radialCap_norm_sq_lower (χ : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    {z : H} (hz : R ≤ ‖z‖) :
    R ^ 2 / 2 ≤ ‖radialCap χ R z‖ ^ 2 := by
  rw [radialCap_norm_sq]
  let q := χ (‖z‖ ^ 2 / R ^ 2)
  have hRz : R ^ 2 ≤ ‖z‖ ^ 2 := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hz
  have hmul := mul_le_mul_of_nonneg_left hRz (sq_nonneg q)
  have hsq := mul_nonneg (sq_nonneg (q - (1 / 2 : ℝ))) (sq_nonneg R)
  change R ^ 2 / 2 ≤ q ^ 2 * ‖z‖ ^ 2 + (1 - q) ^ 2 * R ^ 2
  nlinarith only [hmul, hsq]

/-- The radial component of the capped differential is an explicit scalar
multiple of the original radial component. Tangential drift creates no
uncontrolled radial term. -/
theorem inner_fderiv_radialCap {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (R : ℝ) (z w : H) :
    ⟪fderiv ℝ (radialCap χ R) z w, radialCap χ R z⟫ =
      ((χ (‖z‖ ^ 2 / R ^ 2)) ^ 2 +
        2 * (deriv χ (‖z‖ ^ 2 / R ^ 2) / R ^ 2) *
          (χ (‖z‖ ^ 2 / R ^ 2) * ‖z‖ ^ 2 -
            (1 - χ (‖z‖ ^ 2 / R ^ 2)) * R ^ 2)) * ⟪w, z⟫ := by
  let q : H → ℝ := fun x => χ (‖x‖ ^ 2 / R ^ 2)
  have hu : ContDiff ℝ ∞ (fun x : H => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hq : DifferentiableAt ℝ q z :=
    (hχ.comp ((contDiff_norm_sq ℝ (E := H)).div_const (R ^ 2))).differentiable (by simp) z
  have hval : fderiv ℝ q z w =
      (deriv χ (‖z‖ ^ 2 / R ^ 2) / R ^ 2) * (2 * ⟪w, z⟫) := by
    have heq := Analysis.fderiv_energy_cutoff_apply
      (hu.differentiable (by simp) z)
      (hχ.differentiable (by simp) (‖z‖ ^ 2 / R ^ 2)) (R := R ^ 2) w
    simpa only [q, fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, two_smul, two_mul,
      add_apply,
      real_inner_comm z w] using heq
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm
  have hp := (hq.hasFDerivAt.smul (hasFDerivAt_id z)).prodMk
    (((hasFDerivAt_const (1 : ℝ) z).sub hq.hasFDerivAt).mul_const R)
  have hder := L.hasFDerivAt.comp z hp
  change HasFDerivAt (radialCap χ R) _ z at hder
  rw [hder.fderiv]
  change ⟪WithLp.toLp 2
      (q z • w + fderiv ℝ q z w • z, R * (0 - fderiv ℝ q z w)),
    WithLp.toLp 2 (q z • z, (1 - q z) * R)⟫ = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_add_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.inner_apply, hval]
  dsimp only [q]
  ring


private theorem radialCap_coefficient_bound {q u d C : ℝ}
    (hq : 0 ≤ q ∧ q ≤ 1) (hu : 1 ≤ u ∧ u ≤ 2) (hd : |d| ≤ C) :
    |q ^ 2 + 2 * d * (q * u - (1 - q))| ≤ 1 + 6 * C := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hq.1, hq.2]
  have hqu0 : 0 ≤ q * u := mul_nonneg hq.1 (le_trans zero_le_one hu.1)
  have hqu : q * u ≤ 2 := by
    simpa only [one_mul] using mul_le_mul hq.2 hu.2 (le_trans zero_le_one hu.1) zero_le_one
  have he : |q * u - (1 - q)| ≤ 3 := by
    apply abs_le.mpr
    constructor <;> linarith only [hqu0, hqu, hq.1, hq.2]
  have hprod : 2 * |d| * |q * u - (1 - q)| ≤ 6 * C := by
    calc
      _ ≤ 2 * |d| * 3 := mul_le_mul_of_nonneg_left he
        (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = 6 * |d| := by ring
      _ ≤ 6 * C := mul_le_mul_of_nonneg_left hd (by norm_num)
  calc
    _ ≤ |q ^ 2| + |2 * d * (q * u - (1 - q))| := abs_add_le _ _
    _ = q ^ 2 + 2 * |d| * |q * u - (1 - q)| := by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ 1 + 6 * C := add_le_add hq2 hprod

/-- The cap preserves radial integrability with one constant independent of
its radius. The weight uses the equivalent squared-radius denominator. -/
theorem radialCap_radial_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (hχd0 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχd : ∀ s, |deriv χ s| ≤ C)
    {R : ℝ} (hR : 0 < R) (z w : H) :
    |⟪fderiv ℝ (radialCap χ R) z w, radialCap χ R z⟫| /
        (1 + ‖radialCap χ R z‖ ^ 2) ≤
      (4 + 24 * C) * (|⟪w, z⟫| / (1 + ‖z‖ ^ 2)) := by
  let u := ‖z‖ ^ 2 / R ^ 2
  have hp : 0 < 1 + ‖radialCap χ R z‖ ^ 2 := by positivity
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  by_cases hu1 : u < 1
  · have hq : χ u = 1 := hχ1 u hu1.le
    have hd : deriv χ u = 0 := hχd0 u (Or.inl hu1)
    have heq : |⟪fderiv ℝ (radialCap χ R) z w, radialCap χ R z⟫| /
        (1 + ‖radialCap χ R z‖ ^ 2) = |⟪w, z⟫| / (1 + ‖z‖ ^ 2) := by
      rw [inner_fderiv_radialCap hχ, radialCap_norm_sq]
      change |(χ u ^ 2 + 2 * (deriv χ u / R ^ 2) *
          (χ u * ‖z‖ ^ 2 - (1 - χ u) * R ^ 2)) * ⟪w, z⟫| /
        (1 + (χ u ^ 2 * ‖z‖ ^ 2 + (1 - χ u) ^ 2 * R ^ 2)) = _
      rw [hq, hd]
      simp
    rw [heq]
    exact le_mul_of_one_le_left (div_nonneg (abs_nonneg _) hz.le) (by linarith)
  by_cases hu2 : 2 < u
  · have hq : χ u = 0 := hχ0 u hu2.le
    have hd : deriv χ u = 0 := hχd0 u (Or.inr hu2)
    have heq : ⟪fderiv ℝ (radialCap χ R) z w, radialCap χ R z⟫ = 0 := by
      rw [inner_fderiv_radialCap hχ]
      change (χ u ^ 2 + 2 * (deriv χ u / R ^ 2) *
        (χ u * ‖z‖ ^ 2 - (1 - χ u) * R ^ 2)) * ⟪w, z⟫ = 0
      rw [hq, hd]
      simp
    rw [heq, abs_zero, zero_div]
    exact mul_nonneg (by linarith) (div_nonneg (abs_nonneg _) hz.le)
  have hu : 1 ≤ u ∧ u ≤ 2 := ⟨le_of_not_gt hu1, le_of_not_gt hu2⟩
  have hcoeff : (χ u ^ 2 + 2 * (deriv χ u / R ^ 2) *
      (χ u * ‖z‖ ^ 2 - (1 - χ u) * R ^ 2)) =
      χ u ^ 2 + 2 * deriv χ u * (χ u * u - (1 - χ u)) := by
    dsimp only [u]
    field_simp [hR.ne']
  have hcap : |⟪fderiv ℝ (radialCap χ R) z w, radialCap χ R z⟫| ≤
      (1 + 6 * C) * |⟪w, z⟫| := by
    rw [inner_fderiv_radialCap hχ]
    change |(χ u ^ 2 + 2 * (deriv χ u / R ^ 2) *
      (χ u * ‖z‖ ^ 2 - (1 - χ u) * R ^ 2)) * ⟪w, z⟫| ≤ _
    rw [hcoeff, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (radialCap_coefficient_bound (hχb u) hu (hχd u)) (abs_nonneg _)
  have hRz : R ≤ ‖z‖ := by
    apply (sq_le_sq₀ hR.le (norm_nonneg _)).mp
    have ht := (le_div_iff₀ (sq_pos_of_pos hR)).mp hu.1
    simpa only [one_mul] using ht
  have hupper : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hu.2
  have hratio : 1 + ‖z‖ ^ 2 ≤ 4 * (1 + ‖radialCap χ R z‖ ^ 2) := by
    nlinarith only [radialCap_norm_sq_lower χ hR hRz, hupper]
  calc
    _ ≤ ((1 + 6 * C) * |⟪w, z⟫|) / (1 + ‖radialCap χ R z‖ ^ 2) :=
      div_le_div_of_nonneg_right hcap hp.le
    _ ≤ (4 * (1 + 6 * C) * |⟪w, z⟫|) / (1 + ‖z‖ ^ 2) := by
      apply (div_le_div_iff₀ hp hz).mpr
      have hm := mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (by linarith : 0 ≤ 1 + 6 * C) (abs_nonneg ⟪w, z⟫))
      nlinarith only [hm]
    _ = (4 + 24 * C) * (|⟪w, z⟫| / (1 + ‖z‖ ^ 2)) := by ring


variable [FiniteDimensional ℝ H]

/-- The difference from the exterior constant has genuine compact support. -/
theorem hasCompactSupport_radialCap_sub_const {χ : ℝ → ℝ}
    (hχ0 : ∀ s, 2 ≤ s → χ s = 0) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun z : H => radialCap χ R z - WithLp.toLp 2 ((0 : H), R)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : H) (2 * R))
  intro z hz
  by_contra h
  have hnorm : 2 * R ≤ ‖z‖ := by
    have : ¬ ‖z‖ ≤ 2 * R := by simpa only [Metric.mem_closedBall, dist_zero_right] using h
    exact (lt_of_not_ge this).le
  exact hz (sub_eq_zero.mpr (radialCap_eq_outer hχ0 hR hnorm))

/-- The cap differential is compactly supported, so it localizes the full drift. -/
theorem hasCompactSupport_fderiv_radialCap {χ : ℝ → ℝ}
    (hχ0 : ∀ s, 2 ≤ s → χ s = 0) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fderiv ℝ (radialCap (H := H) χ R)) := by
  have heq : fderiv ℝ (fun z : H => radialCap χ R z - WithLp.toLp 2 ((0 : H), R)) =
      fderiv ℝ (radialCap χ R) := by
    funext z
    exact fderiv_sub_const _
  rw [← heq]
  exact (hasCompactSupport_radialCap_sub_const (H := H) hχ0 hR).fderiv ℝ

/-- The range lies in an explicit compact set even in dimension zero. -/
theorem exists_compact_radialCap_range {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 2 ≤ s → χ s = 0) {R : ℝ} (hR : 0 < R) :
    ∃ K : Set (WithLp 2 (H × ℝ)), IsCompact K ∧ ∀ z : H, radialCap χ R z ∈ K := by
  refine ⟨radialCap χ R '' Metric.closedBall (0 : H) (2 * R) ∪
    {WithLp.toLp 2 ((0 : H), R)},
    ((isCompact_closedBall _ _).image (contDiff_radialCap hχ R).continuous).union
      isCompact_singleton, ?_⟩
  intro z
  by_cases hz : ‖z‖ ≤ 2 * R
  · exact Or.inl ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
  · exact Or.inr (radialCap_eq_outer hχ0 hR (le_of_not_ge hz))

end SpaceTimeHWI.Kinetic
end
