/-
Gibbs-renormalized spatial pairing of actual Galilean density/current integrals.
-/
module

public import SpaceTimeHWI.Analysis.GalileanCurrentPairing
public import SpaceTimeHWI.Probability.GibbsHamiltonian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-!
# Actual smoothed Gibbs spatial identity

The phase density ratio is the literal moving-kernel integral against an
original law, divided by the actual Gibbs reference density. Its smoothness
is derived from the original integrable Lebesgue density and compact smooth
kernel; it is not an assumption on the original density.

The proved kernel adjoint identity and Gibbs Hamiltonian integration by
parts then give the nonlinear spatial pairing. The velocity term is kept
as the derivative of the compact nonlinear test. All displayed integrals
are genuine, using only local acceleration integrability.

These ordinary providers supply the spatial side of the smoothed time-chain
formula. They do not pass to the smoothing limit or assert source A.4.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis
open scoped ContDiff Distributions Convolution

namespace SpaceTimeHWI.Probability

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private instance pairingPhaseVolume_isAddHaarMeasure :
    (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance pairingPhaseVolume_isNegInvariant :
    (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The original law's actual kernel integral is smooth because it equals
the convolution of its genuine L1 density with a compact smooth kernel.
The original density need not be smooth. -/
theorem contDiff_galilean_kernel_integral_of_density
    (ν : Measure P) {r : P → ℝ} (hr : Integrable r volume)
    (hr0 : ∀ᵐ z ∂volume, 0 ≤ r z)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (r z)))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) (t : ℝ) :
    ContDiff ℝ ∞ (fun z : P => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂ν) := by
  let K : P → ℝ := fun z => k (z.1 - t • z.2, z.2)
  have hK : ContDiff ℝ ∞ K :=
    hk.comp ((contDiff_fst.sub (contDiff_snd.const_smul t)).prodMk contDiff_snd)
  have hcK : HasCompactSupport K := hck.comp_homeomorph (galileanShear t).symm
  have hc : ContDiff ℝ ∞ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) :=
    hcK.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hK hr.locallyIntegrable
  have heq : (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) = fun z : P => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂ν := by
    funext z
    rw [convolution_lsmul_swap, hν,
      integral_withDensity_eq_integral_toReal_smul₀ hr.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hr0] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
    change k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) * r y =
      r y * k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
    exact mul_comm _ _
  rwa [heq] at hc

/-- The actual raw kernel time derivative has the Gibbs-renormalized
spatial pairing. The corrected force is literally the smoothed bare
acceleration plus the observation force times the smoothed density.
Smoothness and every displayed integrability are derived. -/
theorem gibbs_galilean_renormalized_pairing
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : ProbabilityMeasure P) {r : P → ℝ} (hr : Integrable r volume)
    (hr0 : ∀ᵐ z ∂volume, 0 ≤ r z)
    (hν : (ν : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r z)))
    {B : P → V} (hB : LocallyIntegrable B (ν : Measure P))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) (t : ℝ)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let R : P → ℝ := fun z => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂(ν : Measure P)
    let M : P → V := fun z => ∫ y,
      k (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • B y ∂(ν : Measure P)
    let g : P → ℝ := fun z => R z / w z
    let W : P → V := fun z => (w z)⁻¹ • (M z + R z • gradient U z.1)
    let φ : P → ℝ := fun z => ψ z * deriv β (g z)
    let D : P → ℝ := fun z => ∫ y,
      fderiv ℝ (fun q : Z =>
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))
        (t, y) (1, (y.2, B y)) ∂(ν : Measure P)
    Integrable (fun z => φ z * D z) volume ∧
    Integrable (fun z => β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1)) μ ∧
    Integrable (fun z => fderiv ℝ φ z (0, W z)) μ ∧
    (∫ z, φ z * D z) = ∫ z,
      β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1) +
        fderiv ℝ φ z (0, W z) ∂μ := by
  intro μ w R M g W φ D
  have hw : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hR : ContDiff ℝ ∞ R :=
    contDiff_galilean_kernel_integral_of_density (ν : Measure P) hr hr0 hν hk hck t
  have hg : ContDiff ℝ ∞ g := hR.div hw (fun z => (hw0 z).ne')
  have hβd : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.mp hβ).2
  have hφ : ContDiff ℝ 1 φ := (ψ.contDiff.mul (hβd.comp hg)).of_le (by simp)
  have hcφ : HasCompactSupport φ := ψ.hasCompactSupport.mul_right
  have hp := integral_galilean_kernel_time_derivative_eq_averaged_current
    hB (hk.of_le (by simp)) hck hφ hcφ t
  change Integrable (fun z => φ z * D z) volume ∧
    Integrable (fun z => R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z)) volume ∧
    (∫ z, φ z * D z) = ∫ z,
      R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z) at hp
  have hG := gibbs_hamiltonian_renormalized_test U hU hZ hg hβ ψ
  change Integrable (fun z => g z * fderiv ℝ φ z (z.2, -gradient U z.1)) μ ∧
    Integrable (fun z => β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1)) μ ∧
    (∫ z, g z * fderiv ℝ φ z (z.2, -gradient U z.1) ∂μ) =
      ∫ z, β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1) ∂μ at hG
  have hwg (z : P) : w z * g z = R z := by
    rw [mul_comm]
    exact div_mul_cancel₀ (R z) (hw0 z).ne'
  have hInt (f : P → ℝ) : Integrable f μ ↔ Integrable (fun z => w z * f z) volume := by
    rw [hμ, integrable_withDensity_iff_integrable_smul'
      hw.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hIntegral (f : P → ℝ) : (∫ z, f z ∂μ) = ∫ z, w z * f z := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul
      hw.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hw0 _)), smul_eq_mul]
  have hHamiltonian : Integrable
      (fun z => R z * fderiv ℝ φ z (z.2, -gradient U z.1)) volume := by
    have hi := (hInt _).mp hG.1
    refine hi.congr (Eventually.of_forall fun z => ?_)
    change w z * (g z * fderiv ℝ φ z (z.2, -gradient U z.1)) = _
    rw [← mul_assoc, hwg]
  have hW (z : P) : w z • W z = M z + R z • gradient U z.1 := by
    change w z • ((w z)⁻¹ • (M z + R z • gradient U z.1)) = _
    rw [smul_smul, mul_inv_cancel₀ (hw0 z).ne', one_smul]
  have hforce (z : P) : w z * fderiv ℝ φ z (0, W z) =
      fderiv ℝ φ z (0, M z + R z • gradient U z.1) := by
    calc
      _ = fderiv ℝ φ z (0, w z • W z) := by
        simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using
          ((fderiv ℝ φ z).map_smul (w z) ((0 : V), W z)).symm
      _ = _ := by rw [hW]
  have hsplit (z : P) :
      R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z) =
      R z * fderiv ℝ φ z (z.2, -gradient U z.1) +
        w z * fderiv ℝ φ z (0, W z) := by
    rw [hforce]
    have hv : (z.2, (0 : V)) = (z.2, -gradient U z.1) + (0, gradient U z.1) := by simp
    have hM : ((0 : V), M z + R z • gradient U z.1) =
        (0, M z) + R z • (0, gradient U z.1) := by simp
    rw [hv, hM, map_add, map_add, map_smul]
    simp only [smul_eq_mul]
    ring
  have hVelocityWeighted : Integrable (fun z => w z * fderiv ℝ φ z (0, W z)) volume := by
    refine (hp.2.1.sub hHamiltonian).congr (Eventually.of_forall fun z => ?_)
    change (R z * fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, M z)) -
      R z * fderiv ℝ φ z (z.2, -gradient U z.1) = _
    rw [hsplit]
    ring
  have hVelocity : Integrable (fun z => fderiv ℝ φ z (0, W z)) μ :=
    (hInt _).mpr hVelocityWeighted
  refine ⟨hp.1, hG.2.1, hVelocity, ?_⟩
  rw [hp.2.2]
  calc
    _ = (∫ z, R z * fderiv ℝ φ z (z.2, -gradient U z.1)) +
        ∫ z, w z * fderiv ℝ φ z (0, W z) := by
      simp_rw [hsplit]
      exact integral_add hHamiltonian hVelocityWeighted
    _ = (∫ z, g z * fderiv ℝ φ z (z.2, -gradient U z.1) ∂μ) +
        ∫ z, fderiv ℝ φ z (0, W z) ∂μ := by
      rw [hIntegral, hIntegral]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      rw [← mul_assoc, hwg]
    _ = _ := by
      rw [hG.2.2, integral_add hG.2.1 hVelocity]

end SpaceTimeHWI.Probability

end
