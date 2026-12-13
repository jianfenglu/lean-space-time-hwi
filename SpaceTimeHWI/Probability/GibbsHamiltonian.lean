/-
Hamiltonian integration by parts for the literal Gibbs phase law.
-/
module

public import SpaceTimeHWI.Analysis.HamiltonianIntegration
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gibbs Hamiltonian stationarity and compact renormalized tests

The reference law is the actual normalized spatial Gibbs measure times the
standard Gaussian. Its directional derivative along `(v,-gradient U)`
vanishes pointwise. Combining this with proved directional Lebesgue
integration by parts gives genuine Hamiltonian stationarity on compact C1
tests and the nonlinear compact-test identity used in local renormalization.

Smoothness of the density ratio in the last provider is for an actual
smoothed approximant. No such smoothness, stationarity identity, or chain
rule is assumed for an original weak source density.
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace MetaMathlibExt
open scoped ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Probability

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- The Hamiltonian direction annihilates the literal Gibbs phase weight.
This is a pointwise derivative computation, independent of normalization
finiteness; the actual probability-law theorems below require that domain. -/
theorem fderiv_gibbs_phase_density_hamiltonian (U : V → ℝ)
    (hU : ContDiff ℝ ∞ U) (z : P) :
    fderiv ℝ (fun q : P =>
      (Real.exp (-U q.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal q.2) z
      (z.2, -gradient U z.1) = 0 := by
  have ha := ((((hU.differentiable (by simp) z.1).hasFDerivAt).comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).neg.exp).mul_const (∫ x, Real.exp (-U x))⁻¹
  have hb := ((contDiff_stdGaussianPDFReal.differentiable (by simp) z.2).hasFDerivAt).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd := ha.mul hb
  simp only [Function.comp_def, Pi.neg_apply] at hd
  simp only [div_eq_mul_inv]
  change fderiv ℝ ((fun q : P => Real.exp (-U q.1) * (∫ x, Real.exp (-U x))⁻¹) *
    (fun q : P => stdGaussianPDFReal q.2)) z (z.2, -gradient U z.1) = 0
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply]
  rw [fderiv_stdGaussianPDFReal_apply, inner_neg_right, inner_gradient_right]
  simp only [conj_trivial]
  ring

private theorem integral_weighted_hamiltonian_eq_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) {f : P → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    Integrable (fun z => w z * fderiv ℝ f z (z.2, -gradient U z.1)) volume ∧
      (∫ z, w z * fderiv ℝ f z (z.2, -gradient U z.1)) = 0 := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : ContDiff ℝ 1 w := (contDiff_gibbs_phase_density U hU).of_le (by simp)
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv (by simp))
  have hprod := Analysis.integrable_and_integral_fderiv_separated_drift_eq_zero
    hgrad.neg (hf.mul hw) (hc.mul_right (f' := w))
  have heq : (fun z : P => fderiv ℝ (fun q => f q * w q) z (z.2, -gradient U z.1)) =
      fun z => w z * fderiv ℝ f z (z.2, -gradient U z.1) := by
    funext z
    rw [fderiv_fun_mul (hf.differentiable one_ne_zero z) (hw.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hz : fderiv ℝ w z (z.2, -gradient U z.1) = 0 :=
      fderiv_gibbs_phase_density_hamiltonian U hU z
    rw [hz]
    ring
  simp only [Pi.neg_apply] at hprod
  rw [heq] at hprod
  exact hprod

/-- The actual Gibbs probability law is stationary against compact C1
Hamiltonian tests. Integrability is proved; a divergent partition function
is excluded by the genuine Gibbs domain. -/
theorem integrable_and_integral_gibbs_hamiltonian_eq_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {f : P → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun z => fderiv ℝ f z (z.2, -gradient U z.1))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ∧
      (∫ z, fderiv ℝ f z (z.2, -gradient U z.1)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 0 := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 (z : P) : 0 ≤ w z := (gibbs_phase_density_pos U hZ z).le
  have hweighted := integral_weighted_hamiltonian_eq_zero U hU hf hc
  change Integrable (fun z => w z * fderiv ℝ f z (z.2, -gradient U z.1)) volume ∧
    (∫ z, w z * fderiv ℝ f z (z.2, -gradient U z.1)) = 0 at hweighted
  rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
  constructor
  · apply (integrable_withDensity_iff_integrable_smul'
      hw.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] using hweighted.1
  · rw [integral_withDensity_eq_integral_toReal_smul
      hw.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] using hweighted.2

private theorem compact_fderiv_apply {f : P → ℝ} (hc : HasCompactSupport f) (B : P → P) :
    HasCompactSupport (fun z => fderiv ℝ f z (B z)) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro z hz
  by_contra hnot
  exact hz (by
    change fderiv ℝ f z (B z) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply])

private theorem gibbs_hamiltonian_compact_ibp
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {f g : P → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => g z * fderiv ℝ f z (z.2, -gradient U z.1)) μ ∧
      Integrable (fun z => f z * fderiv ℝ g z (z.2, -gradient U z.1)) μ ∧
      (∫ z, g z * fderiv ℝ f z (z.2, -gradient U z.1) ∂μ) =
        -(∫ z, f z * fderiv ℝ g z (z.2, -gradient U z.1) ∂μ) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv (by simp))
  have hH : Continuous (fun z : P => (z.2, -gradient U z.1)) :=
    continuous_snd.prodMk (hgrad.comp continuous_fst).neg
  have hleft : Integrable (fun z => g z * fderiv ℝ f z (z.2, -gradient U z.1)) μ :=
    (hg.continuous.mul ((hf.continuous_fderiv one_ne_zero).clm_apply hH)).integrable_of_hasCompactSupport
      ((compact_fderiv_apply hfc _).mul_left)
  have hright : Integrable (fun z => f z * fderiv ℝ g z (z.2, -gradient U z.1)) μ :=
    (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply hH)).integrable_of_hasCompactSupport
      (hfc.mul_right)
  have hz := (integrable_and_integral_gibbs_hamiltonian_eq_zero U hU hZ
    (hf.mul hg) (hfc.mul_right (f' := g))).2
  have heq (z : P) : fderiv ℝ (fun q => f q * g q) z (z.2, -gradient U z.1) =
      g z * fderiv ℝ f z (z.2, -gradient U z.1) +
        f z * fderiv ℝ g z (z.2, -gradient U z.1) := by
    rw [fderiv_fun_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [heq] at hz
  rw [integral_add hleft hright] at hz
  exact ⟨hleft, hright, by linarith⟩

/-- The nonlinear compact-test Hamiltonian term for a smooth approximant
equals the source `β(g) L_a ψ` term. Both integrals are genuinely integrable
under the actual Gibbs law. The identity follows from reference stationarity
and the proved classical product/chain derivatives. -/
theorem gibbs_hamiltonian_renormalized_test
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {g : P → ℝ} (hg : ContDiff ℝ ∞ g)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => g z * fderiv ℝ (fun q => ψ q * deriv β (g q)) z
      (z.2, -gradient U z.1)) μ ∧
      Integrable (fun z => β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1)) μ ∧
      (∫ z, g z * fderiv ℝ (fun q => ψ q * deriv β (g q)) z
        (z.2, -gradient U z.1) ∂μ) =
      ∫ z, β (g z) * fderiv ℝ ψ z (z.2, -gradient U z.1) ∂μ := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  have hβd : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.mp hβ).2
  have htest : ContDiff ℝ 1 (fun z => ψ z * deriv β (g z)) :=
    (ψ.contDiff.mul (hβd.comp hg)).of_le (by simp)
  have hi := gibbs_hamiltonian_compact_ibp U hU hZ htest
    (ψ.hasCompactSupport.mul_right) (hg.of_le (by simp))
  have hj := gibbs_hamiltonian_compact_ibp U hU hZ (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport ((hβ.comp hg).of_le (by simp))
  simp only [Function.comp_def] at hj
  refine ⟨hi.1, hj.1, ?_⟩
  rw [hi.2.2, hj.2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have hd := ((hβ.differentiable (by simp) (g z)).hasDerivAt).comp_hasFDerivAt z
    ((hg.differentiable (by simp) z).hasFDerivAt)
  change (ψ z * deriv β (g z)) * fderiv ℝ g z (z.2, -gradient U z.1) =
    ψ z * fderiv ℝ (β ∘ g) z (z.2, -gradient U z.1)
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

end SpaceTimeHWI.Probability

end
