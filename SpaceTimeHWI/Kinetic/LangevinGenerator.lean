/-
Underdamped Langevin generators, L²(μ) integration by parts, energy-cutoff bounds,
and essential m-dissipativity in L²(μ).
-/
module

public import SpaceTimeHWI.Kinetic.ModifiedEntropy
public import SpaceTimeHWI.Kinetic.EnergyCutoff
public import SpaceTimeHWI.Analysis.HamiltonianIntegration
public import SpaceTimeHWI.Analysis.StandardMollifier
public import SpaceTimeHWI.Analysis.ConvolutionL2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import SpaceTimeHWI.Analysis.MeasurePreservingAverageL2
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Underdamped Langevin generators and essential m-dissipativity

For smooth potential `U : EuclideanSpace ℝ (Fin d) → ℝ` with finite Gibbs
partition function `Z_x = ∫ exp (-U) < ∞` and uniform Hessian lower bound `∇²U ⪰ K I`:

1. **Generators & L²(μ) IBP**: `langevinTransportOp` (`L_a`), `langevinOUOp` (`L_s`),
   `langevinDensityGen` (`A_0 = -L_a + γ L_s`), `langevinObservableGen` (`L_0 = L_a + γ L_s`),
   antisymmetry/symmetry, convex chain rule, duality, and dissipativity `λ ‖φ‖ ≤ ‖(λ - A_0) φ‖`.
2. **Density of smooth compact functions & OU energy cutoff**: `C_c^∞(P)` is dense in `L²(μ)`
   and the energy cutoffs satisfy uniform `|L_s ψ_R| ≤ C_s` bounds for `R ≥ 1`.
3. **Essential m-dissipativity**: `ran(λ I - A_0)` and `ran(λ I - L_0)` are dense in `L²(μ)`
   for every `λ > 0, γ > 0`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric
open MetaMathlibExt SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff Convolution RealInnerProductSpace Topology Distributions BigOperators

namespace SpaceTimeHWI.Kinetic

section GeneratorsAndIBP

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The velocity Laplacian `Δ_v φ = ∑ᵢ ∂²_{vᵢ vᵢ} φ` of a phase-space observable. -/
@[expose] noncomputable def phaseVelLaplacian (φ : P → ℝ) (z : P) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun q : P => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) z
      (0, EuclideanSpace.single i (1 : ℝ))

/-- The velocity gradient `∇_v φ` of a phase-space observable. -/
@[expose] noncomputable def phaseVelGrad (φ : P → ℝ) (z : P) : V :=
  gradient (fun v : V => φ (z.1, v)) z.2

/-- The Hamiltonian transport operator `L_a φ = v · ∇_x φ - ∇U(x) · ∇_v φ`. -/
@[expose] noncomputable def langevinTransportOp (U : V → ℝ) (φ : P → ℝ) (z : P) : ℝ :=
  fderiv ℝ φ z (z.2, -gradient U z.1)

/-- The velocity Ornstein-Uhlenbeck operator `L_s φ = Δ_v φ - v · ∇_v φ`. -/
@[expose] noncomputable def langevinOUOp (φ : P → ℝ) (z : P) : ℝ :=
  phaseVelLaplacian φ z - fderiv ℝ φ z (0, z.2)

/-- The formal `L²(μ)` generator `A_0 φ = (-L_a + γ L_s) φ` of the density semigroup. -/
@[expose] noncomputable def langevinDensityGen (U : V → ℝ) (γ : ℝ) (φ : P → ℝ) (z : P) : ℝ :=
  -langevinTransportOp U φ z + γ * langevinOUOp φ z

/-- The formal `L²(μ)` generator `L_0 φ = (L_a + γ L_s) φ` of the observable semigroup. -/
@[expose] noncomputable def langevinObservableGen (U : V → ℝ) (γ : ℝ) (φ : P → ℝ) (z : P) : ℝ :=
  langevinTransportOp U φ z + γ * langevinOUOp φ z

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

theorem phaseVelLaplacian_time_slice {φ : Z → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) (z : P) :
    phaseVelLaplacian (fun q : P => φ (t, q)) z = velocityLaplacian φ (t, z) := by
  dsimp only [phaseVelLaplacian, velocityLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hslice_fun : (fun q : P => fderiv ℝ (fun r : P => φ (t, r)) q (0, EuclideanSpace.single i (1 : ℝ))) =
      fun q : P => fderiv ℝ φ (t, q) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
    funext q
    have hcomp : HasFDerivAt (fun r : P => φ (t, r))
        ((fderiv ℝ φ (t, q)).comp (ContinuousLinearMap.inr ℝ ℝ P)) q :=
      ((hφ.differentiable (by norm_num) (t, q)).hasFDerivAt).comp q
        ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [hslice_fun]
  have hd_outer_cd : ContDiff ℝ 1
      (fun p : Z => fderiv ℝ φ p (0, (0, EuclideanSpace.single i (1 : ℝ)))) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd_outer : DifferentiableAt ℝ
      (fun p : Z => fderiv ℝ φ p (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z) :=
    hd_outer_cd.differentiable one_ne_zero (t, z)
  have hcomp2 : HasFDerivAt (fun q : P => fderiv ℝ φ (t, q) (0, (0, EuclideanSpace.single i (1 : ℝ))))
      ((fderiv ℝ (fun p : Z => fderiv ℝ φ p (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ P)) z :=
    hd_outer.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  change (fderiv ℝ (fun q : P => fderiv ℝ φ (t, q) (0, (0, EuclideanSpace.single i (1 : ℝ)))) z)
    (0, EuclideanSpace.single i (1 : ℝ)) = _
  rw [hcomp2.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma inner_phaseVelGrad {φ : P → ℝ} {z : P} (hφ : DifferentiableAt ℝ φ z) (w : V) :
    ⟪phaseVelGrad φ z, w⟫ = fderiv ℝ φ z (0, w) := by
  have hs : HasFDerivAt (fun v : V => φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ V V)) z.2 :=
    hφ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  rw [phaseVelGrad, inner_gradient_left, hs.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma inner_euclidean_single (v : V) (i : Fin d) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = v i := by
  simp [PiLp.inner_apply]

private lemma sum_inner_single_smul (v : V) :
    (∑ i : Fin d, ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  simp [PiLp.inner_apply, Pi.single_apply]

private lemma fderiv_gibbsPhaseDensity_spatial (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (z : P) (u : V) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x : V, Real.exp (-U x))) * stdGaussianPDFReal q.2
    fderiv ℝ w z (u, (0 : V)) = -w z * fderiv ℝ U z.1 u := by
  intro w
  let Zx : ℝ := ∫ x : V, Real.exp (-U x)
  have hs : HasFDerivAt (fun x : V => (x, z.2)) (ContinuousLinearMap.inl ℝ V V) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hw_diff : DifferentiableAt ℝ w z :=
    ((contDiff_gibbs_phase_density (m := d) U hU).differentiable (by simp)) z
  have hc := hw_diff.hasFDerivAt.comp z.1 hs
  have hU_diff : DifferentiableAt ℝ U z.1 := (hU.differentiable (by simp)) z.1
  have hexp1 : HasFDerivAt (fun x : V => Real.exp (-U x))
      ((-Real.exp (-U z.1)) • fderiv ℝ U z.1) z.1 := by
    have h1 := hU_diff.hasFDerivAt.neg.exp
    convert h1 using 1
    ext v; simp [smul_eq_mul]
  have hexp : HasFDerivAt (fun x : V => (Real.exp (-U x) / Zx) * stdGaussianPDFReal z.2)
      ((Zx⁻¹ * stdGaussianPDFReal z.2) • ((-Real.exp (-U z.1)) • fderiv ℝ U z.1)) z.1 := by
    have h2 : HasFDerivAt (fun x : V => (Zx⁻¹ * stdGaussianPDFReal z.2) * Real.exp (-U x))
        ((Zx⁻¹ * stdGaussianPDFReal z.2) • ((-Real.exp (-U z.1)) • fderiv ℝ U z.1)) z.1 :=
      hexp1.const_mul (Zx⁻¹ * stdGaussianPDFReal z.2)
    convert h2 using 1
    funext x; ring
  have heq := congrArg (fun A : V →L[ℝ] ℝ => A u) (hc.unique hexp)
  rw [ContinuousLinearMap.comp_apply] at heq
  change fderiv ℝ w z (u, (0 : V)) = _ at heq
  rw [heq]
  simp only [smul_apply, smul_eq_mul]
  dsimp only [w, Zx]
  ring

private lemma fderiv_gibbsPhaseDensity_transport (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (z : P) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x : V, Real.exp (-U x))) * stdGaussianPDFReal q.2
    fderiv ℝ w z (z.2, -gradient U z.1) = 0 := by
  intro w
  have hw_diff : DifferentiableAt ℝ w z :=
    ((contDiff_gibbs_phase_density (m := d) U hU).differentiable (by simp)) z
  have hsplit : (z.2, -gradient U z.1) = (z.2, (0 : V)) + ((0 : V), -gradient U z.1) := by
    ext <;> simp
  rw [hsplit, (fderiv ℝ w z).map_add]
  have hx := fderiv_gibbsPhaseDensity_spatial U hU z z.2
  have hv := fderiv_gibbs_phase_density_velocity U hU z (-gradient U z.1)
  change fderiv ℝ w z ((0 : V), -gradient U z.1) = -w z * ⟪z.2, -gradient U z.1⟫ at hv
  change fderiv ℝ w z (z.2, (0 : V)) = -w z * fderiv ℝ U z.1 z.2 at hx
  rw [hx, hv, inner_neg_right, real_inner_comm (gradient U z.1) z.2, inner_gradient_left]
  ring

private lemma integrable_gibbs_compact {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ : P → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable φ ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
  have hw_cont : Continuous (fun z : P =>
      (Real.exp (-U z.1) / ∫ x : V, Real.exp (-U x)) * stdGaussianPDFReal z.2) :=
    (contDiff_gibbs_phase_density (m := d) U hU).continuous
  apply (integrable_withDensity_iff_integrable_smul'
    hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  have hmul : Integrable (fun z : P =>
      ((Real.exp (-U z.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal z.2) * φ z) volume :=
    (hw_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left
  refine hmul.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbs_phase_density_pos U hZ z).le, smul_eq_mul]

private lemma integral_gibbs_eq_integral_mul_weight {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ : P → ℝ} (_hφ_int : Integrable φ ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let w : P → ℝ := fun q =>
      (Real.exp (-U q.1) / (∫ x : V, Real.exp (-U x))) * stdGaussianPDFReal q.2
    (∫ z, φ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = ∫ z, w z * φ z ∂volume := by
  intro w
  rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
  have hw_meas : Measurable w := (contDiff_gibbs_phase_density (m := d) U hU).continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbs_phase_density_pos U hZ z).le, smul_eq_mul]

/-- `L_a φ` is `μ`-integrable and has mean zero for compact `C¹` test functions `φ`. -/
theorem integrable_and_integral_langevinTransportOp_eq_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (langevinTransportOp U φ) μ ∧
      (∫ z, langevinTransportOp U φ z ∂μ) = 0 := by
  intro μ
  let w : P → ℝ := fun q =>
    (Real.exp (-U q.1) / (∫ x : V, Real.exp (-U x))) * stdGaussianPDFReal q.2
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density (m := d) U hU
  have hwf_cd : ContDiff ℝ 1 (fun z => w z * φ z) := (hw_cd.of_le (by norm_num)).mul hφ
  have hwf_supp : HasCompactSupport (fun z => w z * φ z) := hφ_supp.mul_left
  have hgrad_cont : Continuous (fun x => -gradient U x) :=
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv (by simp))).neg
  obtain ⟨hint_vol, hzero_vol⟩ :=
    integrable_and_integral_fderiv_separated_drift_eq_zero hgrad_cont hwf_cd hwf_supp
  have heq (z : P) :
      fderiv ℝ (fun q => w q * φ q) z (z.2, -gradient U z.1) = w z * langevinTransportOp U φ z := by
    have h1 := ((hw_cd.differentiable (by simp) z).hasFDerivAt.mul
      ((hφ.differentiable one_ne_zero z).hasFDerivAt))
    change HasFDerivAt (fun q => w q * φ q)
      (w z • fderiv ℝ φ z + φ z • fderiv ℝ w z) z at h1
    rw [h1.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_gibbsPhaseDensity_transport U hU z, mul_zero, add_zero]
    rfl
  have hint_vol' : Integrable (fun z => w z * langevinTransportOp U φ z) volume :=
    hint_vol.congr (Eventually.of_forall heq)
  have hint_μ : Integrable (langevinTransportOp U φ) μ := by
    change Integrable (langevinTransportOp U φ) ((gibbsMeasure volume U hZ).prod (stdGaussian V))
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    refine (integrable_withDensity_iff_integrable_smul'
      hw_cd.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr ?_
    refine hint_vol'.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gibbs_phase_density_pos U hZ z).le, smul_eq_mul]
  refine ⟨hint_μ, ?_⟩
  rw [integral_gibbs_eq_integral_mul_weight hU hZ hint_μ]
  simpa only [heq] using hzero_vol

/-- Product antisymmetry of `L_a`: `∫ φ L_a ψ dμ = - ∫ (L_a φ) ψ dμ` when `φ` has compact support
and `ψ` is `C¹` (not necessarily compactly supported). -/
theorem integral_mul_langevinTransportOp
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ ψ : P → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => φ z * langevinTransportOp U ψ z) μ ∧
      Integrable (fun z => langevinTransportOp U φ z * ψ z) μ ∧
      (∫ z, φ z * langevinTransportOp U ψ z ∂μ) =
        -∫ z, langevinTransportOp U φ z * ψ z ∂μ := by
  intro μ
  have hgrad_cont : Continuous (fun x => -gradient U x) :=
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv (by simp))).neg
  have hLφ_cont : Continuous (langevinTransportOp U φ) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.prodMk (hgrad_cont.comp continuous_fst))
  have hLφ_supp : HasCompactSupport (langevinTransportOp U φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
    by_contra hnot
    have hd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    exact hz (by change fderiv ℝ φ z (z.2, -gradient U z.1) = 0; rw [hd, zero_apply])
  have hLψ_cont : Continuous (langevinTransportOp U ψ) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.prodMk (hgrad_cont.comp continuous_fst))
  have hi1 : Integrable (fun z => φ z * langevinTransportOp U ψ z) μ :=
    integrable_gibbs_compact hU hZ (hφ.continuous.mul hLψ_cont) hφ_supp.mul_right
  have hi2 : Integrable (fun z => langevinTransportOp U φ z * ψ z) μ :=
    integrable_gibbs_compact hU hZ (hLφ_cont.mul hψ.continuous) hLφ_supp.mul_right
  obtain ⟨_, hzero⟩ := integrable_and_integral_langevinTransportOp_eq_zero U hU hZ
    (hφ.mul hψ) hφ_supp.mul_right
  have heq : langevinTransportOp U (fun q => φ q * ψ q) =
      fun z => φ z * langevinTransportOp U ψ z + langevinTransportOp U φ z * ψ z := by
    funext z
    have hp := ((hφ.differentiable one_ne_zero z).hasFDerivAt.mul
      (hψ.differentiable one_ne_zero z).hasFDerivAt)
    change HasFDerivAt (fun q => φ q * ψ q)
      (φ z • fderiv ℝ ψ z + ψ z • fderiv ℝ φ z) z at hp
    change fderiv ℝ (fun q => φ q * ψ q) z (z.2, -gradient U z.1) = _
    rw [hp.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change φ z * langevinTransportOp U ψ z + ψ z * langevinTransportOp U φ z = _
    ring
  rw [heq, integral_add hi1 hi2] at hzero
  refine ⟨hi1, hi2, by linarith⟩

private lemma fderiv_slice_eq {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ) (x v w : V) :
    fderiv ℝ (fun u : V => φ (x, u)) v w = fderiv ℝ φ (x, v) ((0 : V), w) := by
  have hs : HasFDerivAt (fun u : V => (x, u)) (ContinuousLinearMap.inr ℝ V V) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hc := ((hφ.differentiable one_ne_zero (x, v)).hasFDerivAt).comp v hs
  change (fderiv ℝ (φ ∘ Prod.mk x) v) w = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma second_fderiv_slice_eq {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (x v w₁ w₂ : V) :
    fderiv ℝ (fun u : V => fderiv ℝ (fun s : V => φ (x, s)) u w₁) v w₂ =
      fderiv ℝ (fun q : P => fderiv ℝ φ q ((0 : V), w₁)) (x, v) ((0 : V), w₂) := by
  have h1 : (fun u : V => fderiv ℝ (fun s : V => φ (x, s)) u w₁) =
      fun u : V => fderiv ℝ φ (x, u) ((0 : V), w₁) := by
    funext u; exact fderiv_slice_eq (hφ.of_le (by norm_num)) x u w₁
  rw [h1]
  have hd_cd : ContDiff ℝ 1 (fun q : P => fderiv ℝ φ q ((0 : V), w₁)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd : DifferentiableAt ℝ (fun q : P => fderiv ℝ φ q ((0 : V), w₁)) (x, v) :=
    hd_cd.differentiable one_ne_zero (x, v)
  have hs : HasFDerivAt (fun u : V => (x, u)) (ContinuousLinearMap.inr ℝ V V) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hc := hd.hasFDerivAt.comp v hs
  change (fderiv ℝ ((fun q : P => fderiv ℝ φ q ((0 : V), w₁)) ∘ Prod.mk x) v) w₂ = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Velocity slice integration by parts for `L_s`: for fixed `x`, any `C²` test `φ` and `C¹`
weight `η` where at least one of `(fun v => η v)` or `φ` is compactly supported. -/
private lemma integral_mul_langevinOUOp_slice_of_compact
    (x : V) {η : V → ℝ} (hη : ContDiff ℝ 1 η)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport η ∨ HasCompactSupport φ) :
    let κ := stdGaussian V
    Integrable (fun v => η v * langevinOUOp φ (x, v)) κ ∧
      Integrable (fun v => ⟪gradient η v, phaseVelGrad φ (x, v)⟫) κ ∧
      (∫ v, η v * langevinOUOp φ (x, v) ∂κ) =
        -∫ v, ⟪gradient η v, phaseVelGrad φ (x, v)⟫ ∂κ := by
  intro κ
  let e : Fin d → V := fun i => EuclideanSpace.single i (1 : ℝ)
  let ψ : V → ℝ := fun v => φ (x, v)
  have hslice_cd : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hκ_eq : κ = volume.withDensity (fun v => ENNReal.ofReal (stdGaussianPDFReal v)) :=
    stdGaussian_eq_withDensity
  have hκ_int : ∀ {F : V → ℝ}, Continuous F → HasCompactSupport F → Integrable F κ := by
    intro F hFc hFs
    rw [hκ_eq]
    apply (integrable_withDensity_iff_integrable_smul'
      measurable_stdGaussianPDFReal.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    have hmul : Integrable (fun v => stdGaussianPDFReal v * F v) volume :=
      (contDiff_stdGaussianPDFReal.continuous.mul hFc).integrable_of_hasCompactSupport hFs.mul_left
    refine hmul.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg v), smul_eq_mul]
  have hOU_eq (v : V) : langevinOUOp φ (x, v) =
      (∑ i : Fin d, fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i)) - fderiv ℝ ψ v v := by
    dsimp only [langevinOUOp, phaseVelLaplacian]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact (second_fderiv_slice_eq hφ x v (e i) (e i)).symm
    · exact (fderiv_slice_eq (hφ.of_le (by norm_num)) x v v).symm
  have hOU_cont : Continuous (fun v => langevinOUOp φ (x, v)) := by
    simp_rw [hOU_eq]
    refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_)
      ((hslice_cd.continuous_fderiv (by norm_num)).clm_apply continuous_id)
    exact (((hslice_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hgrad_φ_cont : Continuous (fun v => phaseVelGrad φ (x, v)) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hslice_cd.continuous_fderiv (by norm_num))
  have hgrad_η_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hsupp_prod : HasCompactSupport (fun v => η v * langevinOUOp φ (x, v)) ∧
      HasCompactSupport (fun v => ⟪gradient η v, phaseVelGrad φ (x, v)⟫) ∧
      ∀ i : Fin d,
        HasCompactSupport (fun v => (stdGaussianPDFReal v * η v) * fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i)) ∧
        HasCompactSupport (fun v => (stdGaussianPDFReal v * η v) * (⟪v, e i⟫ * fderiv ℝ ψ v (e i))) ∧
        HasCompactSupport (fun v => stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i))) := by
    rcases hsupp with hη_supp | hφ_supp
    · refine ⟨hη_supp.mul_right, ?_, fun i => ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact (hη_supp.fderiv ℝ) fun v hv => ?_
        by_contra hnot
        have h0 : gradient η v = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport hnot, map_zero]
        exact hv (by simp [h0])
      · refine ⟨hη_supp.mul_left.mul_right, hη_supp.mul_left.mul_right,
          (hη_supp.fderiv_apply ℝ (e i)).mul_right.mul_left⟩
    · have hslice_supp : HasCompactSupport ψ := by
        have hemb : Topology.IsClosedEmbedding (fun v : V => (x, v)) :=
          (show Function.LeftInverse Prod.snd (fun v : V => (x, v)) from fun _ => rfl).isClosedEmbedding
            continuous_snd (continuous_const.prodMk continuous_id)
        exact hφ_supp.comp_isClosedEmbedding hemb
      have hOU_supp : HasCompactSupport (fun v => langevinOUOp φ (x, v)) := by
        refine HasCompactSupport.of_support_subset_isCompact hslice_supp fun v hv => ?_
        by_contra hnot
        have hev_deriv : (fun u => fderiv ℝ ψ u) =ᶠ[𝓝 v] 0 := by
          filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport ψ)).mem_nhds hnot] with u hu
          exact fderiv_of_notMem_tsupport ℝ hu
        have h1 : fderiv ℝ ψ v = 0 := fderiv_of_notMem_tsupport ℝ hnot
        have h2 (i : Fin d) : fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v = 0 := by
          have hsub : (fun u => fderiv ℝ ψ u (e i)) =ᶠ[𝓝 v] 0 :=
            hev_deriv.mono fun u hu => by
              change fderiv ℝ ψ u (e i) = 0
              dsimp only at hu
              rw [hu, Pi.zero_apply, zero_apply]
          exact by rw [hsub.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
        exact hv (by simp [hOU_eq v, h1, h2])
      refine ⟨hOU_supp.mul_left, ?_, fun i => ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact hslice_supp fun v hv => ?_
        by_contra hnot
        have hd : fderiv ℝ ψ v = 0 := fderiv_of_notMem_tsupport ℝ hnot
        exact hv (by
          have h0 : phaseVelGrad φ (x, v) = 0 := by
            change gradient ψ v = 0; rw [gradient, hd, map_zero]
          simp [h0])
      · exact ⟨((hslice_supp.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)).mul_left,
          ((hslice_supp.fderiv_apply ℝ (e i)).mul_left).mul_left,
          ((hslice_supp.fderiv_apply ℝ (e i)).mul_left).mul_left⟩
  have hi1 : Integrable (fun v => η v * langevinOUOp φ (x, v)) κ :=
    hκ_int (hη.continuous.mul hOU_cont) hsupp_prod.1
  have hi2 : Integrable (fun v => ⟪gradient η v, phaseVelGrad φ (x, v)⟫) κ :=
    hκ_int (hgrad_η_cont.inner hgrad_φ_cont) hsupp_prod.2.1
  refine ⟨hi1, hi2, ?_⟩
  have hw_fun (v : V) : (stdGaussianPDFReal v * (η v * langevinOUOp φ (x, v))) =
      ∑ i : Fin d, (stdGaussianPDFReal v * η v) *
        (fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) - ⟪v, e i⟫ * fderiv ℝ ψ v (e i)) := by
    rw [hOU_eq v]
    have hvv : fderiv ℝ ψ v v = ∑ i : Fin d, ⟪v, e i⟫ * fderiv ℝ ψ v (e i) := by
      simpa only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul] using
        congrArg (fderiv ℝ ψ v) (sum_inner_single_smul v).symm
    rw [hvv, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e]; ring
  have hcoord (i : Fin d) :
      (∫ v : V, (stdGaussianPDFReal v * η v) *
        (fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) - ⟪v, e i⟫ * fderiv ℝ ψ v (e i)) ∂volume) =
        -∫ v : V, stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i)) ∂volume := by
    let f : V → ℝ := fun v => stdGaussianPDFReal v * η v
    let g : V → ℝ := fun v => fderiv ℝ ψ v (e i)
    have hf_cd : ContDiff ℝ 1 f := (contDiff_stdGaussianPDFReal.of_le (by norm_num)).mul hη
    have hg_cd : ContDiff ℝ 1 g := (hslice_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hf'_formula (v : V) :
        fderiv ℝ f v (e i) =
          stdGaussianPDFReal v * (-(⟪v, e i⟫ * η v) + fderiv ℝ η v (e i)) := by
      have hp := ((contDiff_stdGaussianPDFReal.differentiable (by simp) v).hasFDerivAt.mul
        ((hη.differentiable one_ne_zero v).hasFDerivAt))
      change HasFDerivAt f (stdGaussianPDFReal v • fderiv ℝ η v + η v • fderiv ℝ stdGaussianPDFReal v) v at hp
      rw [hp.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_stdGaussianPDFReal_apply]
      ring
    have h_int1 : Integrable (fun v => f v * fderiv ℝ g v (e i)) volume :=
      (hf_cd.continuous.mul ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hsupp_prod.2.2 i).1
    have h_int3 : Integrable (fun v => stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i))) volume :=
      (contDiff_stdGaussianPDFReal.continuous.mul
        (((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg_cd.continuous)).integrable_of_hasCompactSupport
        (hsupp_prod.2.2 i).2.2
    have h_int_fg : Integrable (fun v => f v * g v) volume := by
      rcases hsupp with hη_supp | hφ_supp
      · exact (hf_cd.continuous.mul hg_cd.continuous).integrable_of_hasCompactSupport (hη_supp.mul_left.mul_right)
      · have hslice_supp : HasCompactSupport ψ := by
          have hemb : Topology.IsClosedEmbedding (fun v : V => (x, v)) :=
            (show Function.LeftInverse Prod.snd (fun v : V => (x, v)) from fun _ => rfl).isClosedEmbedding
              continuous_snd (continuous_const.prodMk continuous_id)
          exact hφ_supp.comp_isClosedEmbedding hemb
        exact (hf_cd.continuous.mul hg_cd.continuous).integrable_of_hasCompactSupport
          ((hslice_supp.fderiv_apply ℝ (e i)).mul_left)
    have h_int2 : Integrable (fun v => fderiv ℝ f v (e i) * g v) volume := by
      have hrew : (fun v => fderiv ℝ f v (e i) * g v) = fun v =>
          -((stdGaussianPDFReal v * η v) * (⟪v, e i⟫ * fderiv ℝ ψ v (e i))) +
            stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i)) := by
        funext v; dsimp only [f, g]; rw [hf'_formula v]; ring
      have h_sub : Integrable (fun v => (stdGaussianPDFReal v * η v) * (⟪v, e i⟫ * fderiv ℝ ψ v (e i))) volume :=
        ((contDiff_stdGaussianPDFReal.continuous.mul hη.continuous).mul
          ((continuous_id.inner continuous_const).mul hg_cd.continuous)).integrable_of_hasCompactSupport
          (hsupp_prod.2.2 i).2.1
      rw [hrew]
      exact h_sub.neg.add h_int3
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := e i) (f := f) (g := g) h_int2 h_int1 h_int_fg
      (fun v _ => (hf_cd.differentiable one_ne_zero v))
      (fun v _ => (hg_cd.differentiable one_ne_zero v))
    have hsplit : (fun v : V => (stdGaussianPDFReal v * η v) *
        (fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) - ⟪v, e i⟫ * fderiv ℝ ψ v (e i))) =
        fun v => f v * fderiv ℝ g v (e i) +
          (fderiv ℝ f v (e i) * g v - stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i))) := by
      funext v; dsimp only [f, g]; rw [hf'_formula v]; ring
    have h_int23 : Integrable (fun v : V =>
        fderiv ℝ f v (e i) * g v - stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i))) volume :=
      h_int2.sub h_int3
    rw [hsplit, integral_add h_int1 h_int23, integral_sub h_int2 h_int3, hibp]
    ring
  have hinner (v : V) : stdGaussianPDFReal v * ⟪gradient η v, phaseVelGrad φ (x, v)⟫ =
      ∑ i : Fin d, stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i)) := by
    have hrep : ⟪gradient η v, phaseVelGrad φ (x, v)⟫ =
        ∑ i : Fin d, fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i) := by
      have hgrad_inner : ⟪gradient η v, phaseVelGrad φ (x, v)⟫ =
          fderiv ℝ η v (phaseVelGrad φ (x, v)) := inner_gradient_left
      rw [hgrad_inner]
      have hinner_sum : fderiv ℝ η v (phaseVelGrad φ (x, v)) =
          ∑ i : Fin d, ⟪phaseVelGrad φ (x, v), e i⟫ * fderiv ℝ η v (e i) := by
        simpa only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul] using
          congrArg (fderiv ℝ η v) (sum_inner_single_smul (phaseVelGrad φ (x, v))).symm
      rw [hinner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, inner_phaseVelGrad (hφ.differentiable (by norm_num) (x, v)) (e i),
        ← fderiv_slice_eq (hφ.of_le (by norm_num)) x v (e i)]
    rw [hrep, Finset.mul_sum]
  have hint_eq_lhs : (∫ v, η v * langevinOUOp φ (x, v) ∂κ) =
      ∫ v, stdGaussianPDFReal v * (η v * langevinOUOp φ (x, v)) ∂volume := by
    rw [hκ_eq, integral_withDensity_eq_integral_toReal_smul measurable_stdGaussianPDFReal.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg v), smul_eq_mul]
  have hint_eq_rhs : (∫ v, ⟪gradient η v, phaseVelGrad φ (x, v)⟫ ∂κ) =
      ∫ v, stdGaussianPDFReal v * ⟪gradient η v, phaseVelGrad φ (x, v)⟫ ∂volume := by
    rw [hκ_eq, integral_withDensity_eq_integral_toReal_smul measurable_stdGaussianPDFReal.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg v), smul_eq_mul]
  change (∫ v, η v * langevinOUOp φ (x, v) ∂κ) = -∫ v, ⟪gradient η v, phaseVelGrad φ (x, v)⟫ ∂κ
  rw [hint_eq_lhs, hint_eq_rhs]
  simp_rw [hw_fun, hinner]
  have hsum_int_l : ∀ i ∈ Finset.univ, Integrable (fun v : V =>
      (stdGaussianPDFReal v * η v) *
        (fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) - ⟪v, e i⟫ * fderiv ℝ ψ v (e i))) volume := by
    intro i _
    have hrew : (fun v : V => (stdGaussianPDFReal v * η v) *
        (fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) - ⟪v, e i⟫ * fderiv ℝ ψ v (e i))) =
        fun v => (stdGaussianPDFReal v * η v) * fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i) -
          (stdGaussianPDFReal v * η v) * (⟪v, e i⟫ * fderiv ℝ ψ v (e i)) := by
      funext v; ring
    have hc1 : Continuous (fun v : V => stdGaussianPDFReal v * η v) :=
      contDiff_stdGaussianPDFReal.continuous.mul hη.continuous
    have hc2a : Continuous (fun v : V => fderiv ℝ (fun u => fderiv ℝ ψ u (e i)) v (e i)) :=
      (((hslice_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hc2b : Continuous (fun v : V => ⟪v, e i⟫ * fderiv ℝ ψ v (e i)) :=
      (continuous_id.inner continuous_const).mul ((hslice_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    rw [hrew]
    exact (hc1.mul hc2a).integrable_of_hasCompactSupport (hsupp_prod.2.2 i).1 |>.sub
      ((hc1.mul hc2b).integrable_of_hasCompactSupport (hsupp_prod.2.2 i).2.1)
  have hsum_int_r : ∀ i ∈ Finset.univ, Integrable (fun v : V =>
      stdGaussianPDFReal v * (fderiv ℝ η v (e i) * fderiv ℝ ψ v (e i))) volume := by
    intro i _
    exact (contDiff_stdGaussianPDFReal.continuous.mul
      (((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hslice_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const))).integrable_of_hasCompactSupport
      (hsupp_prod.2.2 i).2.2
  rw [integral_finsetSum _ hsum_int_l, integral_finsetSum _ hsum_int_r]
  simp_rw [hcoord, Finset.sum_neg_distrib]

/-- Product symmetry of `L_s`: `∫ z, ψ z * L_s φ z ∂μ = - ∫ z, ⟪∇_v ψ z, ∇_v φ z⟫ ∂μ`
when `ψ` is `C¹`, `φ` is `C²`, and at least one has compact support. -/
theorem integral_mul_langevinOUOp_of_compact
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ψ φ : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport ψ ∨ HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => ψ z * langevinOUOp φ z) μ ∧
      Integrable (fun z => ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫) μ ∧
      (∫ z, ψ z * langevinOUOp φ z ∂μ) = -∫ z, ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫ ∂μ := by
  intro μ
  let μ_X := gibbsMeasure volume U hZ
  let κ := stdGaussian V
  have hOU_cont : Continuous (langevinOUOp φ) := by
    refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_)
      ((hφ.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))
    exact (((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hgrad_cont (f : P → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (phaseVelGrad f) := by
    have heq : phaseVelGrad f = fun z : P =>
        (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ V V)) := by
      funext z
      apply ext_inner_right ℝ
      intro w
      rw [inner_phaseVelGrad (hf.differentiable one_ne_zero z) w,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
      rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ V P ℝ).flip (ContinuousLinearMap.inr ℝ V V)).continuous.comp
        (hf.continuous_fderiv one_ne_zero))
  have hsupps : HasCompactSupport (fun z => ψ z * langevinOUOp φ z) ∧
      HasCompactSupport (fun z => ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫) := by
    rcases hsupp with hψ_supp | hφ_supp
    · refine ⟨hψ_supp.mul_right, ?_⟩
      refine HasCompactSupport.of_support_subset_isCompact (hψ_supp.fderiv ℝ) fun z hz => ?_
      by_contra hnot
      have h0 : phaseVelGrad ψ z = 0 := by
        apply ext_inner_right ℝ
        intro w
        rw [inner_phaseVelGrad (hψ.differentiable one_ne_zero z) w,
          image_eq_zero_of_notMem_tsupport hnot, zero_apply, inner_zero_left]
      exact hz (by simp [h0])
    · have hOU_supp : HasCompactSupport (langevinOUOp φ) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
        by_contra hnot
        have hev_d : (fun q => fderiv ℝ φ q) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnot] with q hq
          exact fderiv_of_notMem_tsupport ℝ hq
        have h1 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
        have h2 (i : Fin d) : fderiv ℝ (fun q : P => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) z = 0 := by
          have hs : (fun q : P => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 z] 0 :=
            hev_d.mono fun q hq => by
              change fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ)) = 0
              dsimp only at hq
              rw [hq, Pi.zero_apply, zero_apply]
          exact by rw [hs.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
        exact hz (by simp [langevinOUOp, phaseVelLaplacian, h1, h2])
      refine ⟨hOU_supp.mul_left, ?_⟩
      refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
      by_contra hnot
      have h0 : phaseVelGrad φ z = 0 := by
        apply ext_inner_right ℝ
        intro w
        rw [inner_phaseVelGrad (hφ.differentiable (by norm_num) z) w,
          fderiv_of_notMem_tsupport ℝ hnot, zero_apply, inner_zero_left]
      exact hz (by simp [h0])
  have hi1 : Integrable (fun z => ψ z * langevinOUOp φ z) μ :=
    integrable_gibbs_compact hU hZ (hψ.continuous.mul hOU_cont) hsupps.1
  have hi2 : Integrable (fun z => ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫) μ :=
    integrable_gibbs_compact hU hZ
      ((hgrad_cont ψ hψ).inner (hgrad_cont φ (hφ.of_le (by norm_num)))) hsupps.2
  refine ⟨hi1, hi2, ?_⟩
  change (∫ z, ψ z * langevinOUOp φ z ∂(μ_X.prod κ)) = -∫ z, ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫ ∂(μ_X.prod κ)
  rw [integral_prod _ hi1, integral_prod _ hi2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hsupp_slice : HasCompactSupport (fun v : V => ψ (x, v)) ∨ HasCompactSupport φ := by
    rcases hsupp with hψ_supp | hφ_supp
    · left
      have hemb : Topology.IsClosedEmbedding (fun v : V => (x, v)) :=
        (show Function.LeftInverse Prod.snd (fun v : V => (x, v)) from fun _ => rfl).isClosedEmbedding
          continuous_snd (continuous_const.prodMk continuous_id)
      exact hψ_supp.comp_isClosedEmbedding hemb
    · exact Or.inr hφ_supp
  have hslice := integral_mul_langevinOUOp_slice_of_compact x
    (hψ.comp (contDiff_const.prodMk contDiff_id)) hφ hsupp_slice
  exact hslice.2.2

/-- Product symmetry of `L_s` when `φ` has compact support. -/
theorem integral_mul_langevinOUOp
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ψ φ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => ψ z * langevinOUOp φ z) μ ∧
      Integrable (fun z => ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫) μ ∧
      (∫ z, ψ z * langevinOUOp φ z ∂μ) = -∫ z, ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫ ∂μ :=
  integral_mul_langevinOUOp_of_compact U hU hZ hψ hφ (Or.inr hφ_supp)

/-- Mean-zero property of `L_s` on compact `C²` test functions. -/
theorem integrable_and_integral_langevinOUOp_eq_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (langevinOUOp φ) μ ∧ (∫ z, langevinOUOp φ z ∂μ) = 0 := by
  intro μ
  have h := integral_mul_langevinOUOp U hU hZ (contDiff_const (c := (1 : ℝ))) hφ hφ_supp
  have hgrad0 (z : P) : phaseVelGrad (fun _ : P => (1 : ℝ)) z = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_phaseVelGrad (differentiableAt_const _) w, fderiv_const_apply, zero_apply, inner_zero_left]
  refine ⟨by simpa only [one_mul] using h.1, ?_⟩
  have h0 : (∫ z, (1 : ℝ) * langevinOUOp φ z ∂μ) = 0 := by
    rw [h.2.2]
    simp_rw [hgrad0, inner_zero_left, integral_zero, neg_zero]
  simpa only [one_mul] using h0

/-- **Convex chain identity for `A_0`**: for compact `C²` `φ` and `C²` `F : ℝ → ℝ`,
`∫ A_0 φ * F'(φ) dμ = - γ ∫ F''(φ) ‖∇_v φ‖² dμ`. -/
theorem integral_langevinDensityGen_mul_deriv_comp
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => langevinDensityGen U γ φ z * deriv F (φ z)) μ ∧
      Integrable (fun z => deriv (deriv F) (φ z) * ‖phaseVelGrad φ z‖ ^ 2) μ ∧
      (∫ z, langevinDensityGen U γ φ z * deriv F (φ z) ∂μ) =
        -γ * ∫ z, deriv (deriv F) (φ z) * ‖phaseVelGrad φ z‖ ^ 2 ∂μ := by
  intro μ
  let ψ : P → ℝ := fun z => F (φ z) - F 0
  have hψ_cd : ContDiff ℝ 2 ψ := (hF.comp hφ).sub contDiff_const
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
    by_contra hnot
    have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [ψ, h0])
  obtain ⟨hLa_int, hLa_zero⟩ := integrable_and_integral_langevinTransportOp_eq_zero U hU hZ
    (hψ_cd.of_le (by norm_num)) hψ_supp
  have hLa_eq : langevinTransportOp U ψ =
      fun z => langevinTransportOp U φ z * deriv F (φ z) := by
    funext z
    have hc : HasFDerivAt (fun q => F (φ q) - F 0)
        ((deriv F (φ z)) • fderiv ℝ φ z) z := by
      have hdF : HasDerivAt F (deriv F (φ z)) (φ z) := (hF.differentiable (by norm_num) (φ z)).hasDerivAt
      simpa using (hdF.comp_hasFDerivAt z (hφ.differentiable (by norm_num) z).hasFDerivAt).sub_const (F 0)
    change fderiv ℝ ψ z (z.2, -gradient U z.1) = _
    rw [hc.fderiv, smul_apply, smul_eq_mul]
    change deriv F (φ z) * langevinTransportOp U φ z = _
    ring
  rw [hLa_eq] at hLa_int hLa_zero
  let η : P → ℝ := fun z => deriv F (φ z)
  have hdF_cd : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hη_cd : ContDiff ℝ 1 η := hdF_cd.comp (hφ.of_le (by norm_num))
  obtain ⟨hLs_int, hgrad_int, hLs_eq⟩ := integral_mul_langevinOUOp U hU hZ hη_cd hφ hφ_supp
  have hgrad_η_eq (z : P) : phaseVelGrad η z = deriv (deriv F) (φ z) • phaseVelGrad φ z := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_phaseVelGrad (hη_cd.differentiable one_ne_zero z) w, inner_smul_left, conj_trivial,
      inner_phaseVelGrad (hφ.differentiable (by norm_num) z) w]
    have hdF' : HasDerivAt (deriv F) (deriv (deriv F) (φ z)) (φ z) :=
      (hdF_cd.differentiable one_ne_zero (φ z)).hasDerivAt
    have hc := hdF'.comp_hasFDerivAt z (hφ.differentiable (by norm_num) z).hasFDerivAt
    change fderiv ℝ (deriv F ∘ φ) z ((0 : V), w) = _
    rw [hc.fderiv, smul_apply, smul_eq_mul]
  have hgrad_eq2 : (fun z => ⟪phaseVelGrad η z, phaseVelGrad φ z⟫) =
      fun z => deriv (deriv F) (φ z) * ‖phaseVelGrad φ z‖ ^ 2 := by
    funext z
    rw [hgrad_η_eq z, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  rw [hgrad_eq2] at hgrad_int hLs_eq
  have hgen_eq : (fun z => langevinDensityGen U γ φ z * deriv F (φ z)) =
      fun z => -(langevinTransportOp U φ z * deriv F (φ z)) + γ * (η z * langevinOUOp φ z) := by
    funext z; dsimp only [langevinDensityGen, η]; ring
  have hT1 : Integrable (fun z => -(langevinTransportOp U φ z * deriv F (φ z))) μ := hLa_int.neg
  have hT2 : Integrable (fun z => γ * (η z * langevinOUOp φ z)) μ := hLs_int.const_mul γ
  have hgen_int : Integrable (fun z => langevinDensityGen U γ φ z * deriv F (φ z)) μ := by
    rw [hgen_eq]; exact hT1.add hT2
  refine ⟨hgen_int, hgrad_int, ?_⟩
  rw [hgen_eq, integral_add hT1 hT2, integral_neg, integral_const_mul,
    hLa_zero, neg_zero, zero_add, hLs_eq]
  ring

/-- Quadratic dissipativity identity: `∫ φ * A_0 φ dμ = - γ ∫ ‖∇_v φ‖² dμ`. -/
theorem integral_mul_langevinDensityGen_self
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => φ z * langevinDensityGen U γ φ z) μ ∧
      Integrable (fun z => ‖phaseVelGrad φ z‖ ^ 2) μ ∧
      (∫ z, φ z * langevinDensityGen U γ φ z ∂μ) =
        -γ * ∫ z, ‖phaseVelGrad φ z‖ ^ 2 ∂μ := by
  intro μ
  let F : ℝ → ℝ := fun r => r ^ 2 / 2
  have hF : ContDiff ℝ 2 F := (contDiff_id.pow 2).div_const 2
  have hd1 : ∀ r, deriv F r = r := fun r => by
    have h : HasDerivAt F r r := by
      simpa [F] using ((hasDerivAt_id r).pow 2).div_const 2
    exact h.deriv
  have hd2 : ∀ r, deriv (deriv F) r = 1 := fun r => by
    have hfun : deriv F = id := funext hd1
    rw [hfun]
    exact (hasDerivAt_id r).deriv
  have h := integral_langevinDensityGen_mul_deriv_comp U hU hZ γ hφ hφ_supp hF
  simp_rw [hd1, hd2, one_mul] at h
  refine ⟨?_, h.2.1, ?_⟩
  · simpa only [mul_comm (φ _) _] using h.1
  · simpa only [mul_comm (φ _) _] using h.2.2

/-- Duality between `A_0` and `L_0`: `∫ ψ A_0 φ dμ = ∫ (L_0 ψ) φ dμ` when `ψ` is `C²`,
`φ` is `C²`, and at least one has compact support. -/
theorem integral_mul_langevinDensityGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) {ψ φ : P → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => ψ z * langevinDensityGen U γ φ z) μ ∧
      Integrable (fun z => langevinObservableGen U γ ψ z * φ z) μ ∧
      (∫ z, ψ z * langevinDensityGen U γ φ z ∂μ) =
        ∫ z, langevinObservableGen U γ ψ z * φ z ∂μ := by
  intro μ
  obtain ⟨h1a, h2a, hLa⟩ := integral_mul_langevinTransportOp U hU hZ
    (hφ.of_le (by norm_num)) hφ_supp (hψ.of_le (by norm_num))
  obtain ⟨h1s, _, hLs1⟩ := integral_mul_langevinOUOp_of_compact U hU hZ
    (hψ.of_le (by norm_num)) hφ (Or.inr hφ_supp)
  obtain ⟨h2s_raw, _, hLs2_raw⟩ := integral_mul_langevinOUOp_of_compact U hU hZ
    (hφ.of_le (by norm_num)) hψ (Or.inl hφ_supp)
  have h2s : Integrable (fun z => langevinOUOp ψ z * φ z) μ := by
    simpa only [mul_comm] using h2s_raw
  have hLs2 : (∫ z, langevinOUOp ψ z * φ z ∂μ) = -∫ z, ⟪phaseVelGrad ψ z, phaseVelGrad φ z⟫ ∂μ := by
    simpa only [mul_comm, real_inner_comm] using hLs2_raw
  have hsplit1 : (fun z => ψ z * langevinDensityGen U γ φ z) =
      fun z => -(langevinTransportOp U φ z * ψ z) + γ * (ψ z * langevinOUOp φ z) := by
    funext z; dsimp only [langevinDensityGen]; ring
  have hsplit2 : (fun z => langevinObservableGen U γ ψ z * φ z) =
      fun z => φ z * langevinTransportOp U ψ z + γ * (langevinOUOp ψ z * φ z) := by
    funext z; dsimp only [langevinObservableGen]; ring
  have hA1 : Integrable (fun z => -(langevinTransportOp U φ z * ψ z)) μ := h2a.neg
  have hA2 : Integrable (fun z => γ * (ψ z * langevinOUOp φ z)) μ := h1s.const_mul γ
  have hB2 : Integrable (fun z => γ * (langevinOUOp ψ z * φ z)) μ := h2s.const_mul γ
  have h1 : Integrable (fun z => ψ z * langevinDensityGen U γ φ z) μ := by
    rw [hsplit1]; exact hA1.add hA2
  have h2 : Integrable (fun z => langevinObservableGen U γ ψ z * φ z) μ := by
    rw [hsplit2]; exact h1a.add hB2
  refine ⟨h1, h2, ?_⟩
  rw [hsplit1, hsplit2, integral_add hA1 hA2, integral_neg, integral_const_mul, hLs1,
    integral_add h1a hB2, integral_const_mul, hLs2, hLa]

/-- `L²(μ)` membership and norm bound for `(λ - A_0) φ` on compact `C²` functions,
plus the dissipativity inequality `λ ‖φ‖_{L²} ≤ ‖(λ - A_0) φ‖_{L²}`. -/
theorem memLp_langevinDensityGen_and_dissipative
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    MemLp φ 2 μ ∧
      MemLp (langevinDensityGen U γ φ) 2 μ ∧
      (∫ z, (lam * φ z) ^ 2 ∂μ) ≤ ∫ z, (lam * φ z - langevinDensityGen U γ φ z) ^ 2 ∂μ := by
  intro μ
  have hgrad_cont : Continuous (fun x => -gradient U x) :=
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hU.continuous_fderiv (by simp))).neg
  have hgen_cont : Continuous (langevinDensityGen U γ φ) := by
    refine Continuous.add
      ((hφ.continuous_fderiv (by norm_num)).clm_apply
        (continuous_snd.prodMk (hgrad_cont.comp continuous_fst))).neg
      (continuous_const.mul ((continuous_finsetSum _ fun i _ => ?_).sub
        ((hφ.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))))
    exact (((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hgen_supp : HasCompactSupport (langevinDensityGen U γ φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
    by_contra hnot
    have hev_d : (fun q => fderiv ℝ φ q) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnot] with q hq
      exact fderiv_of_notMem_tsupport ℝ hq
    have h1 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have h2 (i : Fin d) : fderiv ℝ (fun q : P => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) z = 0 := by
      have hs : (fun q : P => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 z] 0 :=
        hev_d.mono fun q hq => by
          change fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ)) = 0
          dsimp only at hq
          rw [hq, Pi.zero_apply, zero_apply]
      exact by rw [hs.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hz (by simp [langevinDensityGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian, h1, h2])
  have hmem_φ : MemLp φ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable).mpr
      (integrable_gibbs_compact hU hZ (hφ.continuous.norm.pow 2)
        (HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => by
          by_contra h; exact hz (by simp [image_eq_zero_of_notMem_tsupport h])))
  have hmem_gen : MemLp (langevinDensityGen U γ φ) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hgen_cont.aestronglyMeasurable).mpr
      (integrable_gibbs_compact hU hZ (hgen_cont.norm.pow 2)
        (HasCompactSupport.of_support_subset_isCompact hgen_supp fun z hz => by
          by_contra h; exact hz (by simp [image_eq_zero_of_notMem_tsupport h])))
  refine ⟨hmem_φ, hmem_gen, ?_⟩
  obtain ⟨hcross_int, hgrad_int, hself⟩ :=
    integral_mul_langevinDensityGen_self U hU hZ γ hφ hφ_supp
  have hφ2_int : Integrable (fun z => (lam * φ z) ^ 2) μ := by
    have hm := hmem_φ.const_mul lam
    simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hgen2_int : Integrable (fun z => (langevinDensityGen U γ φ z) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm hmem_gen.aestronglyMeasurable).mp hmem_gen
  have hcross_mul : Integrable (fun z => (2 * lam) * (φ z * langevinDensityGen U γ φ z)) μ :=
    hcross_int.const_mul (2 * lam)
  have hdiff_int : Integrable (fun z => (lam * φ z) ^ 2 - (2 * lam) * (φ z * langevinDensityGen U γ φ z)) μ :=
    hφ2_int.sub hcross_mul
  have hsplit : (fun z => (lam * φ z - langevinDensityGen U γ φ z) ^ 2) =
      fun z => ((lam * φ z) ^ 2 - (2 * lam) * (φ z * langevinDensityGen U γ φ z)) +
        (langevinDensityGen U γ φ z) ^ 2 := by
    funext z; ring
  rw [hsplit, integral_add hdiff_int hgen2_int, integral_sub hφ2_int hcross_mul,
    integral_const_mul, hself]
  have hgrad_nn : 0 ≤ ∫ z, ‖phaseVelGrad φ z‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  have hgen2_nn : 0 ≤ ∫ z, (langevinDensityGen U γ φ z) ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  have hterm : 0 ≤ (2 * lam) * (γ * ∫ z, ‖phaseVelGrad φ z‖ ^ 2 ∂μ) :=
    mul_nonneg (by positivity) (mul_nonneg hγ hgrad_nn)
  nlinarith

end GeneratorsAndIBP

section SmoothDensityAndCutoffs

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-- Smooth compactly supported functions on `P = ℝ^{2d}` are dense in `L²(μ)`. -/
theorem dense_smooth_compact_in_L2
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (u : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp φ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)),
        ‖hmem.toLp φ - u‖ < ε := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x : V, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density (m := d) U hU).continuous
  have hw_pos : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  let uR : ℕ → P → ℝ := fun R => (closedBall (0 : P) (R : ℝ)).indicator (u : P → ℝ)
  have huR_meas (R : ℕ) : AEStronglyMeasurable (uR R) μ :=
    (Lp.aestronglyMeasurable u).indicator measurableSet_closedBall
  have huR_mem (R : ℕ) : MemLp (uR R) 2 μ :=
    (Lp.memLp u).indicator (measurableSet_closedBall (α := P)).nullMeasurableSet
  have hconv_R : Tendsto (fun R : ℕ => (huR_mem R).toLp (uR R)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto : Tendsto (fun R : ℕ => ∫ z, ‖uR R z - (u : P → ℝ) z‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero (α := P) (G := ℝ) (μ := μ)]
      refine tendsto_integral_of_dominated_convergence (fun z => ‖(u : P → ℝ) z‖ ^ 2)
        (fun R => ((huR_meas R).sub (Lp.aestronglyMeasurable u)).norm.pow 2)
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
        (fun R => Eventually.of_forall fun z => by
          dsimp only [uR]
          change ‖‖(closedBall (0 : P) (R : ℝ)).indicator (u : P → ℝ) z - (u : P → ℝ) z‖ ^ 2‖ ≤ ‖(u : P → ℝ) z‖ ^ 2
          by_cases hz : z ∈ closedBall (0 : P) (R : ℝ)
          · rw [indicator_of_mem hz, sub_self, norm_zero, zero_pow (by decide), norm_zero]
            positivity
          · rw [indicator_of_notMem hz, zero_sub, norm_neg, Real.norm_of_nonneg (sq_nonneg _)])
        (Eventually.of_forall fun z => by
          apply tendsto_const_nhds.congr'
          obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖z‖
          filter_upwards [eventually_ge_atTop R₀] with R hR
          have hz : z ∈ closedBall (0 : P) (R : ℝ) := by
            rw [mem_closedBall_zero_iff]
            exact hR₀.trans (Nat.cast_le.mpr hR)
          change 0 = ‖uR R z - (u : P → ℝ) z‖ ^ 2
          dsimp only [uR]
          rw [indicator_of_mem hz, sub_self, norm_zero, zero_pow (by decide)])
    have hnorm_sq (R : ℕ) :
        ‖(huR_mem R).toLp (uR R) - u‖ = Real.sqrt (∫ z, ‖uR R z - (u : P → ℝ) z‖ ^ 2 ∂μ) := by
      have hsub : (huR_mem R).toLp (uR R) - u = ((huR_mem R).sub (Lp.memLp u)).toLp (fun z => uR R z - u z) := by
        have ht := (huR_mem R).toLp_sub (Lp.memLp u)
        rw [Lp.toLp_coeFn u (Lp.memLp u)] at ht
        exact ht.symm
      rw [hsub, (Real.sqrt_sq (norm_nonneg _)).symm, norm_toLp_sq_eq_integral_norm_sq]
    simp_rw [hnorm_sq]
    simpa only [Real.sqrt_zero] using hsq_tendsto.sqrt
  obtain ⟨R₀, hR_dist⟩ := Metric.tendsto_atTop.mp hconv_R (ε / 2) (half_pos hε)
  have hR_norm : ‖(huR_mem R₀).toLp (uR R₀) - u‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hR_dist R₀ le_rfl
  let K₀ : Set P := closedBall (0 : P) (R₀ : ℝ)
  let K₁ : Set P := closedBall (0 : P) ((R₀ : ℝ) + 1)
  have hc₀ : IsCompact K₀ := isCompact_closedBall 0 _
  have hc₁ : IsCompact K₁ := isCompact_closedBall 0 _
  obtain ⟨zmin, _, hzmin⟩ := hc₀.exists_isMinOn ⟨0, mem_closedBall_self (Nat.cast_nonneg _)⟩ hw_cont.continuousOn
  have hw_min_pos : 0 < w zmin := hw_pos zmin
  obtain ⟨zmax, _, hzmax⟩ := hc₁.exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩ hw_cont.continuousOn
  have hw_max_nn : 0 ≤ w zmax := (hw_pos zmax).le
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw_pos z)).ne')
  have huR₀_vol : MemLp (uR R₀) 2 (volume : Measure P) := by
    refine (memLp_two_iff_integrable_sq_norm ((huR_meas R₀).mono_ac hback)).mpr ?_
    have hμ_sq : Integrable (fun z => w z * ‖uR R₀ z‖ ^ 2) volume := by
      have hi := (memLp_two_iff_integrable_sq_norm (huR_meas R₀)).mp (huR_mem R₀)
      rw [hμeq] at hi
      have hri := (integrable_withDensity_iff_integrable_smul'
        hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
      refine hri.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul]
    refine ((hμ_sq.const_mul (w zmin)⁻¹)).mono'
      (((huR_meas R₀).mono_ac hback).norm.pow 2) (Eventually.of_forall fun z => ?_)
    dsimp only [uR]
    by_cases hz : z ∈ K₀
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      have hle : w zmin ≤ w z := hzmin hz
      have hsq_nn : 0 ≤ ‖(u : P → ℝ) z‖ ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right hle hsq_nn
      calc
        ‖(u : P → ℝ) z‖ ^ 2 = (w zmin)⁻¹ * (w zmin * ‖(u : P → ℝ) z‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw_min_pos.ne', one_mul]
        _ ≤ (w zmin)⁻¹ * (w z * ‖(u : P → ℝ) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hw_min_pos.le)
    · rw [indicator_of_notMem hz, norm_zero, zero_pow (by decide), norm_zero, mul_zero, mul_zero]
  let b : ℕ → ContDiffBump (0 : P) := fun n =>
    ⟨1 / ((n + 2 : ℕ) : ℝ), 1 / ((n + 1 : ℕ) : ℝ), by positivity, by gcongr; omega⟩
  have hb_rOut : Tendsto (fun n : ℕ => (b n).rOut) atTop (𝓝 0) := by
    simpa only [b, one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hconv_vol := tendsto_toLp_two_bump_convolution (X := P) (F := ℝ) hb_rOut huR₀_vol
  let δ : ℝ := (ε / 2) / (Real.sqrt (w zmax) + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hconv_vol δ hδ_pos
  have hn' := hn n le_rfl
  let k : P → ℝ := (b n).normed volume
  let φ : P → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] uR R₀
  have hk_supp : HasCompactSupport k := (b n).hasCompactSupport_normed
  have hk_cd : ContDiff ℝ ∞ k := (b n).contDiff_normed
  have hφ_cd : ContDiff ℝ ∞ φ :=
    hk_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_cd
      (huR₀_vol.locallyIntegrable one_le_two)
  have hφ_supp_sub : ∀ z ∉ K₁, φ z = 0 := by
    intro z hz
    change (∫ y : P, k y * uR R₀ (z - y)) = 0
    have hzero : ∀ y : P, k y * uR R₀ (z - y) = 0 := by
      intro y
      by_cases hy : y ∈ ball (0 : P) 1
      · have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
        have hz_not : z - y ∉ K₀ := by
          intro hmem
          apply hz
          rw [mem_closedBall_zero_iff]
          have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - y) y
          have hzy : ‖z - y‖ ≤ (R₀ : ℝ) := mem_closedBall_zero_iff.mp hmem
          linarith
        dsimp only [uR]
        rw [indicator_of_notMem hz_not, mul_zero]
      · have hk0 : k y = 0 := by
          have hb0 : b n y = 0 := Function.notMem_support.mp fun hm => by
            rw [(b n).support_eq, mem_ball_zero_iff] at hm
            apply hy
            rw [mem_ball_zero_iff]
            have hr : (b n).rOut ≤ 1 := by
              change 1 / ((n + 1 : ℕ) : ℝ) ≤ 1
              exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
            exact hm.trans_le hr
          simp [k, ContDiffBump.normed_def, hb0]
        simp [hk0]
    simp_rw [hzero, integral_zero]
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hc₁ fun z hz => by
      by_contra hnot
      exact hz (hφ_supp_sub z hnot)
  have hmem_φ : MemLp φ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hφ_cd.continuous.aestronglyMeasurable).mpr
      (integrable_gibbs_compact hU hZ (hφ_cd.continuous.norm.pow 2)
        (HasCompactSupport.of_support_subset_isCompact hc₁ fun z hz => by
          by_contra hnot; exact hz (by simp [hφ_supp_sub z hnot])))
  have hdist_μ : ‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ < ε / 2 := by
    have hdiff_mem := hmem_φ.sub (huR_mem R₀)
    have hsub : hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀) = hdiff_mem.toLp (fun z => φ z - uR R₀ z) :=
      (hmem_φ.toLp_sub (huR_mem R₀)).symm
    have hvol_conv := memLp_convolution_two (b n).integrable_normed (b n).nonneg_normed
      (b n).integral_normed huR₀_vol
    have hvol_mem := hvol_conv.sub huR₀_vol
    have hsq_μ : ‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ ^ 2 ≤
        w zmax * ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ ^ 2 := by
      rw [hsub, norm_toLp_sq_eq_integral_norm_sq]
      have hμ_int : Integrable (fun z => ‖φ z - uR R₀ z‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
      rw [integral_gibbs_eq_integral_mul_weight hU hZ hμ_int]
      have hvol_sq : ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ ^ 2 =
          ∫ z, ‖φ z - uR R₀ z‖ ^ 2 ∂volume := by
        have hsubv : hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀) =
            hvol_mem.toLp (fun z => φ z - uR R₀ z) := (hvol_conv.toLp_sub huR₀_vol).symm
        rw [hsubv, norm_toLp_sq_eq_integral_norm_sq]
      rw [hvol_sq, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hw_pos z).le (sq_nonneg _))
        (((memLp_two_iff_integrable_sq_norm hvol_mem.aestronglyMeasurable).mp hvol_mem).const_mul (w zmax))
        (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ K₁
      · exact mul_le_mul_of_nonneg_right (hzmax hz) (sq_nonneg _)
      · have h0 : z ∉ K₀ := fun hmem => hz (mem_closedBall_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hmem).trans (by linarith)))
        dsimp only [uR]
        rw [hφ_supp_sub z hz, indicator_of_notMem h0, sub_self, norm_zero, zero_pow (by decide),
          mul_zero, mul_zero]
    have hvol_lt : ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ < δ := by
      simpa only [dist_eq_norm] using hn'
    have hsqrt_le : ‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ ≤
        Real.sqrt (w zmax) * ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ := by
      calc
        ‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ =
            Real.sqrt (‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (w zmax * ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq_μ
        _ = Real.sqrt (w zmax) * ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ := by
            rw [Real.sqrt_mul hw_max_nn, Real.sqrt_sq (norm_nonneg _)]
    refine hsqrt_le.trans_lt ?_
    have hsqrt_lt : Real.sqrt (w zmax) < Real.sqrt (w zmax) + 1 := by linarith
    calc
      Real.sqrt (w zmax) * ‖hvol_conv.toLp φ - huR₀_vol.toLp (uR R₀)‖ ≤ Real.sqrt (w zmax) * δ :=
        mul_le_mul_of_nonneg_left hvol_lt.le (Real.sqrt_nonneg _)
      _ < (Real.sqrt (w zmax) + 1) * δ := mul_lt_mul_of_pos_right hsqrt_lt hδ_pos
      _ = ε / 2 := by dsimp only [δ]; field_simp
  refine ⟨φ, hφ_cd, hφ_supp, hmem_φ, ?_⟩
  calc
    ‖hmem_φ.toLp φ - u‖ = ‖(hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)) +
        ((huR_mem R₀).toLp (uR R₀) - u)‖ := by congr 1; abel
    _ ≤ ‖hmem_φ.toLp φ - (huR_mem R₀).toLp (uR R₀)‖ + ‖(huR_mem R₀).toLp (uR R₀) - u‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_μ hR_norm
    _ = ε := add_halves ε

private lemma hasFDerivAt_vel_energy_div
    (U : V → ℝ) (c C₀ R : ℝ) (x v : V) :
    HasFDerivAt (fun w : V => (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2) * R⁻¹)
      ((R⁻¹ * (1 / 2 : ℝ) * 2) • innerSL ℝ v) v := by
  have hnorm : HasFDerivAt (fun w : V => (1 / 2 : ℝ) * ‖w‖ ^ 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ v)) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hE_v : HasFDerivAt (fun w : V => U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • innerSL ℝ v)) v :=
    hnorm.const_add (U x + c * ‖x‖ ^ 2 + C₀)
  have hmul := hE_v.mul_const R⁻¹
  convert hmul using 1
  ext u
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma fderiv_radial_energy_cutoff_vel
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (c C₀ R : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (q : P) (w : V) :
    let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
    fderiv ℝ (fun y : P => χ (E y / R)) q ((0 : V), w) =
      (deriv χ (E q / R) * R⁻¹) * ⟪q.2, w⟫ := by
  intro E
  have hE_cd : ContDiff ℝ ∞ E :=
    (((hU.comp contDiff_fst).add (contDiff_const.mul (contDiff_fst.norm_sq (𝕜 := ℝ)))).add
      contDiff_const).add (contDiff_const.mul (contDiff_snd.norm_sq (𝕜 := ℝ)))
  have hcd : ContDiff ℝ ∞ (fun y : P => χ (E y / R)) := hχ.comp (hE_cd.div_const R)
  have hg : HasFDerivAt (fun v : V => E (q.1, v) / R)
      ((R⁻¹ * (1 / 2 : ℝ) * 2) • innerSL ℝ q.2) q.2 := by
    simpa only [E, div_eq_mul_inv] using hasFDerivAt_vel_energy_div U c C₀ R q.1 q.2
  have hcomp := (hχ.differentiable (by simp) (E q / R)).hasDerivAt.comp_hasFDerivAt q.2 hg
  have hpair : HasFDerivAt (fun v : V => (q.1, v)) (ContinuousLinearMap.inr ℝ V V) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hs : HasFDerivAt (fun v : V => χ (E (q.1, v) / R))
      ((fderiv ℝ (fun y : P => χ (E y / R)) (q.1, q.2)).comp (ContinuousLinearMap.inr ℝ V V)) q.2 :=
    ((hcd.differentiable (by simp) (q.1, q.2)).hasFDerivAt).comp q.2 hpair
  have heq := congrArg (fun A : V →L[ℝ] ℝ => A w) (hs.unique hcomp)
  rw [ContinuousLinearMap.comp_apply] at heq
  change (fderiv ℝ (fun y : P => χ (E y / R)) q) ((0 : V), w) = _ at heq
  rw [heq]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma second_fderiv_radial_energy_cutoff_vel
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (c C₀ R : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : P) (i : Fin d) :
    let E : P → ℝ := fun q => U q.1 + c * ‖q.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖q.2‖ ^ 2
    let ψ : P → ℝ := fun q => χ (E q / R)
    fderiv ℝ (fun q : P => fderiv ℝ ψ q ((0 : V), EuclideanSpace.single i (1 : ℝ))) z
      ((0 : V), EuclideanSpace.single i (1 : ℝ)) =
      (deriv χ (E z / R) * R⁻¹) +
        (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * (z.2 i) ^ 2 := by
  intro E ψ
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hdχ_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hE_cd : ContDiff ℝ ∞ E :=
    (((hU.comp contDiff_fst).add (contDiff_const.mul (contDiff_fst.norm_sq (𝕜 := ℝ)))).add
      contDiff_const).add (contDiff_const.mul (contDiff_snd.norm_sq (𝕜 := ℝ)))
  have hfun : (fun q : P => fderiv ℝ ψ q ((0 : V), ei)) =
      fun q : P => (deriv χ (E q / R) * R⁻¹) * q.2 i := by
    funext q; rw [fderiv_radial_energy_cutoff_vel U hU c C₀ R χ hχ q ei, inner_euclidean_single]
  rw [hfun]
  have hg : HasFDerivAt (fun v : V => E (z.1, v) / R)
      ((R⁻¹ * (1 / 2 : ℝ) * 2) • innerSL ℝ z.2) z.2 := by
    simpa only [E, div_eq_mul_inv] using hasFDerivAt_vel_energy_div U c C₀ R z.1 z.2
  have hd1 := ((hdχ_cd.differentiable (by simp) (E z / R)).hasDerivAt.comp_hasFDerivAt z.2 hg).mul_const R⁻¹
  have hd2 : HasFDerivAt (fun v : V => v i) (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) z.2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ).hasFDerivAt
  have h_v_eval := hd1.mul hd2
  have hP_cd : ContDiff ℝ ∞ (fun q : P => (deriv χ (E q / R) * R⁻¹) * q.2 i) :=
    (((hdχ_cd.comp (hE_cd.div_const R)).mul contDiff_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V V)).contDiff)
  have hpair : HasFDerivAt (fun v : V => (z.1, v)) (ContinuousLinearMap.inr ℝ V V) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hcomp_slice : HasFDerivAt (fun v : V => (deriv χ (E (z.1, v) / R) * R⁻¹) * v i)
      ((fderiv ℝ (fun q : P => (deriv χ (E q / R) * R⁻¹) * q.2 i) (z.1, z.2)).comp
        (ContinuousLinearMap.inr ℝ V V)) z.2 :=
    ((hP_cd.differentiable (by simp) (z.1, z.2)).hasFDerivAt).comp z.2 hpair
  have heq := congrArg (fun A : V →L[ℝ] ℝ => A ei) (hcomp_slice.unique h_v_eval)
  rw [ContinuousLinearMap.comp_apply] at heq
  change (fderiv ℝ (fun q : P => (deriv χ (E q / R) * R⁻¹) * q.2 i) z) ((0 : V), ei) = _ at heq
  rw [heq, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    innerSL_apply_apply, inner_euclidean_single]
  have heii : (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) ei = 1 := by simp [ei]
  rw [heii]
  simp only [Function.comp_apply, smul_eq_mul]
  ring

/-- Uniform OU bound for the kinetic energy cutoffs `ψ_R(z) = χ(E z / R)` at all scales `R ≥ 1`. -/
theorem exists_kinetic_energy_cutoffs_with_OU_bound
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ c C₀ C_a C_s : ℝ, ∃ χ : ℝ → ℝ,
      0 ≤ c ∧ 0 ≤ C_a ∧ 0 ≤ C_s ∧ ContDiff ℝ ∞ χ ∧ Antitone χ ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, s ≤ 1 → χ s = 1) ∧ (∀ s, 2 ≤ s → χ s = 0) ∧
      let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      (∀ z, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ E z) ∧
      ∀ R : ℝ, 1 ≤ R →
        HasCompactSupport (fun z => χ (E z / R)) ∧
        ContDiff ℝ ∞ (fun z => χ (E z / R)) ∧
        (∀ z, |langevinTransportOp U (fun y => χ (E y / R)) z| ≤ if R ≤ E z then C_a else 0) ∧
        (∀ z, |langevinOUOp (fun y => χ (E y / R)) z| ≤ if R ≤ E z then C_s else 0) := by
  obtain ⟨c, C₀, C_a, χ, hc, hCa, hχ, hanti, hrange, hχ1, hχ0, hcoercive, hcut⟩ :=
    exists_kinetic_energy_cutoffs_of_hessian_lower_bound U hU hK
  let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hzero1 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0 := by
    intro s hs
    rcases hs with hs1 | hs2
    · have hev : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_lt_nhds hs1] with t ht; exact hχ1 t ht.le
      simp [hev.deriv_eq]
    · have hev : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hs2] with t ht; exact hχ0 t ht.le
      simp [hev.deriv_eq]
  have hzero2 : ∀ s, s < 1 ∨ 2 < s → deriv (deriv χ) s = 0 := by
    intro s hs
    have hev : deriv χ =ᶠ[𝓝 s] 0 := by
      rcases hs with hs1 | hs2
      · filter_upwards [eventually_lt_nhds hs1] with t ht; exact hzero1 t (Or.inl ht)
      · filter_upwards [eventually_gt_nhds hs2] with t ht; exact hzero1 t (Or.inr ht)
    simp [hev.deriv_eq]
  have hsupp_d1 : HasCompactSupport (deriv χ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
    intro s hs
    by_contra hnot
    have hlt_or_gt : s < 1 ∨ 2 < s := by
      by_contra hn; push Not at hn; exact hnot hn
    exact hs (hzero1 s hlt_or_gt)
  have hsupp_d2 : HasCompactSupport (deriv (deriv χ)) := hsupp_d1.deriv
  obtain ⟨M₁, hM₁⟩ := (hχ.continuous_deriv (by simp)).bddAbove_range_of_hasCompactSupport hsupp_d1
  obtain ⟨M₁', hM₁'⟩ := (hχ.continuous_deriv (by simp)).neg.bddAbove_range_of_hasCompactSupport hsupp_d1.neg
  let B₁ := max (max M₁ M₁') 0
  have hB₁_bound (s : ℝ) : |deriv χ s| ≤ B₁ := by
    have h_low : -B₁ ≤ deriv χ s := by
      have hm := hM₁' (Set.mem_range_self s)
      change -deriv χ s ≤ M₁' at hm
      linarith [le_max_right M₁ M₁', le_max_left (max M₁ M₁') 0]
    have h_upp : deriv χ s ≤ B₁ :=
      (hM₁ (Set.mem_range_self s)).trans ((le_max_left M₁ M₁').trans (le_max_left _ _))
    exact abs_le.mpr ⟨h_low, h_upp⟩
  have hdχ_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  obtain ⟨M₂, hM₂⟩ := (hdχ_cd.continuous_deriv (by simp)).bddAbove_range_of_hasCompactSupport hsupp_d2
  obtain ⟨M₂', hM₂'⟩ := (hdχ_cd.continuous_deriv (by simp)).neg.bddAbove_range_of_hasCompactSupport hsupp_d2.neg
  let B₂ := max (max M₂ M₂') 0
  have hB₂_bound (s : ℝ) : |deriv (deriv χ) s| ≤ B₂ := by
    have h_low : -B₂ ≤ deriv (deriv χ) s := by
      have hm := hM₂' (Set.mem_range_self s)
      change -deriv (deriv χ) s ≤ M₂' at hm
      linarith [le_max_right M₂ M₂', le_max_left (max M₂ M₂') 0]
    have h_upp : deriv (deriv χ) s ≤ B₂ :=
      (hM₂ (Set.mem_range_self s)).trans ((le_max_left M₂ M₂').trans (le_max_left _ _))
    exact abs_le.mpr ⟨h_low, h_upp⟩
  let C_s : ℝ := (d : ℝ) * B₁ + 4 * B₂ + 4 * B₁
  refine ⟨c, C₀, C_a, C_s, χ, hc, hCa, by positivity, hχ, hanti, hrange, hχ1, hχ0, hcoercive, ?_⟩
  intro R hR
  have hRpos : 0 < R := by linarith
  obtain ⟨hsupp, hcd, hTa, _⟩ := hcut R hRpos
  refine ⟨hsupp, hcd, hTa, ?_⟩
  intro z
  let ψ : P → ℝ := fun y => χ (E y / R)
  have hsum_vsq : (∑ i : Fin d, (z.2 i) ^ 2) = ‖z.2‖ ^ 2 := by
    have hL2 := PiLp.norm_sq_eq_of_L2 (x := z.2)
    simpa [Real.norm_eq_abs, sq_abs] using hL2.symm
  have hOU_eq : langevinOUOp ψ z =
      (d : ℝ) * (deriv χ (E z / R) * R⁻¹) +
        (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * ‖z.2‖ ^ 2 -
        (deriv χ (E z / R) * R⁻¹) * ‖z.2‖ ^ 2 := by
    have hLap : phaseVelLaplacian ψ z =
        (d : ℝ) * (deriv χ (E z / R) * R⁻¹) +
          (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * ‖z.2‖ ^ 2 := by
      dsimp only [phaseVelLaplacian, ψ]
      have hterm : (∑ i : Fin d,
          fderiv ℝ (fun q : P => fderiv ℝ (fun y : P => χ (E y / R)) q (0, EuclideanSpace.single i (1 : ℝ))) z
            (0, EuclideanSpace.single i (1 : ℝ))) =
          ∑ i : Fin d, ((deriv χ (E z / R) * R⁻¹) +
            (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * (z.2 i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => second_fderiv_radial_energy_cutoff_vel U hU c C₀ R χ hχ z i
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_vsq]
    have hfirst := fderiv_radial_energy_cutoff_vel U hU c C₀ R χ hχ z z.2
    rw [real_inner_self_eq_norm_sq] at hfirst
    change phaseVelLaplacian ψ z - fderiv ℝ ψ z ((0 : V), z.2) = _
    rw [hLap, hfirst]
  rw [hOU_eq]
  by_cases hlow : R ≤ E z
  · rw [ite_eq_left hlow]
    by_cases hupp : E z ≤ 2 * R
    · have hv2 : ‖z.2‖ ^ 2 ≤ 4 * R := by
        have hc_z := hcoercive z
        change 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ E z at hc_z
        nlinarith [sq_nonneg ‖z.1‖]
      have hR1 : (1 : ℝ) ≤ R := hR
      calc
        |(d : ℝ) * (deriv χ (E z / R) * R⁻¹) +
            (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * ‖z.2‖ ^ 2 -
            (deriv χ (E z / R) * R⁻¹) * ‖z.2‖ ^ 2|
          ≤ |(d : ℝ) * (deriv χ (E z / R) * R⁻¹) +
              (deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * ‖z.2‖ ^ 2| +
              |(deriv χ (E z / R) * R⁻¹) * ‖z.2‖ ^ 2| := abs_sub _ _
        _ ≤ |(d : ℝ) * (deriv χ (E z / R) * R⁻¹)| +
              |(deriv (deriv χ) (E z / R) * R⁻¹ ^ 2) * ‖z.2‖ ^ 2| +
              |(deriv χ (E z / R) * R⁻¹) * ‖z.2‖ ^ 2| := by
            gcongr
            exact abs_add_le _ _
        _ = (d : ℝ) * (|deriv χ (E z / R)| / R) +
              (|deriv (deriv χ) (E z / R)| / R ^ 2) * ‖z.2‖ ^ 2 +
              (|deriv χ (E z / R)| / R) * ‖z.2‖ ^ 2 := by
            simp only [abs_mul, abs_inv, abs_pow, Nat.abs_cast, abs_of_pos hRpos,
              abs_of_nonneg (sq_nonneg ‖z.2‖), div_eq_mul_inv, inv_pow]
        _ ≤ (d : ℝ) * (B₁ / 1) + (B₂ / R ^ 2) * (4 * R) + (B₁ / R) * (4 * R) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) (hB₁_bound _) zero_lt_one hR1) (Nat.cast_nonneg d)
            · exact mul_le_mul (div_le_div_of_nonneg_right (hB₂_bound _) (sq_nonneg R)) hv2
                (sq_nonneg _) (by positivity)
            · exact mul_le_mul (div_le_div_of_nonneg_right (hB₁_bound _) hRpos.le) hv2
                (sq_nonneg _) (by positivity)
        _ ≤ (d : ℝ) * B₁ + 4 * B₂ + 4 * B₁ := by
            have hR2 : 4 * (B₂ * R / R ^ 2) ≤ 4 * B₂ := by
              rw [sq, mul_div_mul_right _ _ hRpos.ne']
              exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hR1) (by norm_num)
            have hR3 : (B₁ / R) * (4 * R) = 4 * B₁ := by field_simp
            have hR2' : (B₂ / R ^ 2) * (4 * R) = 4 * (B₂ * R / R ^ 2) := by ring
            rw [div_one, hR3, hR2']
            linarith
    · have hgt : 2 < E z / R := (lt_div_iff₀ hRpos).mpr (lt_of_not_ge hupp)
      rw [hzero1 _ (Or.inr hgt), hzero2 _ (Or.inr hgt)]
      simp only [zero_mul, mul_zero, add_zero, sub_self, abs_zero]
      positivity
  · rw [ite_eq_right hlow]
    have hlt : E z / R < 1 := (div_lt_one hRpos).mpr (lt_of_not_ge hlow)
    rw [hzero1 _ (Or.inl hlt), hzero2 _ (Or.inl hlt)]
    simp

end SmoothDensityAndCutoffs

section EssentialMDissipativity

variable {d : ℕ}

local notation3 "V" => EuclideanSpace ℝ (Fin d)
local notation3 "P" => V × V

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-! ### Part 3A: Phase-space Friedrichs mollifier and first-moment identity -/

/-- Phase-space product Friedrichs mollifier `ρ_ε(x, v) = ρ_ε^d(x) * ρ_ε^d(v)`. -/
noncomputable def phaseMollifier (d : ℕ) (ε : ℝ) (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdMollifier d ε y.1 * stdMollifier d ε y.2

private lemma phaseMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (y : P) :
    0 ≤ phaseMollifier d ε y :=
  mul_nonneg (stdMollifier_nonneg hε y.1) (stdMollifier_nonneg hε y.2)

private lemma phaseMollifier_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (phaseMollifier d ε) :=
  ((stdMollifier_contDiff (d := d) ε).comp contDiff_fst).mul
    ((stdMollifier_contDiff (d := d) ε).comp contDiff_snd)

private lemma phaseMollifier_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {y : P} (hy : ε ≤ ‖y‖) :
    phaseMollifier d ε y = 0 := by
  have hmax : ε ≤ max ‖y.1‖ ‖y.2‖ := by simpa only [Prod.norm_def] using hy
  rcases le_max_iff.mp hmax with h1 | h2
  · simp [phaseMollifier, stdMollifier_eq_zero_of_norm_ge hε h1]
  · simp [phaseMollifier, stdMollifier_eq_zero_of_norm_ge hε h2]

private lemma hasCompactSupport_phaseMollifier {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (phaseMollifier d ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) ε) fun y hy => by
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hy (phaseMollifier_eq_zero_of_norm_ge hε hnot.le)

private lemma integrable_phaseMollifier {ε : ℝ} (hε : 0 < ε) :
    Integrable (phaseMollifier d ε) volume :=
  (phaseMollifier_contDiff ε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_phaseMollifier hε)

private lemma integral_phaseMollifier_eq_one {ε : ℝ} (hε : 0 < ε) :
    (∫ y : P, phaseMollifier d ε y) = 1 := by
  change (∫ y : V × V, stdMollifier d ε y.1 * stdMollifier d ε y.2) = 1
  rw [Measure.volume_eq_prod V V, integral_prod_mul, integral_stdMollifier_eq_one hε, mul_one]

private lemma phaseMollifier_scale {ε : ℝ} (hε : 0 < ε) (u : P) :
    phaseMollifier d ε (ε • u) = ε⁻¹ ^ (2 * d) * phaseMollifier d 1 u := by
  dsimp only [phaseMollifier, Prod.smul_fst, Prod.smul_snd]
  rw [stdMollifier_scale hε u.1, stdMollifier_scale hε u.2, two_mul, pow_add]
  ring

private lemma fderiv_phaseMollifier_apply (ε : ℝ) (y w : P) :
    fderiv ℝ (phaseMollifier d ε) y w =
      fderiv ℝ (stdMollifier d ε) y.1 w.1 * stdMollifier d ε y.2 +
        stdMollifier d ε y.1 * fderiv ℝ (stdMollifier d ε) y.2 w.2 := by
  have h1 : HasFDerivAt (fun q : P => stdMollifier d ε q.1)
      ((fderiv ℝ (stdMollifier d ε) y.1).comp (ContinuousLinearMap.fst ℝ V V)) y :=
    ((stdMollifier_contDiff (d := d) ε).differentiable (by simp) y.1).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt
  have h2 : HasFDerivAt (fun q : P => stdMollifier d ε q.2)
      ((fderiv ℝ (stdMollifier d ε) y.2).comp (ContinuousLinearMap.snd ℝ V V)) y :=
    ((stdMollifier_contDiff (d := d) ε).differentiable (by simp) y.2).hasFDerivAt.comp y
      (ContinuousLinearMap.snd ℝ V V).hasFDerivAt
  have hm := h1.mul h2
  change fderiv ℝ ((fun q : P => stdMollifier d ε q.1) * (fun q : P => stdMollifier d ε q.2)) y w = _
  rw [hm.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change stdMollifier d ε y.1 * fderiv ℝ (stdMollifier d ε) y.2 w.2 +
      stdMollifier d ε y.2 * fderiv ℝ (stdMollifier d ε) y.1 w.1 = _
  ring

private lemma integral_fderiv_stdMollifier_volume_eq_zero {ε : ℝ} (hε : 0 < ε) (w : V) :
    (∫ u : V, fderiv ℝ (stdMollifier d ε) u w) = 0 := by
  have hscale : (∫ u : V, fderiv ℝ (stdMollifier d ε) u w) =
      ε ^ d * ∫ u : V, fderiv ℝ (stdMollifier d ε) (ε • u) w := by
    rw [Measure.integral_comp_smul_of_nonneg (volume : Measure V)
        (fun u => fderiv ℝ (stdMollifier d ε) u w) ε (hR := hε.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hε.ne'), one_mul]
  rw [hscale]
  have hrew : (fun u : V => fderiv ℝ (stdMollifier d ε) (ε • u) w) =
      fun u : V => (ε⁻¹ ^ d * ε⁻¹) * fderiv ℝ (stdMollifier d 1) u w := by
    funext u; exact fderiv_stdMollifier_scale hε u w
  rw [hrew, integral_const_mul, integral_fderiv_stdMollifier_eq_zero w, mul_zero, mul_zero]

private lemma integrable_fderiv_stdMollifier_inner_self :
    Integrable (fun u : V => fderiv ℝ (stdMollifier d 1) u u) volume := by
  let ρ₁ := stdMollifier d 1
  have hcont : Continuous (fun u : V => fderiv ℝ ρ₁ u u) :=
    ((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply continuous_id
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) fun u hu => ?_)
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hu (by simp [ρ₁, fderiv_stdMollifier_eq_zero_of_lt one_pos hnot])

private lemma integral_fderiv_stdMollifier_inner_self :
    (∫ u : V, fderiv ℝ (stdMollifier d 1) u u) = -(d : ℝ) := by
  let ρ₁ := stdMollifier d 1
  let e : Fin d → V := fun i => EuclideanSpace.single i (1 : ℝ)
  have hu_expand (u : V) : u = ∑ i : Fin d, (u i) • e i := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hterm_eq (u : V) : fderiv ℝ ρ₁ u u =
      ∑ i : Fin d, ⟪e i, (fderiv ℝ ρ₁ u (e i)) • u⟫ := by
    conv_lhs => arg 2; rw [hu_expand u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e]
    have hin : ⟪EuclideanSpace.single i (1 : ℝ), u⟫ = u i := by
      rw [real_inner_comm]
      exact inner_euclidean_single u i
    rw [map_smul, smul_eq_mul, real_inner_smul_right, hin, mul_comm]
  have hterm_int (i : Fin d) :
      Integrable (fun u : V => (fderiv ℝ ρ₁ u (e i)) • u) volume := by
    have hcont : Continuous (fun u : V => (fderiv ℝ ρ₁ u (e i)) • u) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).clm_apply
        continuous_const).smul continuous_id
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) fun u hu => ?_)
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hu (by simp [ρ₁, fderiv_stdMollifier_eq_zero_of_lt one_pos hnot])
  have hcomp_int (i : Fin d) :
      Integrable (fun u : V => ⟪e i, (fderiv ℝ ρ₁ u (e i)) • u⟫) volume :=
    (innerSL ℝ (e i)).integrable_comp (hterm_int i)
  have hsum_eq : (∫ u : V, fderiv ℝ ρ₁ u u) =
      ∑ i : Fin d, ∫ u : V, ⟪e i, (fderiv ℝ ρ₁ u (e i)) • u⟫ := by
    simp_rw [hterm_eq]
    exact integral_finsetSum Finset.univ fun i _ => hcomp_int i
  rw [hsum_eq]
  have heach (i : Fin d) : (∫ u : V, ⟪e i, (fderiv ℝ ρ₁ u (e i)) • u⟫) = -1 := by
    change (∫ u : V, (innerSL ℝ (e i)) ((fderiv ℝ ρ₁ u (e i)) • u)) = -1
    rw [(innerSL ℝ (e i)).integral_comp_comm (hterm_int i),
      integral_fderiv_stdMollifier_smul (e i)]
    simp [e, innerSL_apply_apply]
  simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_neg_one]

private lemma measurePreserving_neg_phase :
    MeasurePreserving (fun y : P => -y) (volume : Measure P) (volume : Measure P) := by
  refine ⟨measurable_neg, ?_⟩
  have hmap := Measure.map_addHaar_smul (volume : Measure P) (show (-1 : ℝ) ≠ 0 by norm_num)
  have hpow : |((-1 : ℝ) ^ Module.finrank ℝ P)⁻¹| = 1 := by simp
  simpa only [neg_one_smul, hpow, ENNReal.ofReal_one, one_smul] using hmap

private lemma measurePreserving_sub_left_phase (z : P) :
    MeasurePreserving (fun y : P => z - y) (volume : Measure P) (volume : Measure P) := by
  have hrew : (fun y : P => z - y) = (fun y : P => z + y) ∘ (fun y : P => -y) := by
    funext y; exact sub_eq_add_neg z y
  rw [hrew]
  exact (measurePreserving_add_left (volume : Measure P) z).comp measurePreserving_neg_phase

/-! ### Part 3B: Convolution derivatives and velocity Laplacian -/

private lemma fderiv_lsmul_convolution_apply
    {k f : P → ℝ} (hk_cd : ContDiff ℝ ∞ k) (hk_supp : HasCompactSupport k)
    (hf_loc : LocallyIntegrable f volume) (z w : P) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) z w =
      ∫ y : P, fderiv ℝ k (z - y) w * f y := by
  have hk1 : ContDiff ℝ 1 k := hk_cd.of_le (by simp)
  have hflip : k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f =
      f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip] k :=
    (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)).symm
  rw [hflip]
  have hf_deriv := hk_supp.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hf_loc hk1 z
  rw [hf_deriv.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hf_loc
    (hk_supp.fderiv ℝ) (hk_cd.continuous_fderiv (by simp)) z w]
  rfl

private lemma phaseVelLaplacian_lsmul_convolution
    {k f : P → ℝ} (hk_cd : ContDiff ℝ ∞ k) (hk_supp : HasCompactSupport k)
    (hf_loc : LocallyIntegrable f volume) (z : P) :
    phaseVelLaplacian (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) z =
      ∫ y : P, phaseVelLaplacian k (z - y) * f y := by
  let f_conv := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f
  let e : Fin d → P := fun i => (0, EuclideanSpace.single i (1 : ℝ))
  have hslice_conv (i : Fin d) :
      (fun q : P => fderiv ℝ f_conv q (e i)) =
        (fun y : P => fderiv ℝ k y (e i)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f := by
    funext q
    rw [fderiv_lsmul_convolution_apply hk_cd hk_supp hf_loc q (e i)]
    have hmp := (measurePreserving_sub_left_phase q).integral_comp (MeasurableEquiv.subLeft q).measurableEmbedding
      (fun y => fderiv ℝ k (q - y) (e i) * f y)
    change (∫ y : P, fderiv ℝ k (q - y) (e i) * f y) =
      ∫ y : P, fderiv ℝ k y (e i) * f (q - y)
    simpa only [sub_sub_cancel] using hmp.symm
  have hsecond (i : Fin d) :
      fderiv ℝ (fun q : P => fderiv ℝ f_conv q (e i)) z (e i) =
        ∫ y : P, fderiv ℝ (fun q => fderiv ℝ k q (e i)) (z - y) (e i) * f y := by
    rw [hslice_conv i]
    have hki_cd : ContDiff ℝ ∞ (fun y : P => fderiv ℝ k y (e i)) :=
      ((hk_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
    have hki_supp : HasCompactSupport (fun y : P => fderiv ℝ k y (e i)) := hk_supp.fderiv_apply ℝ (e i)
    exact fderiv_lsmul_convolution_apply hki_cd hki_supp hf_loc z (e i)
  have hsecond_int (i : Fin d) :
      Integrable (fun y : P => fderiv ℝ (fun q => fderiv ℝ k q (e i)) (z - y) (e i) * f y) volume := by
    have hki_cd : ContDiff ℝ ∞ (fun y : P => fderiv ℝ k y (e i)) :=
      ((hk_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
    have hki_supp : HasCompactSupport (fun y : P => fderiv ℝ k y (e i)) := hk_supp.fderiv_apply ℝ (e i)
    have hki2_cd : Continuous (fun y : P => fderiv ℝ (fun q => fderiv ℝ k q (e i)) y (e i)) :=
      (hki_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hki2_supp : HasCompactSupport (fun y : P => fderiv ℝ (fun q => fderiv ℝ k q (e i)) y (e i)) :=
      hki_supp.fderiv_apply ℝ (e i)
    have hex : Integrable (fun y : P => fderiv ℝ (fun q => fderiv ℝ k q (e i)) y (e i) * f (z - y)) volume :=
      hki2_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hki2_cd hf_loc z
    have hmp := (measurePreserving_sub_left_phase z).integrable_comp_emb
      (MeasurableEquiv.subLeft z).measurableEmbedding
      (g := fun y => fderiv ℝ (fun q => fderiv ℝ k q (e i)) (z - y) (e i) * f y)
    rw [← hmp]
    simpa only [Function.comp_def, sub_sub_cancel] using hex
  dsimp only [phaseVelLaplacian]
  have hsum : (∑ i : Fin d, fderiv ℝ (fun q : P => fderiv ℝ f_conv q (e i)) z (e i)) =
      ∑ i : Fin d, ∫ y : P, fderiv ℝ (fun q => fderiv ℝ k q (e i)) (z - y) (e i) * f y :=
    Finset.sum_congr rfl fun i _ => hsecond i
  rw [hsum, ← integral_finsetSum Finset.univ fun i _ => hsecond_int i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [e]
  rw [Finset.sum_mul]

private lemma fderiv_sub_left_apply
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (z y w : P) :
    fderiv ℝ (fun q : P => k (z - q)) y w = -(fderiv ℝ k (z - y) w) := by
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) z y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hc := (hk.differentiable (by simp) (z - y)).hasFDerivAt.comp y hsub
  change fderiv ℝ (k ∘ fun q : P => z - q) y w = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    zero_apply, zero_sub, map_neg]

private lemma phaseVelLaplacian_sub_left
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (z y : P) :
    phaseVelLaplacian (fun q : P => k (z - q)) y = phaseVelLaplacian k (z - y) := by
  let e : Fin d → P := fun i => (0, EuclideanSpace.single i (1 : ℝ))
  dsimp only [phaseVelLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun q : P => fderiv ℝ (fun r => k (z - r)) q (e i)) =
      fun q : P => -(fderiv ℝ k (z - q) (e i)) := by
    funext q; exact fderiv_sub_left_apply hk z q (e i)
  rw [h1]
  have hki_cd : ContDiff ℝ ∞ (fun q : P => fderiv ℝ k q (e i)) :=
    ((hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
  have hdiff : DifferentiableAt ℝ (fun q : P => fderiv ℝ k (z - q) (e i)) y :=
    ((hki_cd.comp (contDiff_const.sub contDiff_id)).differentiable (by simp) y)
  have hneg : fderiv ℝ (fun q : P => -(fderiv ℝ k (z - q) (e i))) y (e i) =
      -(fderiv ℝ (fun q : P => fderiv ℝ k (z - q) (e i)) y (e i)) := by
    change fderiv ℝ (-(fun q : P => fderiv ℝ k (z - q) (e i))) y (e i) = _
    rw [hdiff.hasFDerivAt.neg.fderiv, neg_apply]
  rw [hneg, fderiv_sub_left_apply hki_cd z y (e i), neg_neg]

/-! ### Part 3C: Gibbs weight quotient identities -/

private lemma fderiv_gibbs_phase_density_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (Z : ℝ) (z v : P) :
    let w : P → ℝ := fun q => (Real.exp (-U q.1) / Z) * stdGaussianPDFReal q.2
    fderiv ℝ w z v = -w z * (⟪gradient U z.1, v.1⟫ + ⟪z.2, v.2⟫) := by
  intro w
  let a : V → ℝ := fun x => Real.exp (-U x) * Z⁻¹
  have ha_fderiv := (hU.differentiable (by simp) z.1).hasFDerivAt.neg.exp.mul_const Z⁻¹
  have h1 := ha_fderiv.comp z (ContinuousLinearMap.fst ℝ V V).hasFDerivAt
  have h2 : HasFDerivAt (fun q : P => stdGaussianPDFReal q.2)
      ((fderiv ℝ stdGaussianPDFReal z.2).comp (ContinuousLinearMap.snd ℝ V V)) z :=
    ((contDiff_stdGaussianPDFReal (ι := Fin d)).differentiable (by simp) z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ V V).hasFDerivAt
  have hm := h1.mul h2
  change fderiv ℝ (((fun y : V => Real.exp ((-U) y) * Z⁻¹) ∘ Prod.fst) *
      (fun q : P => stdGaussianPDFReal q.2)) z v = _
  rw [hm.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change a z.1 * fderiv ℝ stdGaussianPDFReal z.2 v.2 +
      stdGaussianPDFReal z.2 * (Z⁻¹ • Real.exp (-U z.1) • -fderiv ℝ U z.1) v.1 = _
  rw [smul_apply, smul_apply, neg_apply, smul_eq_mul, smul_eq_mul, fderiv_stdGaussianPDFReal_apply]
  have hgrad : fderiv ℝ U z.1 v.1 = ⟪gradient U z.1, v.1⟫ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad]
  dsimp only [w, a]
  rw [div_eq_mul_inv]
  ring

private lemma fderiv_inv_gibbs_phase_density_apply
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (z v : P) :
    let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal q.2
    fderiv ℝ (fun q => (w q)⁻¹) z v = (w z)⁻¹ * (⟪gradient U z.1, v.1⟫ + ⟪z.2, v.2⟫) := by
  intro w
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw_pos : 0 < w z := gibbs_phase_density_pos U hZ z
  have hinv := (hasDerivAt_inv hw_pos.ne').comp_hasFDerivAt z (hw_cd.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ w) z v = _
  rw [hinv.fderiv, smul_apply, smul_eq_mul,
    fderiv_gibbs_phase_density_apply U hU _ z v]
  have hne : w z ≠ 0 := hw_pos.ne'
  calc
    -(w z ^ 2)⁻¹ * (-w z * (⟪gradient U z.1, v.1⟫ + ⟪z.2, v.2⟫)) =
        (w z)⁻¹ * ((w z)⁻¹ * w z) * (⟪gradient U z.1, v.1⟫ + ⟪z.2, v.2⟫) := by ring
    _ = (w z)⁻¹ * (⟪gradient U z.1, v.1⟫ + ⟪z.2, v.2⟫) := by
        rw [inv_mul_cancel₀ hne, mul_one]

private lemma langevinTransportOp_inv_gibbs_mul
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (y : P) :
    let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal q.2
    langevinTransportOp U (fun q => (w q)⁻¹ * ψ q) y = (w y)⁻¹ * langevinTransportOp U ψ y := by
  intro w
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw_pos (q : P) : 0 < w q := gibbs_phase_density_pos U hZ q
  have hw_inv_diff : DifferentiableAt ℝ (fun q => (w q)⁻¹) y :=
    ((hasDerivAt_inv (hw_pos y).ne').comp_hasFDerivAt y
      (hw_cd.differentiable (by simp) y).hasFDerivAt).differentiableAt
  have hmul := hw_inv_diff.hasFDerivAt.mul (hψ.differentiable one_ne_zero y).hasFDerivAt
  dsimp only [langevinTransportOp]
  change fderiv ℝ ((fun q => (w q)⁻¹) * ψ) y (y.2, -gradient U y.1) = _
  rw [hmul.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_inv_gibbs_phase_density_apply U hU hZ y (y.2, -gradient U y.1),
    inner_neg_right, real_inner_comm (gradient U y.1) y.2, add_neg_cancel, mul_zero,
    mul_zero, add_zero]

private lemma langevinOUOp_inv_gibbs_mul
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {ψ : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : P) :
    let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal q.2
    langevinOUOp (fun q => (w q)⁻¹ * ψ q) y =
      (w y)⁻¹ * (phaseVelLaplacian ψ y + fderiv ℝ ψ y (0, y.2) + (d : ℝ) * ψ y) := by
  intro w
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw_pos (q : P) : 0 < w q := gibbs_phase_density_pos U hZ q
  have hw_inv_cd : ContDiff ℝ ∞ (fun q => (w q)⁻¹) := hw_cd.inv fun q => (hw_pos q).ne'
  have hφ_cd : ContDiff ℝ 2 (fun q => (w q)⁻¹ * ψ q) :=
    (hw_inv_cd.of_le (by simp)).mul hψ
  let φ : P → ℝ := fun q => (w q)⁻¹ * ψ q
  have hfirst (q : P) (u : V) :
      fderiv ℝ φ q (0, u) = (w q)⁻¹ * (fderiv ℝ ψ q (0, u) + ⟪q.2, u⟫ * ψ q) := by
    have hmul := ((hw_inv_cd.differentiable (by simp) q).hasFDerivAt).mul
      (hψ.differentiable (by norm_num) q).hasFDerivAt
    change fderiv ℝ ((fun r => (w r)⁻¹) * ψ) q ((0 : V), u) = _
    rw [hmul.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_inv_gibbs_phase_density_apply U hU hZ q (0, u), inner_zero_right, zero_add]
    ring
  let e : Fin d → V := fun i => EuclideanSpace.single i (1 : ℝ)
  have hsecond (i : Fin d) :
      fderiv ℝ (fun q => fderiv ℝ φ q (0, e i)) y (0, e i) =
        (w y)⁻¹ * (fderiv ℝ (fun q => fderiv ℝ ψ q (0, e i)) y (0, e i) +
          2 * (y.2 i * fderiv ℝ ψ y (0, e i)) + (1 + (y.2 i) ^ 2) * ψ y) := by
    have hfun : (fun q => fderiv ℝ φ q (0, e i)) =
        fun q => (w q)⁻¹ * (fderiv ℝ ψ q (0, e i) + q.2 i * ψ q) := by
      funext q; rw [hfirst q (e i), inner_euclidean_single]
    rw [hfun]
    have hψi_cd : ContDiff ℝ 1 (fun q => fderiv ℝ ψ q (0, e i)) :=
      ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
    have hqi_fderiv : HasFDerivAt (fun q : P => q.2 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V V)) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt
    have hmul := (hw_inv_cd.differentiable (by simp) y).hasFDerivAt.mul
      ((hψi_cd.differentiable one_ne_zero y).hasFDerivAt.add
        (hqi_fderiv.mul (hψ.differentiable (by norm_num) y).hasFDerivAt))
    change fderiv ℝ ((fun q => (w q)⁻¹) * ((fun q => fderiv ℝ ψ q (0, e i)) + (fun q => q.2 i) * ψ)) y (0, e i) = _
    rw [hmul.fderiv, add_apply, smul_apply, smul_apply, add_apply, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    change (w y)⁻¹ * (fderiv ℝ (fun q => fderiv ℝ ψ q (0, e i)) y (0, e i) +
        (y.2 i * fderiv ℝ ψ y (0, e i) + ψ y * (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) (e i))) +
      (fderiv ℝ ψ y (0, e i) + y.2 i * ψ y) * fderiv ℝ (fun q => (w q)⁻¹) y (0, e i) = _
    rw [fderiv_inv_gibbs_phase_density_apply U hU hZ y (0, e i), inner_zero_right, zero_add,
      inner_euclidean_single]
    have heii : (EuclideanSpace.proj (𝕜 := ℝ) i : V →L[ℝ] ℝ) (e i) = 1 := by simp [e]
    rw [heii]
    ring
  have hsum_v : (∑ i : Fin d, y.2 i * fderiv ℝ ψ y (0, e i)) = fderiv ℝ ψ y (0, y.2) := by
    have hv : y.2 = ∑ i : Fin d, (y.2 i) • e i := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply, mul_comm]
    have hv_eq : ((0 : V), y.2) = ∑ i : Fin d, (y.2 i) • ((0 : V), e i) := by
      rw [Prod.ext_iff]
      refine ⟨by simp [Prod.fst_sum], ?_⟩
      simpa only [Prod.snd_sum, Prod.smul_snd] using hv
    conv_rhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hsum_vsq : (∑ i : Fin d, (y.2 i) ^ 2) = ‖y.2‖ ^ 2 := by
    have hL2 := PiLp.norm_sq_eq_of_L2 (x := y.2)
    simpa [Real.norm_eq_abs, sq_abs] using hL2.symm
  have hLap_eq : phaseVelLaplacian φ y =
      (w y)⁻¹ * (phaseVelLaplacian ψ y + 2 * fderiv ℝ ψ y (0, y.2) + ((d : ℝ) + ‖y.2‖ ^ 2) * ψ y) := by
    dsimp only [phaseVelLaplacian]
    have hterm := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset (Fin d))) fun i _ => hsecond i
    rw [hterm, ← Finset.mul_sum]
    congr 1
    have hs : (∑ i : Fin d, (fderiv ℝ (fun q => fderiv ℝ ψ q (0, e i)) y (0, e i) +
        2 * (y.2 i * fderiv ℝ ψ y (0, e i)) + (1 + (y.2 i) ^ 2) * ψ y)) =
        phaseVelLaplacian ψ y + 2 * fderiv ℝ ψ y (0, y.2) + ((d : ℝ) + ‖y.2‖ ^ 2) * ψ y := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_v, hsum_vsq]
      change phaseVelLaplacian ψ y + 2 * fderiv ℝ ψ y (0, y.2) + ((d : ℝ) * ψ y + ‖y.2‖ ^ 2 * ψ y) = _
      ring
    exact hs
  have hfirst_y := hfirst y y.2
  rw [real_inner_self_eq_norm_sq] at hfirst_y
  dsimp only [langevinOUOp, φ]
  rw [hLap_eq, hfirst_y]
  ring

private lemma gibbs_weight_mul_sub_langevinDensityGen_inv
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) {ψ : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : P) :
    let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal q.2
    let φ : P → ℝ := fun q => (w q)⁻¹ * ψ q
    w y * (lam * φ y - langevinDensityGen U γ φ y) =
      lam * ψ y + langevinTransportOp U ψ y -
        γ * (phaseVelLaplacian ψ y + fderiv ℝ ψ y (0, y.2) + (d : ℝ) * ψ y) := by
  intro w φ
  have hw_pos : 0 < w y := gibbs_phase_density_pos U hZ y
  dsimp only [langevinDensityGen, φ]
  rw [langevinTransportOp_inv_gibbs_mul U hU hZ (hψ.of_le (by norm_num)) y,
    langevinOUOp_inv_gibbs_mul U hU hZ hψ y]
  have hcancel : ∀ r : ℝ, w y * ((w y)⁻¹ * r) = r := fun r => by
    rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
  calc
    w y * (lam * ((w y)⁻¹ * ψ y) - (-((w y)⁻¹ * langevinTransportOp U ψ y) +
        γ * ((w y)⁻¹ * (phaseVelLaplacian ψ y + fderiv ℝ ψ y (0, y.2) + (d : ℝ) * ψ y))))
      = lam * (w y * ((w y)⁻¹ * ψ y)) + (w y * ((w y)⁻¹ * langevinTransportOp U ψ y)) -
          γ * (w y * ((w y)⁻¹ * (phaseVelLaplacian ψ y + fderiv ℝ ψ y (0, y.2) + (d : ℝ) * ψ y))) := by
        ring
    _ = lam * ψ y + langevinTransportOp U ψ y -
          γ * (phaseVelLaplacian ψ y + fderiv ℝ ψ y (0, y.2) + (d : ℝ) * ψ y) := by
        rw [hcancel, hcancel, hcancel]

/-! ### Part 3D: Pointwise mollified PDE and commutator L² convergence -/

private lemma memLp_indicator_closedBall_volume_of_memLp_gibbs
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {u : P → ℝ} (hu : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) (r : ℝ) :
    MemLp ((closedBall (0 : P) r).indicator u) 2 volume := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let w : P → ℝ := fun z => (Real.exp (-U z.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal z.2
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density (m := d) U hU).continuous
  have hw_pos : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw_pos z)).ne')
  let K : Set P := closedBall (0 : P) r
  let h : P → ℝ := K.indicator u
  by_cases hr : 0 ≤ r
  · have hcK : IsCompact K := isCompact_closedBall 0 r
    obtain ⟨zmin, _, hzmin⟩ := hcK.exists_isMinOn ⟨0, mem_closedBall_self hr⟩ hw_cont.continuousOn
    have hw_min_pos : 0 < w zmin := hw_pos zmin
    have hh_meas : AEStronglyMeasurable h (volume : Measure P) :=
      ((hu.aestronglyMeasurable.indicator measurableSet_closedBall).mono_ac hback)
    have hμ_sq : Integrable (fun z => w z * ‖h z‖ ^ 2) volume := by
      have hh_mem_μ : MemLp h 2 μ := hu.indicator measurableSet_closedBall.nullMeasurableSet
      have hi := (memLp_two_iff_integrable_sq_norm hh_mem_μ.aestronglyMeasurable).mp hh_mem_μ
      rw [hμeq] at hi
      have hri := (integrable_withDensity_iff_integrable_smul'
        hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
      refine hri.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul]
    refine (memLp_two_iff_integrable_sq_norm hh_meas).mpr ?_
    refine (hμ_sq.const_mul (w zmin)⁻¹).mono' (hh_meas.norm.pow 2) (Eventually.of_forall fun z => ?_)
    dsimp only [h, K]
    by_cases hz : z ∈ closedBall (0 : P) r
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      have hle : w zmin ≤ w z := hzmin hz
      have hsq_nn : 0 ≤ ‖u z‖ ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right hle hsq_nn
      calc
        ‖u z‖ ^ 2 = (w zmin)⁻¹ * (w zmin * ‖u z‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw_min_pos.ne', one_mul]
        _ ≤ (w zmin)⁻¹ * (w z * ‖u z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hw_min_pos.le)
    · rw [indicator_of_notMem hz, norm_zero, zero_pow (by decide), norm_zero, mul_zero, mul_zero]
  · have hK_empty : closedBall (0 : P) r = ∅ := closedBall_eq_empty.mpr (lt_of_not_ge hr)
    change MemLp ((closedBall (0 : P) r).indicator u) 2 volume
    rw [hK_empty, Set.indicator_empty]
    exact MemLp.zero

private lemma integrable_indicator_closedBall_of_memLp_gibbs
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {u : P → ℝ} (hu : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) (r : ℝ) :
    Integrable ((closedBall (0 : P) r).indicator u) volume := by
  by_cases hr : 0 ≤ r
  · have hmem := memLp_indicator_closedBall_volume_of_memLp_gibbs U hU hZ hu r
    have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hconst : Integrable ((closedBall (0 : P) r).indicator (fun _ : P => (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := MeasureTheory.measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine (hconst.add hsq).mono' hmem.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    change ‖(closedBall (0 : P) r).indicator u z‖ ≤
      (closedBall (0 : P) r).indicator (fun _ => (1 : ℝ)) z + ‖(closedBall (0 : P) r).indicator u z‖ ^ 2
    by_cases hz : z ∈ closedBall (0 : P) r
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      nlinarith [sq_nonneg (‖u z‖ - 1)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero, zero_pow (by decide), add_zero]
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr), Set.indicator_empty]
    exact integrable_zero _ _ _

private lemma locallyIntegrable_volume_of_memLp_gibbs
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {u : P → ℝ} (hu : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    LocallyIntegrable u volume := by
  intro x
  refine ⟨closedBall (0 : P) (‖x‖ + 1),
    closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith), ?_⟩
  exact (integrable_indicator_iff (measurableSet_closedBall (α := P))).mp
    (integrable_indicator_closedBall_of_memLp_gibbs U hU hZ hu (‖x‖ + 1))

private lemma integrable_mul_of_hasCompactSupport_continuous
    {k f : P → ℝ} (hk_cont : Continuous k) (hk_supp : HasCompactSupport k)
    (hf_loc : LocallyIntegrable f volume) :
    Integrable (fun y : P => k y * f y) volume := by
  obtain ⟨r, hr⟩ := hk_supp.isCompact.isBounded.subset_closedBall (0 : P)
  have hint_f : IntegrableOn f (closedBall (0 : P) r) volume :=
    hf_loc.integrableOn_isCompact (isCompact_closedBall 0 r)
  have hint_kf : IntegrableOn (fun y => k y * f y) (closedBall (0 : P) r) volume :=
    hint_f.continuousOn_mul hk_cont.continuousOn (isCompact_closedBall 0 r)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint_kf
  intro y hy
  exact hr (subset_tsupport k (left_ne_zero_of_mul hy))

private lemma integrable_comp_smul_phase
    {F : P → ℝ} (hF : Integrable F volume) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun y : P => F (ε • y)) volume := by
  have hmap := Measure.map_addHaar_smul (volume : Measure P) hε
  have hsmul : Integrable F ((volume : Measure P).map (fun x => ε • x)) := by
    rw [hmap]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hsmul.aestronglyMeasurable (measurable_const_smul ε).aemeasurable).mp hsmul

private noncomputable def mollifierR1 (ε : ℝ) (u : P → ℝ) (z : P) : ℝ :=
  ∫ y : P, (fderiv ℝ (stdMollifier d 1) y.1 y.2 * stdMollifier d 1 y.2) * (u (z - ε • y) - u z)

private noncomputable def mollifierR2 (U : V → ℝ) (ε : ℝ) (u : P → ℝ) (z : P) : ℝ :=
  -∫ y : P,
    (stdMollifier d 1 y.1 *
        fderiv ℝ (stdMollifier d 1) y.2 (ε⁻¹ • (gradient U z.1 - gradient U (z.1 - ε • y.1)))) *
      (u (z - ε • y) - u z)

private noncomputable def mollifierR3 (γ ε : ℝ) (u : P → ℝ) (z : P) : ℝ :=
  -γ * ∫ y : P,
    (stdMollifier d 1 y.1 * ((d : ℝ) * stdMollifier d 1 y.2 + fderiv ℝ (stdMollifier d 1) y.2 y.2)) *
      (u (z - ε • y) - u z)

private lemma hasCompactSupport_sub_left_phaseMollifier {ε : ℝ} (hε : 0 < ε) (z : P) :
    HasCompactSupport (fun y : P => phaseMollifier d ε (z - y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun y hy => ?_
  by_contra hnot
  rw [mem_closedBall_iff_norm, not_le] at hnot
  have hzero : phaseMollifier d ε (z - y) = 0 :=
    phaseMollifier_eq_zero_of_norm_ge hε (by rw [norm_sub_rev]; exact hnot.le)
  exact hy hzero

private lemma mollified_pde_eq_zero
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) {u : P → ℝ} (hu_mem : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (horth : ∀ (φ : P → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, (lam * φ y - langevinDensityGen U γ φ y) * u y
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 0)
    {ε : ℝ} (hε : 0 < ε) (z : P) :
    let fε : P → ℝ := phaseMollifier d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
    lam * fε z - langevinObservableGen U γ fε z +
      (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) = 0 := by
  intro fε
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x, Real.exp (-U x)) * stdGaussianPDFReal q.2
  have hμeq : μ = volume.withDensity (fun q => ENNReal.ofReal (w q)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density U hU
  have hw_pos (q : P) : 0 < w q := gibbs_phase_density_pos U hZ q
  have hw_inv_cd : ContDiff ℝ ∞ (fun q => (w q)⁻¹) := hw_cd.inv fun q => (hw_pos q).ne'
  have hf_loc : LocallyIntegrable u volume := locallyIntegrable_volume_of_memLp_gibbs U hU hZ hu_mem
  let ρ_ε : P → ℝ := phaseMollifier d ε
  let ρ₁ : V → ℝ := stdMollifier d 1
  have hρε_cd : ContDiff ℝ ∞ ρ_ε := phaseMollifier_contDiff ε
  have hρε_supp : HasCompactSupport ρ_ε := hasCompactSupport_phaseMollifier hε
  let ψ : P → ℝ := fun y => ρ_ε (z - y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hρε_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : HasCompactSupport ψ := hasCompactSupport_sub_left_phaseMollifier hε z
  let φ : P → ℝ := fun y => (w y)⁻¹ * ψ y
  have hφ_cd : ContDiff ℝ ∞ φ := hw_inv_cd.mul hψ_cd
  have hφ_supp : HasCompactSupport φ := hψ_supp.mul_left
  have htest := horth φ hφ_cd hφ_supp
  have hμ_to_vol :
      (∫ y, (lam * φ y - langevinDensityGen U γ φ y) * u y ∂μ) =
        ∫ y, w y * (lam * φ y - langevinDensityGen U γ φ y) * u y ∂volume := by
    rw [hμeq, integral_withDensity_eq_integral_toReal_smul hw_cd.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (hw_pos y).le, smul_eq_mul]
    ring
  rw [hμ_to_vol] at htest
  have hweight (y : P) : w y * (lam * φ y - langevinDensityGen U γ φ y) * u y =
      (lam * ψ y) * u y + (langevinTransportOp U ψ y * u y) -
        γ * (phaseVelLaplacian ψ y * u y + fderiv ℝ ψ y (0, y.2) * u y + (d : ℝ) * (ψ y * u y)) := by
    rw [gibbs_weight_mul_sub_langevinDensityGen_inv U hU hZ γ lam (hψ_cd.of_le (by simp)) y]
    ring
  have htest_split : (∫ y, ((lam * ψ y) * u y + langevinTransportOp U ψ y * u y -
      γ * (phaseVelLaplacian ψ y * u y + fderiv ℝ ψ y (0, y.2) * u y + (d : ℝ) * (ψ y * u y)))) = 0 := by
    simpa only [← hweight] using htest
  have hgrad_cont : Continuous (fun x => -gradient U x) :=
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))).neg
  have hLaψ_cont : Continuous (langevinTransportOp U ψ) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply (continuous_snd.prodMk (hgrad_cont.comp continuous_fst))
  have hLaψ_supp : HasCompactSupport (langevinTransportOp U ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
    by_contra hnot
    exact hy (by change fderiv ℝ ψ y (y.2, -gradient U y.1) = 0; rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply])
  let e : Fin d → P := fun i => (0, EuclideanSpace.single i (1 : ℝ))
  have hLapψ_cont : Continuous (phaseVelLaplacian ψ) :=
    continuous_finsetSum _ fun i _ =>
      (((hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
        (by simp)).clm_apply continuous_const
  have hLapψ_supp : HasCompactSupport (phaseVelLaplacian ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
    by_contra hnot
    have hev_d : (fun q => fderiv ℝ ψ q) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport ψ)).mem_nhds hnot] with q hq
      exact fderiv_of_notMem_tsupport ℝ hq
    have h2 (i : Fin d) : fderiv ℝ (fun q => fderiv ℝ ψ q (e i)) y = 0 := by
      have hs : (fun q => fderiv ℝ ψ q (e i)) =ᶠ[𝓝 y] 0 :=
        hev_d.mono fun q hq => by
          change fderiv ℝ ψ q (e i) = 0
          dsimp only at hq
          rw [hq, Pi.zero_apply, zero_apply]
      exact by rw [hs.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hy (by simp [phaseVelLaplacian, e, h2])
  have hvy_cont : Continuous (fun y : P => fderiv ℝ ψ y (0, y.2)) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk continuous_snd)
  have hvy_supp : HasCompactSupport (fun y : P => fderiv ℝ ψ y (0, y.2)) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
    by_contra hnot
    exact hy (by change fderiv ℝ ψ y (0, y.2) = 0; rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply])
  have hi_lam : Integrable (fun y => (lam * ψ y) * u y) volume :=
    integrable_mul_of_hasCompactSupport_continuous (continuous_const.mul hψ_cd.continuous)
      (HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy =>
        subset_tsupport ψ (right_ne_zero_of_mul hy)) hf_loc
  have hi_La : Integrable (fun y => langevinTransportOp U ψ y * u y) volume :=
    integrable_mul_of_hasCompactSupport_continuous hLaψ_cont hLaψ_supp hf_loc
  have hi_Lap : Integrable (fun y => phaseVelLaplacian ψ y * u y) volume :=
    integrable_mul_of_hasCompactSupport_continuous hLapψ_cont hLapψ_supp hf_loc
  have hi_vy : Integrable (fun y => fderiv ℝ ψ y (0, y.2) * u y) volume :=
    integrable_mul_of_hasCompactSupport_continuous hvy_cont hvy_supp hf_loc
  have hi_dψ : Integrable (fun y => (d : ℝ) * (ψ y * u y)) volume :=
    (integrable_mul_of_hasCompactSupport_continuous hψ_cd.continuous hψ_supp hf_loc).const_mul (d : ℝ)
  have hi_lam_La : Integrable (fun y => (lam * ψ y) * u y + langevinTransportOp U ψ y * u y) volume :=
    hi_lam.add hi_La
  have hi_s12 : Integrable (fun y => phaseVelLaplacian ψ y * u y + fderiv ℝ ψ y (0, y.2) * u y) volume :=
    hi_Lap.add hi_vy
  have hi_s123 : Integrable (fun y => phaseVelLaplacian ψ y * u y + fderiv ℝ ψ y (0, y.2) * u y + (d : ℝ) * (ψ y * u y)) volume :=
    hi_s12.add hi_dψ
  have hi_s : Integrable (fun y => γ * (phaseVelLaplacian ψ y * u y + fderiv ℝ ψ y (0, y.2) * u y + (d : ℝ) * (ψ y * u y))) volume :=
    hi_s123.const_mul γ
  rw [integral_sub hi_lam_La hi_s, integral_add hi_lam hi_La, integral_const_mul,
    integral_add hi_s12 hi_dψ, integral_add hi_Lap hi_vy] at htest_split
  have h1_val : (∫ y, (lam * ψ y) * u y) = lam * fε z := by
    have hrew : (fun y => (lam * ψ y) * u y) = fun y => lam * (ρ_ε (z - y) * u y) := by
      funext y; dsimp only [ψ]; ring
    rw [hrew, integral_const_mul]
    congr 1
    have hmp := (measurePreserving_sub_left_phase z).integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding
      (fun y => ρ_ε y * u (z - y))
    change (∫ y, ρ_ε (z - y) * u y) = ∫ y, ρ_ε y * u (z - y)
    simpa only [sub_sub_cancel] using hmp
  have hLap_val : (∫ y, phaseVelLaplacian ψ y * u y) = phaseVelLaplacian fε z := by
    have hrew : (fun y => phaseVelLaplacian ψ y * u y) = fun y => phaseVelLaplacian ρ_ε (z - y) * u y := by
      funext y; exact congrArg (· * u y) (phaseVelLaplacian_sub_left hρε_cd z y)
    rw [hrew]
    exact (phaseVelLaplacian_lsmul_convolution hρε_cd hρε_supp hf_loc z).symm
  have hLa_rew (y : P) : langevinTransportOp U ψ y * u y =
      -(fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) * u y) +
        fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y -
        fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y := by
    have hL : langevinTransportOp U ψ y = -(fderiv ℝ ρ_ε (z - y) (y.2, -gradient U y.1)) :=
      fderiv_sub_left_apply hρε_cd z y (y.2, -gradient U y.1)
    have hlin : fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) - fderiv ℝ ρ_ε (z - y) (y.2, -gradient U y.1) =
        fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) - fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) := by
      rw [← map_sub, ← map_sub]
      congr 1
      ext
      · simp
      · simp [sub_eq_add_neg, add_comm]
    rw [hL]
    linarith [congrArg (· * u y) hlin]
  have hR1_sub_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y) volume := by
    have hc : Continuous (fun y => fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0)) :=
      (hρε_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id) |>.clm_apply
        ((continuous_const.sub continuous_snd).prodMk continuous_const)
    have hs : HasCompactSupport (fun y => fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
      by_contra hnot
      have hd : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hsub : fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) = -(fderiv ℝ ψ y (z.2 - y.2, 0)) := by
        rw [fderiv_sub_left_apply hρε_cd z y]; ring
      exact hy (by simp [hsub, hd])
    exact integrable_mul_of_hasCompactSupport_continuous hc hs hf_loc
  have hR2_sub_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y) volume := by
    have hgradU_cont : Continuous (gradient U) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
    have hc : Continuous (fun y => fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1)) :=
      (hρε_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id) |>.clm_apply
        (continuous_const.prodMk (continuous_const.sub (hgradU_cont.comp continuous_fst)))
    have hs : HasCompactSupport (fun y => fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
      by_contra hnot
      have hd : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hsub : fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) =
          -(fderiv ℝ ψ y (0, gradient U z.1 - gradient U y.1)) := by
        rw [fderiv_sub_left_apply hρε_cd z y]; ring
      exact hy (by simp [hsub, hd])
    exact integrable_mul_of_hasCompactSupport_continuous hc hs hf_loc
  have hfderiv_La_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) * u y) volume := by
    have hc : Continuous (fun y => fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1)) :=
      ((hρε_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
    have hs : HasCompactSupport (fun y => fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
      by_contra hnot
      have hd : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hsub : fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) =
          -(fderiv ℝ ψ y (z.2, -gradient U z.1)) := by
        rw [fderiv_sub_left_apply hρε_cd z y]; ring
      exact hy (by simp [hsub, hd])
    exact integrable_mul_of_hasCompactSupport_continuous hc hs hf_loc
  have hLa_split : (∫ y, langevinTransportOp U ψ y * u y) =
      -langevinTransportOp U fε z + (∫ y, fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y) -
        (∫ y, fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y) := by
    have hsum_eq : (fun y => langevinTransportOp U ψ y * u y) = fun y =>
        -(fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) * u y) +
          fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y -
          fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y := funext hLa_rew
    rw [hsum_eq,
      integral_sub (f := fun y => -(fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) * u y) +
          fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y)
        (hfderiv_La_int.neg.add hR1_sub_int) hR2_sub_int,
      integral_add (f := fun y => -(fderiv ℝ ρ_ε (z - y) (z.2, -gradient U z.1) * u y))
        hfderiv_La_int.neg hR1_sub_int,
      integral_neg,
      ← fderiv_lsmul_convolution_apply hρε_cd hρε_supp hf_loc z (z.2, -gradient U z.1)]
    rfl
  have hfderiv_vz_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) volume := by
    have hc : Continuous (fun y => fderiv ℝ ρ_ε (z - y) (0, z.2)) :=
      ((hρε_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
    have hs : HasCompactSupport (fun y => fderiv ℝ ρ_ε (z - y) (0, z.2)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => ?_
      by_contra hnot
      have hd : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hsub : fderiv ℝ ρ_ε (z - y) (0, z.2) = -(fderiv ℝ ψ y (0, z.2)) := by
        rw [fderiv_sub_left_apply hρε_cd z y]; ring
      exact hy (by simp [hsub, hd])
    exact integrable_mul_of_hasCompactSupport_continuous hc hs hf_loc
  have hvy_rew : (∫ y, fderiv ℝ ψ y (0, y.2) * u y) =
      -(∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) +
        (∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) := by
    have hpt (y : P) : fderiv ℝ ψ y (0, y.2) * u y =
        -(fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y := by
      have hL := fderiv_sub_left_apply hρε_cd z y (0, y.2)
      have hlin : fderiv ℝ ρ_ε (z - y) (0, z.2) - fderiv ℝ ρ_ε (z - y) (0, y.2) =
          fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) := by
        rw [← map_sub]
        congr 1
        ext <;> simp
      rw [hL]
      linarith [congrArg (· * u y) hlin]
    have hR3_sub_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) volume := by
      have hadd := hi_vy.add hfderiv_vz_int
      refine hadd.congr (Eventually.of_forall fun y => ?_)
      dsimp only [Pi.add_apply]
      linarith [hpt y]
    have hsum_eq : (fun y => fderiv ℝ ψ y (0, y.2) * u y) = fun y =>
        -(fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y := funext hpt
    rw [hsum_eq,
      integral_add (f := fun y => -(fderiv ℝ ρ_ε (z - y) (0, z.2) * u y))
        hfderiv_vz_int.neg hR3_sub_int,
      integral_neg]
  -- Scale-change `y ↦ z - ε • y` and subtract mean-zero `u z` constants in each remainder term
  have hscale_R1 : (∫ y, fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y) = mollifierR1 (d := d) ε u z := by
    have hmp := (measurePreserving_sub_left_phase z).integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding
      (fun y => fderiv ℝ ρ_ε y (y.2, 0) * u (z - y))
    have h1 : (∫ y, fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y) =
        ∫ y, fderiv ℝ ρ_ε y (y.2, 0) * u (z - y) :=
      (integral_congr_ae (Eventually.of_forall fun y => by
        rw [← sub_sub_cancel z y]
        simp only [Prod.snd_sub, sub_sub_cancel])).trans hmp
    have h2 : (∫ y, fderiv ℝ ρ_ε y (y.2, 0) * u (z - y)) =
        ε ^ (2 * d) * ∫ y, fderiv ℝ ρ_ε (ε • y) (ε • y.2, 0) * u (z - ε • y) := by
      have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure P)
        (fun y => fderiv ℝ ρ_ε y (y.2, 0) * u (z - y)) ε (hR := hε.le)
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, ← two_mul, smul_eq_mul] at hsm
      have hsm' : ∫ y, fderiv ℝ ρ_ε (ε • y) (ε • y.2, 0) * u (z - ε • y) =
          (ε ^ (2 * d))⁻¹ * ∫ y, fderiv ℝ ρ_ε y (y.2, 0) * u (z - y) := hsm
      rw [hsm', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * d) hε.ne'), one_mul]
    have h3 : (fun y : P => ε ^ (2 * d) * (fderiv ℝ ρ_ε (ε • y) (ε • y.2, 0) * u (z - ε • y))) =
        fun y : P => (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * u (z - ε • y) := by
      funext y
      rw [fderiv_phaseMollifier_apply ε (ε • y) (ε • y.2, 0), Prod.smul_fst, Prod.smul_snd]
      simp only [map_zero, mul_zero, add_zero, fderiv_stdMollifier_scale hε, stdMollifier_scale hε,
        map_smul, smul_eq_mul]
      have hpow : ε ^ (2 * d) * (ε⁻¹ ^ d * ε⁻¹ * (ε * fderiv ℝ ρ₁ y.1 y.2) * (ε⁻¹ ^ d * ρ₁ y.2)) =
          fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2 := by
        rw [two_mul, pow_add, inv_pow]
        field_simp [hε.ne']
      calc
        ε ^ (2 * d) * (ε⁻¹ ^ d * ε⁻¹ * (ε * (fderiv ℝ ρ₁ y.1) y.2) * (ε⁻¹ ^ d * ρ₁ y.2) * u (z - ε • y))
          = (ε ^ (2 * d) * (ε⁻¹ ^ d * ε⁻¹ * (ε * (fderiv ℝ ρ₁ y.1) y.2) * (ε⁻¹ ^ d * ρ₁ y.2))) *
              u (z - ε • y) := by ring
        _ = (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * u (z - ε • y) := by rw [hpow]
    have hk_cont : Continuous (fun y : P => fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) :=
      (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).comp continuous_fst |>.clm_apply
        continuous_snd).mul ((stdMollifier_contDiff (d := d) 1).continuous.comp continuous_snd)
    have hk_supp : HasCompactSupport (fun y : P => fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) fun y hy => by
        by_contra hnot
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hnot
        rcases hnot with h1n | h2n
        · simp [ρ₁, fderiv_stdMollifier_eq_zero_of_lt one_pos h1n] at hy
        · simp [ρ₁, stdMollifier_eq_zero_of_norm_ge one_pos h2n.le] at hy
    have hk_int : Integrable (fun y : P => fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) volume :=
      hk_cont.integrable_of_hasCompactSupport hk_supp
    have hk_zero : (∫ y : P, fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) = 0 := by
      rw [Measure.volume_eq_prod V V, integral_prod_symm _ (by simpa only [← Measure.volume_eq_prod] using hk_int)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y2 => ?_)
      change (∫ x : V, fderiv ℝ ρ₁ (x, y2).1 (x, y2).2 * ρ₁ (x, y2).2) = 0
      dsimp only
      rw [integral_mul_const (ρ₁ y2), integral_fderiv_stdMollifier_eq_zero y2, zero_mul]
    have hsplit_r1 : (fun y : P => (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * (u (z - ε • y) - u z)) =
        fun y : P => (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * u (z - ε • y) -
          (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * u z := funext fun y => mul_sub _ _ _
    have hu_int1 : Integrable (fun y : P => (fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2) * u (z - ε • y)) volume := by
      rw [← h3]
      have hcomp := (measurePreserving_sub_left_phase z).integrable_comp_emb
        (MeasurableEquiv.subLeft z).measurableEmbedding (g := fun y => fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y)
      have hsub_int : Integrable (fun y => fderiv ℝ ρ_ε y (y.2, 0) * u (z - y)) volume := by
        rw [← hcomp] at hR1_sub_int
        exact hR1_sub_int.congr (Eventually.of_forall fun y => by simp [sub_sub_cancel])
      have hsmul_int : Integrable (fun y => fderiv ℝ ρ_ε (ε • y) (ε • y.2, 0) * u (z - ε • y)) volume :=
        integrable_comp_smul_phase hsub_int hε.ne'
      exact hsmul_int.const_mul (ε ^ (2 * d))
    rw [h1, h2, ← integral_const_mul, h3]
    dsimp only [mollifierR1]
    rw [hsplit_r1, integral_sub hu_int1 (hk_int.mul_const (u z)),
      integral_mul_const (u z) _, hk_zero, zero_mul, sub_zero]
  have hscale_R2 : -(∫ y, fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y) = mollifierR2 U ε u z := by
    let G : V → V := fun x => gradient U z.1 - gradient U (z.1 - x)
    have hmp := (measurePreserving_sub_left_phase z).integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding
      (fun y => fderiv ℝ ρ_ε y (0, G y.1) * u (z - y))
    have h1 : (∫ y, fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y) =
        ∫ y, fderiv ℝ ρ_ε y (0, G y.1) * u (z - y) :=
      (integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [G]
        rw [← sub_sub_cancel z y]
        simp only [Prod.fst_sub, sub_sub_cancel])).trans hmp
    have h2 : (∫ y, fderiv ℝ ρ_ε y (0, G y.1) * u (z - y)) =
        ε ^ (2 * d) * ∫ y, fderiv ℝ ρ_ε (ε • y) (0, G (ε • y.1)) * u (z - ε • y) := by
      have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure P)
        (fun y => fderiv ℝ ρ_ε y (0, G y.1) * u (z - y)) ε (hR := hε.le)
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, ← two_mul, smul_eq_mul] at hsm
      have hsm' : ∫ y, fderiv ℝ ρ_ε (ε • y) (0, G (ε • y.1)) * u (z - ε • y) =
          (ε ^ (2 * d))⁻¹ * ∫ y, fderiv ℝ ρ_ε y (0, G y.1) * u (z - y) := hsm
      rw [hsm', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * d) hε.ne'), one_mul]
    have h3 : (fun y : P => ε ^ (2 * d) * (fderiv ℝ ρ_ε (ε • y) (0, G (ε • y.1)) * u (z - ε • y))) =
        fun y : P => (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) * u (z - ε • y) := by
      funext y
      rw [fderiv_phaseMollifier_apply ε (ε • y) (0, G (ε • y.1)), Prod.smul_fst, Prod.smul_snd]
      simp only [map_zero, mul_zero, zero_mul, zero_add, stdMollifier_scale hε, fderiv_stdMollifier_scale hε]
      have hG_smul : fderiv ℝ ρ₁ y.2 (G (ε • y.1)) = ε * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1)) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rw [hG_smul]
      have hpow : ε ^ (2 * d) * (ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))))) =
          ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1)) := by
        rw [two_mul, pow_add, inv_pow]
        field_simp [hε.ne']
      calc
        ε ^ (2 * d) * (ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * (fderiv ℝ ρ₁ y.2) (ε⁻¹ • G (ε • y.1)))) *
            u (z - ε • y)) =
          (ε ^ (2 * d) * (ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * (fderiv ℝ ρ₁ y.2) (ε⁻¹ • G (ε • y.1)))))) *
            u (z - ε • y) := by ring
        _ = (ρ₁ y.1 * (fderiv ℝ ρ₁ y.2) (ε⁻¹ • G (ε • y.1))) * u (z - ε • y) := by rw [hpow]
    have hgradU_cont : Continuous (gradient U) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
    have hG_cont : Continuous (fun y : P => ε⁻¹ • G (ε • y.1)) :=
      (continuous_const.sub (hgradU_cont.comp (continuous_const.sub (continuous_fst.const_smul ε)))).const_smul ε⁻¹
    have hk_cont : Continuous (fun y : P => ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) :=
      ((stdMollifier_contDiff (d := d) 1).continuous.comp continuous_fst).mul
        ((((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).comp continuous_snd).clm_apply hG_cont)
    have hk_supp : HasCompactSupport (fun y : P => ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) fun y hy => by
        by_contra hnot
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hnot
        rcases hnot with h1n | h2n
        · simp [ρ₁, stdMollifier_eq_zero_of_norm_ge one_pos h1n.le] at hy
        · simp [ρ₁, fderiv_stdMollifier_eq_zero_of_lt one_pos h2n] at hy
    have hk_int : Integrable (fun y : P => ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) volume :=
      hk_cont.integrable_of_hasCompactSupport hk_supp
    have hk_zero : (∫ y : P, ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) = 0 := by
      rw [Measure.volume_eq_prod V V, integral_prod _ (by simpa only [← Measure.volume_eq_prod] using hk_int)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y1 => ?_)
      change (∫ y2 : V, ρ₁ (y1, y2).1 * fderiv ℝ ρ₁ (y1, y2).2 (ε⁻¹ • G (ε • (y1, y2).1))) = 0
      dsimp only
      rw [integral_const_mul, integral_fderiv_stdMollifier_eq_zero, mul_zero]
    have hsplit_r2 : (fun y : P => (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) * (u (z - ε • y) - u z)) =
        fun y : P => (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) * u (z - ε • y) -
          (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) * u z := funext fun y => mul_sub _ _ _
    have hu_int2 : Integrable (fun y : P => (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • G (ε • y.1))) * u (z - ε • y)) volume := by
      rw [← h3]
      have hcomp := (measurePreserving_sub_left_phase z).integrable_comp_emb
        (MeasurableEquiv.subLeft z).measurableEmbedding (g := fun y => fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y)
      have hsub_int : Integrable (fun y => fderiv ℝ ρ_ε y (0, G y.1) * u (z - y)) volume := by
        rw [← hcomp] at hR2_sub_int
        exact hR2_sub_int.congr (Eventually.of_forall fun y => by simp [G, sub_sub_cancel])
      have hsmul_int : Integrable (fun y => fderiv ℝ ρ_ε (ε • y) (0, G (ε • y.1)) * u (z - ε • y)) volume :=
        integrable_comp_smul_phase hsub_int hε.ne'
      exact hsmul_int.const_mul (ε ^ (2 * d))
    rw [h1, h2, ← integral_const_mul, h3]
    dsimp only [mollifierR2, G]
    congr 1
    rw [hsplit_r2, integral_sub hu_int2 (hk_int.mul_const (u z)),
      integral_mul_const (u z) _, hk_zero, zero_mul, sub_zero]
  have hscale_R3 :
      -γ * ((∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) + (d : ℝ) * (∫ y, ψ y * u y)) =
        mollifierR3 γ ε u z := by
    have hcomb : (∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) + (d : ℝ) * (∫ y, ψ y * u y) =
        ∫ y, ((d : ℝ) * ρ_ε (z - y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2)) * u y := by
      have hadd_int : Integrable (fun y => fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) volume := by
        have hpt (y : P) : fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y =
            fderiv ℝ ψ y (0, y.2) * u y + fderiv ℝ ρ_ε (z - y) (0, z.2) * u y := by
          have hL := fderiv_sub_left_apply hρε_cd z y (0, y.2)
          have hlin : fderiv ℝ ρ_ε (z - y) (0, z.2) - fderiv ℝ ρ_ε (z - y) (0, y.2) =
              fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) := by
            rw [← map_sub]; congr 1; ext <;> simp
          rw [hL]; linarith [congrArg (· * u y) hlin]
        exact (hi_vy.add hfderiv_vz_int).congr (Eventually.of_forall fun y => (hpt y).symm)
      have hψu_int := integrable_mul_of_hasCompactSupport_continuous hψ_cd.continuous hψ_supp hf_loc
      rw [← integral_const_mul, add_comm, ← integral_add (hψu_int.const_mul (d : ℝ)) hadd_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [ψ]; ring
    rw [hcomb]
    have hmp := (measurePreserving_sub_left_phase z).integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding
      (fun y => ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y))
    have h1 : (∫ y, ((d : ℝ) * ρ_ε (z - y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2)) * u y) =
        ∫ y, ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y) := by
      refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hmp
      simp only [Prod.snd_sub, sub_sub_cancel]
    have h2 : (∫ y, ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y)) =
        ε ^ (2 * d) * ∫ y, ((d : ℝ) * ρ_ε (ε • y) + fderiv ℝ ρ_ε (ε • y) (0, ε • y.2)) * u (z - ε • y) := by
      have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure P)
        (fun y => ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y)) ε (hR := hε.le)
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, ← two_mul, smul_eq_mul] at hsm
      have hsm' : ∫ y, ((d : ℝ) * ρ_ε (ε • y) + fderiv ℝ ρ_ε (ε • y) (0, ε • y.2)) * u (z - ε • y) =
          (ε ^ (2 * d))⁻¹ * ∫ y, ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y) := hsm
      rw [hsm', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * d) hε.ne'), one_mul]
    have h3 : (fun y : P => ε ^ (2 * d) *
          (((d : ℝ) * ρ_ε (ε • y) + fderiv ℝ ρ_ε (ε • y) (0, ε • y.2)) * u (z - ε • y))) =
        fun y : P => (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) * u (z - ε • y) := by
      funext y
      dsimp only [ρ_ε]
      rw [phaseMollifier_scale hε, fderiv_phaseMollifier_apply ε (ε • y) (0, ε • y.2),
        Prod.smul_fst, Prod.smul_snd]
      simp only [map_zero, zero_mul, mul_zero, zero_add, stdMollifier_scale hε,
        fderiv_stdMollifier_scale hε, map_smul, smul_eq_mul]
      have hpow : ε ^ (2 * d) * ((d : ℝ) * (ε⁻¹ ^ (2 * d) * (ρ₁ y.1 * ρ₁ y.2)) +
          ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * fderiv ℝ ρ₁ y.2 y.2))) =
          ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2) := by
        have h1pow : ε ^ (2 * d) * ε⁻¹ ^ (2 * d) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
        have h2pow : ε⁻¹ ^ d * ε⁻¹ ^ d = ε⁻¹ ^ (2 * d) := by rw [← pow_add, ← two_mul]
        calc
          ε ^ (2 * d) * ((d : ℝ) * (ε⁻¹ ^ (2 * d) * (ρ₁ y.1 * ρ₁ y.2)) +
              ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * fderiv ℝ ρ₁ y.2 y.2)))
            = (ε ^ (2 * d) * ε⁻¹ ^ (2 * d)) * ((d : ℝ) * (ρ₁ y.1 * ρ₁ y.2)) +
                (ε ^ (2 * d) * (ε⁻¹ ^ d * ε⁻¹ ^ d)) * (ε⁻¹ * ε) * (ρ₁ y.1 * fderiv ℝ ρ₁ y.2 y.2) := by ring
          _ = ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2) := by
              rw [h2pow, h1pow, inv_mul_cancel₀ hε.ne']; ring
      calc
        ε ^ (2 * d) * (((d : ℝ) * (ε⁻¹ ^ (2 * d) * phaseMollifier d 1 y) +
            ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * (fderiv ℝ ρ₁ y.2) y.2))) * u (z - ε • y)) =
          (ε ^ (2 * d) * ((d : ℝ) * (ε⁻¹ ^ (2 * d) * (ρ₁ y.1 * ρ₁ y.2)) +
            ε⁻¹ ^ d * ρ₁ y.1 * (ε⁻¹ ^ d * ε⁻¹ * (ε * fderiv ℝ ρ₁ y.2 y.2)))) * u (z - ε • y) := by
          dsimp only [phaseMollifier]; ring
        _ = (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + (fderiv ℝ ρ₁ y.2) y.2)) * u (z - ε • y) := by rw [hpow]
    have hk_cont : Continuous (fun y : P => ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) :=
      ((stdMollifier_contDiff (d := d) 1).continuous.comp continuous_fst).mul
        ((continuous_const.mul ((stdMollifier_contDiff (d := d) 1).continuous.comp continuous_snd)).add
          ((((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).comp continuous_snd).clm_apply
            continuous_snd))
    have hk_supp : HasCompactSupport (fun y : P => ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) fun y hy => by
        by_contra hnot
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hnot
        rcases hnot with h1n | h2n
        · simp [ρ₁, stdMollifier_eq_zero_of_norm_ge one_pos h1n.le] at hy
        · simp [ρ₁, stdMollifier_eq_zero_of_norm_ge one_pos h2n.le,
            fderiv_stdMollifier_eq_zero_of_lt one_pos h2n] at hy
    have hk_int : Integrable (fun y : P => ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) volume :=
      hk_cont.integrable_of_hasCompactSupport hk_supp
    have hk_zero : (∫ y : P, ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) = 0 := by
      rw [Measure.volume_eq_prod V V,
        integral_prod_mul (fun x : V => ρ₁ x) (fun v : V => (d : ℝ) * ρ₁ v + fderiv ℝ ρ₁ v v),
        integral_stdMollifier_eq_one one_pos, one_mul,
        integral_add (f := fun v : V => (d : ℝ) * ρ₁ v)
          ((integrable_stdMollifier (d := d) one_pos).const_mul (d : ℝ))
          integrable_fderiv_stdMollifier_inner_self,
        integral_const_mul, integral_stdMollifier_eq_one one_pos, mul_one,
        integral_fderiv_stdMollifier_inner_self, add_neg_cancel]
    have hsplit_r3 : (fun y : P => (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) * (u (z - ε • y) - u z)) =
        fun y : P => (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) * u (z - ε • y) -
          (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) * u z := funext fun y => mul_sub _ _ _
    have hu_int3 : Integrable (fun y : P =>
        (ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)) * u (z - ε • y)) volume := by
      rw [← h3]
      have hψu_int := integrable_mul_of_hasCompactSupport_continuous hψ_cd.continuous hψ_supp hf_loc
      have hcomb_int : Integrable (fun y => ((d : ℝ) * ρ_ε (z - y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2)) * u y) volume := by
        have hrew : (fun y => ((d : ℝ) * ρ_ε (z - y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2)) * u y) =
            fun y => (d : ℝ) * (ψ y * u y) + (fderiv ℝ ψ y (0, y.2) * u y + fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) := by
          funext y
          have hL := fderiv_sub_left_apply hρε_cd z y (0, y.2)
          have hlin : fderiv ℝ ρ_ε (z - y) (0, z.2) - fderiv ℝ ρ_ε (z - y) (0, y.2) =
              fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) := by
            rw [← map_sub]; congr 1; ext <;> simp
          dsimp only [ψ]; rw [hL] at *; linarith [congrArg (· * u y) hlin]
        rw [hrew]
        exact (hψu_int.const_mul (d : ℝ)).add (hi_vy.add hfderiv_vz_int)
      have hcomp := (measurePreserving_sub_left_phase z).integrable_comp_emb
        (MeasurableEquiv.subLeft z).measurableEmbedding
        (g := fun y => ((d : ℝ) * ρ_ε (z - y) + fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2)) * u y)
      have hsub_int : Integrable (fun y => ((d : ℝ) * ρ_ε y + fderiv ℝ ρ_ε y (0, y.2)) * u (z - y)) volume := by
        rw [← hcomp] at hcomb_int
        exact hcomb_int.congr (Eventually.of_forall fun y => by simp [sub_sub_cancel])
      have hsmul_int : Integrable (fun y => ((d : ℝ) * ρ_ε (ε • y) + fderiv ℝ ρ_ε (ε • y) (0, ε • y.2)) *
          u (z - ε • y)) volume :=
        integrable_comp_smul_phase hsub_int hε.ne'
      exact hsmul_int.const_mul (ε ^ (2 * d))
    rw [h1, h2, ← integral_const_mul, h3]
    dsimp only [mollifierR3]
    congr 1
    rw [hsplit_r3, integral_sub hu_int3 (hk_int.mul_const (u z)),
      integral_mul_const (u z) _, hk_zero, zero_mul, sub_zero]
  have hOU_eq : langevinOUOp fε z =
      phaseVelLaplacian fε z - ∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2) * u y := by
    change phaseVelLaplacian fε z - fderiv ℝ fε z (0, z.2) = _
    rw [fderiv_lsmul_convolution_apply hρε_cd hρε_supp hf_loc z (0, z.2)]
  have hdψ_val : (∫ y, (d : ℝ) * (ψ y * u y)) = (d : ℝ) * (∫ y, ψ y * u y) :=
    integral_const_mul _ _
  rw [h1_val, hLa_split, hLap_val, hvy_rew, hdψ_val] at htest_split
  dsimp only [langevinObservableGen]
  rw [hOU_eq, ← hscale_R1, ← hscale_R2, ← hscale_R3]
  calc
    lam * fε z - (langevinTransportOp U fε z +
        γ * (phaseVelLaplacian fε z - ∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2) * u y)) +
      ((∫ y, fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y) +
        -(∫ y, fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y) +
        -γ * ((∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) + (d : ℝ) * ∫ y, ψ y * u y)) =
      (lam * fε z + ((-langevinTransportOp U fε z +
        (∫ y, fderiv ℝ ρ_ε (z - y) (z.2 - y.2, 0) * u y)) -
          (∫ y, fderiv ℝ ρ_ε (z - y) (0, gradient U z.1 - gradient U y.1) * u y))) -
        γ * (phaseVelLaplacian fε z +
          (-(∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2) * u y) + ∫ y, fderiv ℝ ρ_ε (z - y) (0, z.2 - y.2) * u y) +
          (d : ℝ) * ∫ y, ψ y * u y) := by ring
    _ = 0 := htest_split

private lemma tendsto_integral_sq_mollifierR_closedBall
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) {u : P → ℝ} (hu_mem : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (horth : ∀ (φ : P → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, (lam * φ y - langevinDensityGen U γ φ y) * u y
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 0)
    (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ∫ z in closedBall (0 : P) r,
        (mollifierR1 (d := d) (1 / ((n : ℝ) + 1)) u z +
          mollifierR2 U (1 / ((n : ℝ) + 1)) u z +
          mollifierR3 γ (1 / ((n : ℝ) + 1)) u z) ^ 2)
      atTop (𝓝 0) := by
  let ρ₁ : V → ℝ := stdMollifier d 1
  let K : Set P := closedBall (0 : P) r
  let K' : Set P := closedBall (0 : P) (r + 1)
  let h : P → ℝ := K'.indicator u
  have hh_mem : MemLp h 2 volume :=
    memLp_indicator_closedBall_volume_of_memLp_gibbs U hU hZ hu_mem (r + 1)
  have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
    ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
      ((hU.fderiv_right (m := ∞) (by simp)).of_le (by simp)))
  let KV : Set V := closedBall (0 : V) (r + 1)
  have hcKV : IsCompact KV := isCompact_closedBall 0 (r + 1)
  have hKV_ne : KV.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨xmax, _, hxmax⟩ := hcKV.exists_isMaxOn hKV_ne
    ((hgradU_cd.continuous_fderiv (by simp)).norm.continuousOn)
  let L_U : ℝ≥0 := ‖fderiv ℝ (gradient U) xmax‖₊
  have hgradU_lip : LipschitzOnWith L_U (gradient U) KV := by
    refine (convex_closedBall (0 : V) (r + 1)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => (hgradU_cd.differentiable (by simp) x))
      (fun x hx => hxmax hx)
  let B₁ : Set V := closedBall (0 : V) 1
  have hcB₁ : IsCompact B₁ := isCompact_closedBall 0 1
  have hB₁_ne : B₁.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨v0max, _, hv0max⟩ := hcB₁.exists_isMaxOn hB₁_ne
    ((stdMollifier_contDiff (d := d) 1).continuous.continuousOn)
  obtain ⟨v1max, _, hv1max⟩ := hcB₁.exists_isMaxOn hB₁_ne
    (((stdMollifier_contDiff (d := d) 1).continuous_fderiv (by simp)).norm.continuousOn)
  let M₀ : ℝ := max (ρ₁ v0max) 0
  let M₁ : ℝ := max ‖fderiv ℝ ρ₁ v1max‖ 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hρ₁_le (v : V) : |ρ₁ v| ≤ M₀ := by
    rw [abs_of_nonneg (stdMollifier_nonneg one_pos v)]
    by_cases hv : v ∈ B₁
    · exact (hv0max hv).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hv
      rw [stdMollifier_eq_zero_of_norm_ge one_pos hv.le]
      exact hM₀_nn
  have hdf₁_le (v : V) : ‖fderiv ℝ ρ₁ v‖ ≤ M₁ := by
    by_cases hv : v ∈ B₁
    · exact (hv1max hv).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hv
      rw [fderiv_stdMollifier_eq_zero_of_lt one_pos hv, norm_zero]
      exact hM₁_nn
  let C_K : ℝ := M₁ * M₀ + M₀ * M₁ * (L_U : ℝ) + |γ| * (M₀ * ((d : ℝ) * M₀ + M₁))
  have hCK_nn : 0 ≤ C_K := by positivity
  have hpt_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {z : P} (hz : z ∈ K) :
      |mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z| ≤
        C_K * ∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z| := by
    have hdiff_eq (y : P) (hy : y ∈ closedBall (0 : P) 1) : u (z - ε • y) - u z = h (z - ε • y) - h z := by
      have hzK' : z ∈ K' := mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))
      have hzyK' : z - ε • y ∈ K' := by
        rw [mem_closedBall_zero_iff]
        have hy_norm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
        calc
          ‖z - ε • y‖ ≤ ‖z‖ + ‖ε • y‖ := norm_sub_le _ _
          _ = ‖z‖ + ε * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
          _ ≤ r + 1 * 1 := add_le_add hz_norm (mul_le_mul hε1 hy_norm (norm_nonneg _) zero_le_one)
          _ = r + 1 := by ring
      dsimp only [h]
      rw [indicator_of_mem hzyK', indicator_of_mem hzK']
    have hint_h : IntegrableOn (fun y => h (z - ε • y) - h z) (closedBall (0 : P) 1) volume := by
      have hsh : Integrable (fun y => h (z - ε • y)) volume := by
        have hzmp : Integrable (fun y => h (z - y)) volume :=
          ((measurePreserving_sub_left_phase z).integrable_comp_emb
            (MeasurableEquiv.subLeft z).measurableEmbedding (g := h)).mpr
            (integrable_indicator_closedBall_of_memLp_gibbs U hU hZ hu_mem (r + 1))
        exact integrable_comp_smul_phase hzmp hε0.ne'
      exact (hsh.integrableOn).sub (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne)
    have hR1_bd : |mollifierR1 (d := d) ε u z| ≤ (M₁ * M₀) * ∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z| := by
      dsimp only [mollifierR1]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : P) 1) fun y hy => by
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hy
        rcases hy with h1n | h2n
        · simp [fderiv_stdMollifier_eq_zero_of_lt one_pos h1n]
        · simp [stdMollifier_eq_zero_of_norm_ge one_pos h2n.le]]
      simp_rw [← Real.norm_eq_abs]
      rw [← integral_const_mul (M₁ * M₀) _]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg ?_ (hint_h.norm.const_mul (M₁ * M₀)) ?_)
      · exact Eventually.of_forall fun y => norm_nonneg _
      · refine ae_restrict_of_forall_mem measurableSet_closedBall fun y hy => ?_
        have hy_norm : ‖y.2‖ ≤ 1 := (norm_snd_le y).trans (mem_closedBall_zero_iff.mp hy)
        have hker : |fderiv ℝ ρ₁ y.1 y.2 * ρ₁ y.2| ≤ M₁ * M₀ := by
          rw [abs_mul]
          refine mul_le_mul ?_ (hρ₁_le y.2) (abs_nonneg _) hM₁_nn
          exact ((fderiv ℝ ρ₁ y.1).le_opNorm y.2).trans
            ((mul_le_mul (hdf₁_le y.1) hy_norm (norm_nonneg y.2) hM₁_nn).trans_eq (mul_one M₁))
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hdiff_eq y hy]
        exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
    have hR2_bd : |mollifierR2 U ε u z| ≤
        (M₀ * M₁ * (L_U : ℝ)) * ∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z| := by
      dsimp only [mollifierR2]
      rw [abs_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : P) 1) fun y hy => by
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hy
        rcases hy with h1n | h2n
        · simp [stdMollifier_eq_zero_of_norm_ge one_pos h1n.le]
        · simp [fderiv_stdMollifier_eq_zero_of_lt one_pos h2n]]
      simp_rw [← Real.norm_eq_abs]
      rw [← integral_const_mul (M₀ * M₁ * (L_U : ℝ)) _]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg ?_ (hint_h.norm.const_mul (M₀ * M₁ * (L_U : ℝ))) ?_)
      · exact Eventually.of_forall fun y => norm_nonneg _
      · refine ae_restrict_of_forall_mem measurableSet_closedBall fun y hy => ?_
        have hy1_norm : ‖y.1‖ ≤ 1 := (norm_fst_le y).trans (mem_closedBall_zero_iff.mp hy)
        have hz1_mem : z.1 ∈ KV := mem_closedBall_zero_iff.mpr
          ((norm_fst_le z).trans ((mem_closedBall_zero_iff.mp hz).trans (by linarith)))
        have hzy1_mem : z.1 - ε • y.1 ∈ KV := by
          rw [mem_closedBall_zero_iff]
          have hz1_norm : ‖z.1‖ ≤ r := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
          calc
            ‖z.1 - ε • y.1‖ ≤ ‖z.1‖ + ‖ε • y.1‖ := norm_sub_le _ _
            _ = ‖z.1‖ + ε * ‖y.1‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
            _ ≤ r + 1 * 1 := add_le_add hz1_norm (mul_le_mul hε1 hy1_norm (norm_nonneg _) zero_le_one)
            _ = r + 1 := by ring
        have hgrad_diff : ‖ε⁻¹ • (gradient U z.1 - gradient U (z.1 - ε • y.1))‖ ≤ (L_U : ℝ) := by
          have hlip := hgradU_lip.dist_le_mul _ hz1_mem _ hzy1_mem
          rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hε0.le] at hlip
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
          calc
            ε⁻¹ * ‖gradient U z.1 - gradient U (z.1 - ε • y.1)‖ ≤ ε⁻¹ * ((L_U : ℝ) * (ε * ‖y.1‖)) :=
              mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hε0.le)
            _ = (L_U : ℝ) * ‖y.1‖ := by field_simp [hε0.ne']
            _ ≤ (L_U : ℝ) * 1 := mul_le_mul_of_nonneg_left hy1_norm (NNReal.coe_nonneg L_U)
            _ = (L_U : ℝ) := mul_one _
        have hker : |ρ₁ y.1 * fderiv ℝ ρ₁ y.2 (ε⁻¹ • (gradient U z.1 - gradient U (z.1 - ε • y.1)))| ≤
            M₀ * M₁ * (L_U : ℝ) := by
          rw [abs_mul]
          calc
            |ρ₁ y.1| * |fderiv ℝ ρ₁ y.2 (ε⁻¹ • (gradient U z.1 - gradient U (z.1 - ε • y.1)))|
              ≤ M₀ * (M₁ * (L_U : ℝ)) := mul_le_mul (hρ₁_le y.1)
                  (((fderiv ℝ ρ₁ y.2).le_opNorm _).trans (mul_le_mul (hdf₁_le y.2) hgrad_diff (norm_nonneg _) hM₁_nn))
                  (abs_nonneg _) hM₀_nn
            _ = M₀ * M₁ * (L_U : ℝ) := by ring
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hdiff_eq y hy]
        exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
    have hR3_bd : |mollifierR3 γ ε u z| ≤
        (|γ| * (M₀ * ((d : ℝ) * M₀ + M₁))) * ∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z| := by
      dsimp only [mollifierR3]
      rw [abs_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : P) 1) fun y hy => by
        rw [mem_closedBall_zero_iff, Prod.norm_def, not_le, lt_max_iff] at hy
        rcases hy with h1n | h2n
        · simp [stdMollifier_eq_zero_of_norm_ge one_pos h1n.le]
        · simp [stdMollifier_eq_zero_of_norm_ge one_pos h2n.le,
            fderiv_stdMollifier_eq_zero_of_lt one_pos h2n]]
      rw [abs_neg, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simp_rw [← Real.norm_eq_abs]
      rw [← integral_const_mul (M₀ * ((d : ℝ) * M₀ + M₁)) _]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg ?_ (hint_h.norm.const_mul (M₀ * ((d : ℝ) * M₀ + M₁))) ?_)
      · exact Eventually.of_forall fun y => norm_nonneg _
      · refine ae_restrict_of_forall_mem measurableSet_closedBall fun y hy => ?_
        have hy_norm : ‖y.2‖ ≤ 1 := (norm_snd_le y).trans (mem_closedBall_zero_iff.mp hy)
        have hker : |ρ₁ y.1 * ((d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2)| ≤ M₀ * ((d : ℝ) * M₀ + M₁) := by
          rw [abs_mul]
          refine mul_le_mul (hρ₁_le y.1) ?_ (abs_nonneg _) hM₀_nn
          calc
            |(d : ℝ) * ρ₁ y.2 + fderiv ℝ ρ₁ y.2 y.2| ≤ |(d : ℝ) * ρ₁ y.2| + |fderiv ℝ ρ₁ y.2 y.2| := abs_add_le _ _
            _ ≤ (d : ℝ) * M₀ + M₁ := add_le_add
                (by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hρ₁_le y.2) (Nat.cast_nonneg d))
                (((fderiv ℝ ρ₁ y.2).le_opNorm y.2).trans
                  ((mul_le_mul (hdf₁_le y.2) hy_norm (norm_nonneg _) hM₁_nn).trans_eq (mul_one M₁)))
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hdiff_eq y hy]
        exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
    calc
      |mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z|
        ≤ |mollifierR1 (d := d) ε u z + mollifierR2 U ε u z| + |mollifierR3 γ ε u z| := abs_add_le _ _
      _ ≤ |mollifierR1 (d := d) ε u z| + |mollifierR2 U ε u z| + |mollifierR3 γ ε u z| := by
          gcongr; exact abs_add_le _ _
      _ ≤ C_K * ∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z| := by
          have hsum := add_le_add (add_le_add hR1_bd hR2_bd) hR3_bd
          simpa only [C_K, add_mul] using hsum
  -- Convert closedBall average into probability average + translation continuity in L²(volume)
  have hvol_pos : 0 < volume (closedBall (0 : P) 1) :=
    (Metric.measure_ball_pos volume (0 : P) zero_lt_one).trans_le (measure_mono ball_subset_closedBall)
  have hvol_lt : volume (closedBall (0 : P) 1) < ⊤ := MeasureTheory.measure_closedBall_lt_top
  let ν : Measure P := (volume (closedBall (0 : P) 1))⁻¹ • volume.restrict (closedBall (0 : P) 1)
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne⟩
  let V₁ : ℝ := (volume (closedBall (0 : P) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have h_trans_cont : Tendsto (fun p : P => ∫ z : P, ‖h (z - p) - h z‖ ^ 2) (𝓝 (0 : P)) (𝓝 0) :=
    tendsto_integral_norm_sq_measurePreserving_comp_sub_zero
      (continuous_snd.sub continuous_fst) (fun p => measurePreserving_sub_right volume p)
      (fun z => sub_zero z) hh_mem
  rw [Metric.tendsto_nhds]
  intro η hη
  have hδ_pos : 0 < η / ((C_K * V₁) ^ 2 + 1) := div_pos hη (by positivity)
  obtain ⟨δ, hδp, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp h_trans_cont (η / ((C_K * V₁) ^ 2 + 1)) hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδp
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hε_lt_δ : ε < δ := by
    refine lt_of_le_of_lt ?_ hN
    change 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)
    gcongr
  have hsq_R_bound : ∀ z ∈ K,
      (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2 ≤
        (C_K * V₁) ^ 2 * (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 := by
    intro z hz
    have hnu : (∫ y in closedBall (0 : P) 1, |h (z - ε • y) - h z|) =
        V₁ * ∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν := by
      dsimp only [ν, V₁]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      simp_rw [Real.norm_eq_abs]
      rw [← mul_assoc, mul_inv_cancel₀ hV₁_pos.ne', one_mul]
    have h1 := hpt_bound hε0 hε1 hz
    rw [hnu] at h1
    calc
      (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2
        = |mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z| ^ 2 := (sq_abs _).symm
      _ ≤ (C_K * (V₁ * ∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (C_K * V₁) ^ 2 * (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 := by ring
  let g_pair : P × P → ℝ := fun q => ‖h (q.2 - ε • q.1) - h q.2‖
  have hg_mem : MemLp g_pair 2 (ν.prod volume) := by
    have hA_meas : Measurable (Function.uncurry (fun y z : P => z - ε • y)) :=
      (measurable_snd.sub (measurable_fst.const_smul ε))
    have hA_mp (y : P) : MeasurePreserving (fun z : P => z - ε • y) volume volume :=
      measurePreserving_sub_right volume (ε • y)
    have h1 := memLp_measurePreserving_integrand (ν := ν) hA_meas hA_mp hh_mem
    exact (h1.sub (hh_mem.comp_snd ν)).norm
  obtain ⟨_, havg_mem, havg_le⟩ := memLp_integral_and_integral_norm_sq_le hg_mem
  have havg_int : Integrable (fun z => (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm havg_mem.aestronglyMeasurable).mp havg_mem |>.congr
      (Eventually.of_forall fun z => by dsimp only [g_pair]; rw [Real.norm_eq_abs, sq_abs])
  let fε : P → ℝ := phaseMollifier d ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
  have hfε_cd : ContDiff ℝ ∞ fε :=
    (hasCompactSupport_phaseMollifier hε0).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (phaseMollifier_contDiff ε) (locallyIntegrable_volume_of_memLp_gibbs U hU hZ hu_mem)
  have hR_eq (z : P) :
      mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z =
        -(lam * fε z - langevinObservableGen U γ fε z) := by
    have h0 := mollified_pde_eq_zero U hU hZ γ lam hu_mem horth hε0 z
    linarith
  have hgradU_cont : Continuous (fun x => -gradient U x) :=
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))).neg
  have hL0_cont : Continuous (langevinObservableGen U γ fε) := by
    refine Continuous.add
      ((hfε_cd.continuous_fderiv (by simp)).clm_apply (continuous_snd.prodMk (hgradU_cont.comp continuous_fst)))
      (continuous_const.mul ((continuous_finsetSum _ fun i _ => ?_).sub
        ((hfε_cd.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk continuous_snd))))
    exact (((hfε_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
      (by simp)).clm_apply continuous_const
  have hR_cont : Continuous (fun z =>
      (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2) := by
    simp_rw [hR_eq]
    exact ((continuous_const.mul hfε_cd.continuous).sub hL0_cont).neg.pow 2
  have hR_int : IntegrableOn (fun z =>
      (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2) K volume :=
    hR_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  have hsq_int : (∫ z in K, (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2) ≤
      (C_K * V₁) ^ 2 * ∫ z : P, (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 := by
    calc
      (∫ z in K, (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2)
        ≤ ∫ z in K, (C_K * V₁) ^ 2 * (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 := by
            refine integral_mono_ae hR_int (havg_int.const_mul ((C_K * V₁) ^ 2)).integrableOn ?_
            exact ae_restrict_of_forall_mem measurableSet_closedBall hsq_R_bound
      _ ≤ ∫ z : P, (C_K * V₁) ^ 2 * (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 :=
          setIntegral_le_integral (havg_int.const_mul ((C_K * V₁) ^ 2))
            (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (C_K * V₁) ^ 2 * ∫ z : P, (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 :=
          integral_const_mul _ _
  have hν_ae : ∀ᵐ y ∂ν, (∫ z : P, ‖h (z - ε • y) - h z‖ ^ 2) ≤ η / ((C_K * V₁) ^ 2 + 1) := by
    have hsm : ν (closedBall (0 : P) 1)ᶜ = 0 := by
      dsimp only [ν]
      rw [smul_apply, Measure.restrict_apply' measurableSet_closedBall]
      simp
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hsm
    by_contra hmem
    simp only [Set.mem_compl_iff, not_not] at hmem
    have hy_norm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hmem
    have hdist : dist (ε • y) (0 : P) < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε0.le]
      calc
        ε * ‖y‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hy_norm hε0.le
        _ = ε := mul_one ε
        _ < δ := hε_lt_δ
    have hlt := hδ_lt hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)] at hlt
    exact hy hlt.le
  have havg_bound : (∫ z : P, (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2) ≤ η / ((C_K * V₁) ^ 2 + 1) := by
    have hrew : (fun z : P => (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2) =
        fun x : P => ‖∫ p : P, g_pair (p, x) ∂ν‖ ^ 2 := funext fun z => by
      dsimp only [g_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    rw [hrew]
    refine havg_le.trans ?_
    have hpair_int : Integrable (fun y : P => ∫ z : P, ‖g_pair (y, z)‖ ^ 2) ν := by
      have hg_sq : Integrable (fun q : P × P => ‖g_pair q‖ ^ 2) (ν.prod volume) := hg_mem.norm.integrable_sq
      exact hg_sq.integral_prod_left
    have hmono : (∫ y : P, ∫ z : P, ‖g_pair (y, z)‖ ^ 2 ∂volume ∂ν) ≤
        ∫ y : P, η / ((C_K * V₁) ^ 2 + 1) ∂ν := by
      refine integral_mono_ae hpair_int (integrable_const _) ?_
      filter_upwards [hν_ae] with y hy
      simpa only [g_pair, Real.norm_of_nonneg (norm_nonneg _)] using hy
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hnonneg : 0 ≤ ∫ z in K, (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun z _ => sq_nonneg _
  dsimp only [K, ε] at hsq_int hnonneg ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    (∫ z in K, (mollifierR1 (d := d) ε u z + mollifierR2 U ε u z + mollifierR3 γ ε u z) ^ 2)
      ≤ (C_K * V₁) ^ 2 * ∫ z : P, (∫ y : P, ‖h (z - ε • y) - h z‖ ∂ν) ^ 2 := hsq_int
    _ ≤ (C_K * V₁) ^ 2 * (η / ((C_K * V₁) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left havg_bound (sq_nonneg _)
    _ < η := by
        have hlt1 : (C_K * V₁) ^ 2 < (C_K * V₁) ^ 2 + 1 := by linarith
        calc
          (C_K * V₁) ^ 2 * (η / ((C_K * V₁) ^ 2 + 1))
            < ((C_K * V₁) ^ 2 + 1) * (η / ((C_K * V₁) ^ 2 + 1)) :=
              mul_lt_mul_of_pos_right hlt1 hδ_pos
          _ = η := by field_simp

/-! ### Part E: Weighted self-testing, m-dissipativity, and dense range in `L²(μ)` -/

private lemma langevinTransportOp_sq
    (U : V → ℝ) {f : P → ℝ} (hf : Differentiable ℝ f) (z : P) :
    langevinTransportOp U (fun q => f q ^ 2) z = 2 * (f z * langevinTransportOp U f z) := by
  have hf2 : HasFDerivAt (fun q => f q * f q)
      (f z • fderiv ℝ f z + f z • fderiv ℝ f z) z :=
    (hf z).hasFDerivAt.mul (hf z).hasFDerivAt
  have hsq : (fun q => f q ^ 2) = fun q => f q * f q := funext fun q => sq (f q)
  dsimp only [langevinTransportOp]
  rw [hsq, hf2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma phaseVelGrad_mul
    {ψ f : P → ℝ} (hψ : Differentiable ℝ ψ) (hf : Differentiable ℝ f) (z : P) :
    phaseVelGrad (fun q => ψ q * f q) z =
      ψ z • phaseVelGrad f z + f z • phaseVelGrad ψ z := by
  refine ext_inner_right ℝ fun v => ?_
  have hη : DifferentiableAt ℝ (fun q => ψ q * f q) z := (hψ z).mul (hf z)
  have hp : HasFDerivAt (fun q => ψ q * f q)
      (ψ z • fderiv ℝ f z + f z • fderiv ℝ ψ z) z :=
    (hψ z).hasFDerivAt.mul (hf z).hasFDerivAt
  rw [inner_phaseVelGrad hη v, hp.fderiv, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    inner_phaseVelGrad (hf z) v, inner_phaseVelGrad (hψ z) v]

private lemma phaseVelGrad_sq
    {f : P → ℝ} (hf : Differentiable ℝ f) (z : P) :
    phaseVelGrad (fun q => f q ^ 2) z = (2 * f z) • phaseVelGrad f z := by
  have hsq : (fun q => f q ^ 2) = fun q => f q * f q := funext fun q => sq (f q)
  rw [hsq, phaseVelGrad_mul hf hf z, ← two_smul ℝ (f z • phaseVelGrad f z), smul_smul]

/-- Weighted integration-by-parts identity for `(ψ * f) * L₀ f`, where `ψ ∈ C_c²(P)` is compactly
supported and `f ∈ C²(P)` does not need compact support. -/
theorem integral_mul_langevinObservableGen_self_weighted
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) {ψ f : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (hf : ContDiff ℝ 2 f) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    Integrable (fun z => (ψ z * f z) * langevinObservableGen U γ f z) μ ∧
      Integrable (fun z => langevinTransportOp U ψ z * f z ^ 2) μ ∧
      Integrable (fun z => ψ z * ‖phaseVelGrad f z‖ ^ 2) μ ∧
      Integrable (fun z => langevinOUOp ψ z * f z ^ 2) μ ∧
      (∫ z, (ψ z * f z) * langevinObservableGen U γ f z ∂μ) =
        -(1 / 2 : ℝ) * ∫ z, langevinTransportOp U ψ z * f z ^ 2 ∂μ
          - γ * ∫ z, ψ z * ‖phaseVelGrad f z‖ ^ 2 ∂μ
          + (γ / 2) * ∫ z, langevinOUOp ψ z * f z ^ 2 ∂μ := by
  intro μ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ1.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hf2_cd : ContDiff ℝ 2 (fun q => f q ^ 2) := hf.pow 2
  have hf2_cd1 : ContDiff ℝ 1 (fun q => f q ^ 2) := hf2_cd.of_le (by norm_num)
  obtain ⟨hi_La_f2, hi_Laψ_f2, hLa_ibp⟩ :=
    integral_mul_langevinTransportOp U hU hZ hψ1 hψ_supp hf2_cd1
  have hi_La : Integrable (fun z => (ψ z * f z) * langevinTransportOp U f z) μ := by
    refine (hi_La_f2.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [langevinTransportOp_sq U hfd z]
    ring
  have hLa_val : (∫ z, (ψ z * f z) * langevinTransportOp U f z ∂μ) =
      -(1 / 2 : ℝ) * ∫ z, langevinTransportOp U ψ z * f z ^ 2 ∂μ := by
    have hcongr : (∫ z, (ψ z * f z) * langevinTransportOp U f z ∂μ) =
        ∫ z, (1 / 2 : ℝ) * (ψ z * langevinTransportOp U (fun q => f q ^ 2) z) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [langevinTransportOp_sq U hfd z]
      ring
    rw [hcongr, integral_const_mul, hLa_ibp]
    ring
  let η : P → ℝ := fun q => ψ q * f q
  have hη_cd1 : ContDiff ℝ 1 η := hψ1.mul hf1
  have hη_supp : HasCompactSupport η := hψ_supp.mul_right
  obtain ⟨hi_η_Ls, hi_grad_η, hLs_ibp1⟩ :=
    integral_mul_langevinOUOp_of_compact U hU hZ hη_cd1 hf (Or.inl hη_supp)
  obtain ⟨hi_f2_Ls, hi_grad_f2, hLs_ibp2⟩ :=
    integral_mul_langevinOUOp_of_compact U hU hZ hf2_cd1 hψ (Or.inr hψ_supp)
  have hLsψ_int : Integrable (fun z => langevinOUOp ψ z * f z ^ 2) μ := by
    refine hi_f2_Ls.congr (Eventually.of_forall fun z => ?_)
    ring
  have hgrad_split (z : P) : ⟪phaseVelGrad η z, phaseVelGrad f z⟫ =
      ψ z * ‖phaseVelGrad f z‖ ^ 2 + (1 / 2 : ℝ) * ⟪phaseVelGrad (fun q => f q ^ 2) z, phaseVelGrad ψ z⟫ := by
    dsimp only [η]
    rw [phaseVelGrad_mul hψd hfd z, phaseVelGrad_sq hfd z, inner_add_left, inner_smul_left,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm (phaseVelGrad f z) (phaseVelGrad ψ z)]
    ring
  have hgrad_sq_int : Integrable (fun z => ψ z * ‖phaseVelGrad f z‖ ^ 2) μ := by
    have hsub := hi_grad_η.sub (hi_grad_f2.const_mul (1 / 2 : ℝ))
    refine hsub.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    linarith [hgrad_split z]
  have hLs_val : (∫ z, (ψ z * f z) * langevinOUOp f z ∂μ) =
      -∫ z, ψ z * ‖phaseVelGrad f z‖ ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ z, langevinOUOp ψ z * f z ^ 2 ∂μ := by
    change (∫ z, η z * langevinOUOp f z ∂μ) = _
    rw [hLs_ibp1]
    have hsplit_int : (∫ z, ⟪phaseVelGrad η z, phaseVelGrad f z⟫ ∂μ) =
        (∫ z, ψ z * ‖phaseVelGrad f z‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ z, ⟪phaseVelGrad (fun q => f q ^ 2) z, phaseVelGrad ψ z⟫ ∂μ := by
      rw [← integral_const_mul, ← integral_add hgrad_sq_int (hi_grad_f2.const_mul (1 / 2 : ℝ))]
      exact integral_congr_ae (Eventually.of_forall hgrad_split)
    rw [hsplit_int]
    have h2 : (∫ z, ⟪phaseVelGrad (fun q => f q ^ 2) z, phaseVelGrad ψ z⟫ ∂μ) =
        -∫ z, langevinOUOp ψ z * f z ^ 2 ∂μ := by
      have hf2_comm : (∫ z, f z ^ 2 * langevinOUOp ψ z ∂μ) =
          ∫ z, langevinOUOp ψ z * f z ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      linarith [hLs_ibp2, hf2_comm]
    rw [h2]
    ring
  have hi_tot : Integrable (fun z => (ψ z * f z) * langevinObservableGen U γ f z) μ := by
    have hadd := hi_La.add (hi_η_Ls.const_mul γ)
    refine hadd.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply, η, langevinObservableGen]
    ring
  refine ⟨hi_tot, hi_Laψ_f2, hgrad_sq_int, hLsψ_int, ?_⟩
  have hsplit_obs : (∫ z, (ψ z * f z) * langevinObservableGen U γ f z ∂μ) =
      (∫ z, (ψ z * f z) * langevinTransportOp U f z ∂μ) +
        γ * ∫ z, (ψ z * f z) * langevinOUOp f z ∂μ := by
    rw [← integral_const_mul, ← integral_add hi_La (hi_η_Ls.const_mul γ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [langevinObservableGen]
    ring
  rw [hsplit_obs, hLa_val, hLs_val]
  ring

private lemma norm_toLp_sq_eq_integral_sq
    {ν : Measure P} {f : P → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hfz
  rw [hfz, RCLike.inner_apply, conj_trivial, sq]

private lemma abs_integral_mul_le_norm_mul_norm
    {ν : Measure P} {f g : P → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ z, f z * g z ∂ν| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ z, f z * g z ∂ν = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
    rw [hfz, hgz, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]
  exact abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

private lemma memLp_mul_of_bdd_and_norm_le
    {ν : Measure P} {b f : P → ℝ} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, |b z| ≤ B)
    (hb_meas : AEStronglyMeasurable b ν) (hf : MemLp f 2 ν) :
    ∃ hbf : MemLp (fun z => b z * f z) 2 ν, ‖hbf.toLp _‖ ≤ B * ‖hf.toLp f‖ := by
  have hbf : MemLp (fun z => b z * f z) 2 ν := by
    refine (hf.const_mul B).mono (hb_meas.mul hf.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
  refine ⟨hbf, ?_⟩
  have hsq : ‖hbf.toLp _‖ ^ 2 ≤ (B * ‖hf.toLp f‖) ^ 2 := by
    rw [norm_toLp_sq_eq_integral_sq hbf, mul_pow, norm_toLp_sq_eq_integral_sq hf, ← integral_const_mul]
    refine integral_mono hbf.integrable_sq (hf.integrable_sq.const_mul (B ^ 2)) fun z => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hbd z)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))

/-- If `u ∈ L²(μ)` is orthogonal to the range of `λ I - A₀` on `C_c^∞(P)`, then `u = 0` `μ`-a.e. -/
theorem eq_zero_of_orthogonal_sub_langevinDensityGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {u : P → ℝ} (hu : MemLp u 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (horth : ∀ (φ : P → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, (lam * φ z - langevinDensityGen U γ φ z) * u z
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 0) :
    u =ᵐ[((gibbsMeasure volume U hZ).prod (stdGaussian V))] 0 := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let w : P → ℝ := fun q => (Real.exp (-U q.1) / ∫ x : V, Real.exp (-U x)) * stdGaussianPDFReal q.2
  have hμeq : μ = volume.withDensity (fun q => ENNReal.ofReal (w q)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hw_cd : ContDiff ℝ ∞ w := contDiff_gibbs_phase_density (m := d) U hU
  have hw_nn : ∀ q : P, 0 ≤ w q := fun q =>
    mul_nonneg (div_nonneg (Real.exp_pos _).le (integral_nonneg fun x => (Real.exp_pos _).le))
      (stdGaussianPDFReal_nonneg q.2)
  have hf_loc : LocallyIntegrable u volume := locallyIntegrable_volume_of_memLp_gibbs U hU hZ hu
  obtain ⟨c, C₀, C_a, C_s, χ, _hc_nn, hCa_nn, hCs_nn, _hχ_cd, _hχ_anti, hχ_range, hχ1, _hχ0,
    _hE_coercive, hcut⟩ := exists_kinetic_energy_cutoffs_with_OU_bound U hU hK
  let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hfixed_cutoff (R : ℝ) (hR : 1 ≤ R) :
      let ψ : P → ℝ := fun z => χ (E z / R)
      lam * (∫ z, ψ z * u z ^ 2 ∂μ) + (1 / 2 : ℝ) * (∫ z, langevinTransportOp U ψ z * u z ^ 2 ∂μ) -
        (γ / 2) * (∫ z, langevinOUOp ψ z * u z ^ 2 ∂μ) ≤ 0 := by
    intro ψ
    obtain ⟨hψ_supp, hψ_cd, hLa_bd, hLs_bd⟩ := hcut R hR
    obtain ⟨r₀, hr₀⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : P)
    let r : ℝ := max r₀ 0
    have hr : 0 ≤ r := le_max_right r₀ 0
    let KB : Set P := closedBall (0 : P) r
    let KB' : Set P := closedBall (0 : P) (r + 1)
    have htsupp_sub : tsupport ψ ⊆ KB := hr₀.trans (closedBall_subset_closedBall (le_max_left r₀ 0))
    have hψ_out : ∀ z ∉ KB, ψ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hmem => hz (htsupp_sub hmem)
    have hLa_out : ∀ z ∉ KB, langevinTransportOp U ψ z = 0 := fun z hz => by
      have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp fun hmem => hz (htsupp_sub hmem)
      have hfderiv0 : fderiv ℝ ψ z = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      dsimp only [langevinTransportOp]
      rw [hfderiv0, zero_apply]
    have hLs_out : ∀ z ∉ KB, langevinOUOp ψ z = 0 := fun z hz => by
      have hzero_nb : ∀ q ∉ tsupport ψ, fderiv ℝ ψ q = 0 := fun q hq => by
        have hevq : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hq
        rw [hevq.fderiv_eq, fderiv_const_apply]
      have hz_not_supp : z ∉ tsupport ψ := fun hmem => hz (htsupp_sub hmem)
      have hfderiv0 : fderiv ℝ ψ z = 0 := hzero_nb z hz_not_supp
      have hlap0 : phaseVelLaplacian ψ z = 0 := by
        dsimp only [phaseVelLaplacian]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hslice_ev : (fun q : P => fderiv ℝ ψ q (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hψ_supp.isCompact.isClosed.isOpen_compl.mem_nhds hz_not_supp) fun q hq => by
            dsimp only
            rw [hzero_nb q hq, zero_apply]
        rw [EventuallyEq.fderiv_eq hslice_ev, fderiv_const_apply, zero_apply]
      dsimp only [langevinOUOp]
      rw [hlap0, hfderiv0, zero_apply, sub_zero]
    let h : P → ℝ := KB'.indicator u
    have hh_mem : MemLp h 2 volume := memLp_indicator_closedBall_volume_of_memLp_gibbs U hU hZ hu (r + 1)
    let ε_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let f_seq : ℕ → P → ℝ := fun n =>
      phaseMollifier d (ε_seq n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    let g_seq : ℕ → P → ℝ := fun n =>
      phaseMollifier d (ε_seq n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
    let rem_seq : ℕ → P → ℝ := fun n z =>
      mollifierR1 (d := d) (ε_seq n) u z + mollifierR2 U (ε_seq n) u z + mollifierR3 γ (ε_seq n) u z
    have hε_pos (n : ℕ) : 0 < ε_seq n := by positivity
    have hε_le_one (n : ℕ) : ε_seq n ≤ 1 := by
      dsimp only [ε_seq]
      rw [div_le_one (by positivity)]
      linarith
    have hf_cd (n : ℕ) : ContDiff ℝ ∞ (f_seq n) := by
      dsimp only [f_seq]
      rw [(convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)).symm]
      exact (hasCompactSupport_phaseMollifier (hε_pos n)).contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip hf_loc (phaseMollifier_contDiff (ε_seq n))
    have hfg_eq_on (n : ℕ) : ∀ z ∈ KB, f_seq n z = g_seq n z := by
      intro z hz
      dsimp only [f_seq, g_seq, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases hy : z - y ∈ KB'
      · dsimp only [h]
        rw [indicator_of_mem hy]
      · have hnot : ε_seq n ≤ ‖y‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hy
          have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
          have htri : ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
          have h1lt : 1 < ‖y‖ := by linarith
          exact (hε_le_one n).trans h1lt.le
        rw [phaseMollifier_eq_zero_of_norm_ge (hε_pos n) hnot, zero_mul, zero_mul]
    have hg_mem (n : ℕ) : MemLp (g_seq n) 2 volume :=
      SpaceTimeHWI.Analysis.memLp_convolution_two
        (integrable_phaseMollifier (hε_pos n))
        (fun y => phaseMollifier_nonneg (hε_pos n) y)
        (integral_phaseMollifier_eq_one (hε_pos n)) hh_mem
    have hg_tendsto : Tendsto (fun n => (hg_mem n).toLp (g_seq n)) atTop (𝓝 (hh_mem.toLp h)) := by
      refine SpaceTimeHWI.Analysis.tendsto_toLp_two_convolution_of_support_tendsto
        (fun n => integrable_phaseMollifier (hε_pos n)) hh_mem
        (fun n y => phaseMollifier_nonneg (hε_pos n) y)
        (fun n => integral_phaseMollifier_eq_one (hε_pos n)) ?_
      rw [Filter.tendsto_smallSets_iff]
      intro s hs
      obtain ⟨δ, hδ, hs_sub⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => fun y hy => hs_sub ?_⟩
      rw [mem_ball_zero_iff]
      have hn_le : ε_seq n ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hlt_ε : ‖y‖ < ε_seq n := by
        by_contra hge
        rw [not_lt] at hge
        exact hy (phaseMollifier_eq_zero_of_norm_ge (hε_pos n) hge)
      exact hlt_ε.trans (hn_le.trans_lt hN)
    have hcKB : IsCompact KB := isCompact_closedBall 0 r
    have hKB_ne : KB.Nonempty := ⟨0, mem_closedBall_self hr⟩
    have hquad_tendsto (b : P → ℝ) (hb_cont : Continuous b) (hb_out : ∀ z ∉ KB, b z = 0) :
        Tendsto (fun n => ∫ z, b z * f_seq n z ^ 2 ∂μ) atTop (𝓝 (∫ z, b z * u z ^ 2 ∂μ)) := by
      have hb_supp : HasCompactSupport b :=
        HasCompactSupport.of_support_subset_isCompact hcKB fun z hz => by
          by_contra hnot
          exact hz (hb_out z hnot)
      have hwu_int : Integrable (fun z => b z * u z ^ 2) μ := by
        obtain ⟨C_b, hC_b⟩ := hcKB.exists_bound_of_continuousOn hb_cont.continuousOn
        have hCb_nn : 0 ≤ max C_b 0 := le_max_right _ _
        refine (hu.integrable_sq.const_mul (max C_b 0)).mono' ?_ (Eventually.of_forall fun z => ?_)
        · exact hb_cont.aestronglyMeasurable.mul (hu.aestronglyMeasurable.pow 2)
        · by_cases hz : z ∈ KB
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u z))]
            have hbz : |b z| ≤ C_b := by simpa only [Real.norm_eq_abs] using hC_b z hz
            exact mul_le_mul_of_nonneg_right (hbz.trans (le_max_left _ _)) (sq_nonneg _)
          · rw [hb_out z hz, zero_mul, norm_zero]
            exact mul_nonneg hCb_nn (sq_nonneg _)
      have hwb_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : P, |KB.indicator (fun q => w q * b q) z| ≤ B := by
        obtain ⟨B₀, hB₀⟩ := hcKB.exists_bound_of_continuousOn (hw_cd.continuous.mul hb_cont).continuousOn
        refine ⟨max B₀ 0, le_max_right _ _, fun z => ?_⟩
        by_cases hz : z ∈ KB
        · rw [indicator_of_mem hz]
          have hwbz : |w z * b z| ≤ B₀ := by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hB₀ z hz
          exact hwbz.trans (le_max_left _ _)
        · rw [indicator_of_notMem hz, abs_zero]
          exact le_max_right _ _
      obtain ⟨B, hB_nn, hB_le⟩ := hwb_bdd
      have hwb_meas : AEStronglyMeasurable (KB.indicator fun q => w q * b q) volume :=
        (hw_cd.continuous.mul hb_cont).measurable.indicator measurableSet_closedBall |>.aestronglyMeasurable
      have hfn_int (n : ℕ) : Integrable (fun z => b z * f_seq n z ^ 2) μ :=
        integrable_gibbs_compact hU hZ (hb_cont.mul ((hf_cd n).continuous.pow 2)) hb_supp.mul_right
      have hdiff_eq (n : ℕ) :
          (∫ z, b z * f_seq n z ^ 2 ∂μ) - ∫ z, b z * u z ^ 2 ∂μ =
            ∫ z, (KB.indicator (fun q => w q * b q) z * (g_seq n z - h z)) * (g_seq n z + h z) ∂volume := by
        rw [← integral_sub (hfn_int n) hwu_int, hμeq,
          integral_withDensity_eq_integral_toReal_smul
            ((hw_cd.continuous.measurable).ennreal_ofReal)
            (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul]
        by_cases hz : z ∈ KB
        · have hz' : z ∈ KB' := closedBall_subset_closedBall (by linarith) hz
          rw [indicator_of_mem hz, hfg_eq_on n z hz]
          dsimp only [h]
          rw [indicator_of_mem hz']
          ring
        · rw [indicator_of_notMem hz, hb_out z hz]
          ring
      have hnorm_diff : Tendsto (fun n => ‖(hg_mem n).toLp (g_seq n) - hh_mem.toLp h‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto
      have hnorm_sum_bdd : Tendsto (fun n => B * ‖(hg_mem n).toLp (g_seq n) - hh_mem.toLp h‖ *
          (‖(hg_mem n).toLp (g_seq n)‖ + ‖hh_mem.toLp h‖)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ‖(hg_mem n).toLp (g_seq n)‖ + ‖hh_mem.toLp h‖) atTop
            (𝓝 (‖hh_mem.toLp h‖ + ‖hh_mem.toLp h‖)) :=
          (hg_tendsto.norm).add tendsto_const_nhds
        simpa only [mul_zero, zero_mul] using ((hnorm_diff.const_mul B).mul h1)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hnorm_sum_bdd
      rw [Real.norm_eq_abs, hdiff_eq n]
      have hsub_mem : MemLp (fun z => g_seq n z - h z) 2 volume := (hg_mem n).sub hh_mem
      have hsum_mem : MemLp (fun z => g_seq n z + h z) 2 volume := (hg_mem n).add hh_mem
      obtain ⟨hprod_mem, hprod_le⟩ := memLp_mul_of_bdd_and_norm_le hB_nn hB_le hwb_meas hsub_mem
      have hcs := abs_integral_mul_le_norm_mul_norm hprod_mem hsum_mem
      have h_sub_lp : hsub_mem.toLp (fun z => g_seq n z - h z) =
          (hg_mem n).toLp (g_seq n) - hh_mem.toLp h := by
        refine Lp.ext ?_
        filter_upwards [hsub_mem.coeFn_toLp, Lp.coeFn_sub ((hg_mem n).toLp (g_seq n)) (hh_mem.toLp h),
          (hg_mem n).coeFn_toLp, hh_mem.coeFn_toLp] with z h0 h1 h2 h3
        rw [h0, h1, Pi.sub_apply, h2, h3]
      have h_sum_lp : hsum_mem.toLp (fun z => g_seq n z + h z) =
          (hg_mem n).toLp (g_seq n) + hh_mem.toLp h := by
        refine Lp.ext ?_
        filter_upwards [hsum_mem.coeFn_toLp, Lp.coeFn_add ((hg_mem n).toLp (g_seq n)) (hh_mem.toLp h),
          (hg_mem n).coeFn_toLp, hh_mem.coeFn_toLp] with z h0 h1 h2 h3
        rw [h0, h1, Pi.add_apply, h2, h3]
      rw [h_sub_lp] at hprod_le
      rw [h_sum_lp] at hcs
      calc
        |∫ z, (KB.indicator (fun q => w q * b q) z * (g_seq n z - h z)) * (g_seq n z + h z) ∂volume|
          ≤ ‖hprod_mem.toLp _‖ * ‖(hg_mem n).toLp (g_seq n) + hh_mem.toLp h‖ := hcs
        _ ≤ (B * ‖(hg_mem n).toLp (g_seq n) - hh_mem.toLp h‖) *
              (‖(hg_mem n).toLp (g_seq n)‖ + ‖hh_mem.toLp h‖) := by
            gcongr
            exact norm_add_le _ _
    have hrem_tendsto : Tendsto (fun n => -∫ z, (ψ z * f_seq n z) * rem_seq n z ∂μ) atTop (𝓝 0) := by
      have hrem_eq (n : ℕ) (z : P) : rem_seq n z = -(lam * f_seq n z - langevinObservableGen U γ (f_seq n) z) := by
        have hpde := mollified_pde_eq_zero U hU hZ γ lam hu horth (hε_pos n) z
        dsimp only [rem_seq, f_seq, ε_seq] at hpde ⊢
        linarith
      have hrem_cont (n : ℕ) : Continuous (rem_seq n) := by
        have hrw : rem_seq n = fun z => -(lam * f_seq n z - langevinObservableGen U γ (f_seq n) z) :=
          funext (hrem_eq n)
        rw [hrw]
        have hf2 : ContDiff ℝ 2 (f_seq n) := (hf_cd n).of_le (by norm_num)
        refine ((continuous_const.mul hf2.continuous).sub ?_).neg
        have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
          ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
            ((hU.fderiv_right (m := ∞) (by simp)).of_le (by simp)))
        have hLa_cont : Continuous (langevinTransportOp U (f_seq n)) :=
          (hf2.continuous_fderiv (by norm_num)).clm_apply
            (continuous_snd.prodMk (hgradU_cd.continuous.neg.comp continuous_fst))
        have hLap_cont : Continuous (phaseVelLaplacian (f_seq n)) :=
          continuous_finsetSum _ fun i _ =>
            (((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
              one_ne_zero).clm_apply continuous_const
        have hOU_cont : Continuous (langevinOUOp (f_seq n)) :=
          hLap_cont.sub ((hf2.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))
        exact hLa_cont.add (continuous_const.mul hOU_cont)
      have : IsFiniteMeasure (volume.restrict KB) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_closedBall_lt_top⟩
      have hwψ_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ KB, |w z * ψ z| ≤ B := by
        obtain ⟨B₀, hB₀⟩ := hcKB.exists_bound_of_continuousOn
          (hw_cd.continuous.mul hψ_cd.continuous).continuousOn
        exact ⟨max B₀ 0, le_max_right _ _, fun z hz =>
          (by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hB₀ z hz : |w z * ψ z| ≤ B₀).trans
            (le_max_left _ _)⟩
      obtain ⟨B_wψ, hBwψ_nn, hBwψ_le⟩ := hwψ_bdd
      have hwψ_meas : AEStronglyMeasurable (fun z => w z * ψ z) (volume.restrict KB) :=
        (hw_cd.continuous.mul hψ_cd.continuous).aestronglyMeasurable.restrict
      have hwψ_g_mem (n : ℕ) : MemLp (fun z => (w z * ψ z) * g_seq n z) 2 (volume.restrict KB) := by
        refine ((hg_mem n).restrict KB |>.const_mul B_wψ).mono
          (hwψ_meas.mul ((hg_mem n).restrict KB).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul B_wψ,
          abs_of_nonneg hBwψ_nn, ← abs_mul (w z) (ψ z)]
        exact mul_le_mul_of_nonneg_right (hBwψ_le z hz) (abs_nonneg _)
      have hwψ_g_norm_le (n : ℕ) :
          ‖(hwψ_g_mem n).toLp _‖ ≤ B_wψ * ‖(hg_mem n).toLp (g_seq n)‖ := by
        have hsq1 : ‖(hwψ_g_mem n).toLp _‖ ^ 2 ≤ (B_wψ * ‖(hg_mem n).toLp (g_seq n)‖) ^ 2 := by
          rw [norm_toLp_sq_eq_integral_sq (hwψ_g_mem n), mul_pow,
            norm_toLp_sq_eq_integral_sq (hg_mem n)]
          have hstep1 : (∫ z in KB, ((w z * ψ z) * g_seq n z) ^ 2 ∂volume) ≤
              ∫ z in KB, B_wψ ^ 2 * g_seq n z ^ 2 ∂volume := by
            refine integral_mono_ae (hwψ_g_mem n).integrable_sq
              (((hg_mem n).restrict KB).integrable_sq.const_mul (B_wψ ^ 2)) ?_
            refine ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ?_
            dsimp only
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.mpr (by rw [abs_of_nonneg hBwψ_nn]; exact hBwψ_le z hz)) (sq_nonneg _)
          refine hstep1.trans ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral (hg_mem n).integrable_sq
              (Eventually.of_forall fun z => sq_nonneg _)) (sq_nonneg _)
        exact le_of_sq_le_sq hsq1 (mul_nonneg hBwψ_nn (norm_nonneg _))
      have hrem_mem (n : ℕ) : MemLp (rem_seq n) 2 (volume.restrict KB) := by
        obtain ⟨C_n, hC_n⟩ := hcKB.exists_bound_of_continuousOn (hrem_cont n).continuousOn
        exact (memLp_const C_n).mono (hrem_cont n).aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz =>
            (hC_n z hz).trans (le_abs_self C_n))
      have hrem_norm_sq (n : ℕ) :
          ‖(hrem_mem n).toLp (rem_seq n)‖ ^ 2 = ∫ z in KB, rem_seq n z ^ 2 ∂volume :=
        norm_toLp_sq_eq_integral_sq (hrem_mem n)
      have hrem_sq_tendsto : Tendsto (fun n => ∫ z in KB, rem_seq n z ^ 2 ∂volume) atTop (𝓝 0) :=
        tendsto_integral_sq_mollifierR_closedBall U hU hZ γ lam hu horth r hr
      have hrem_norm_tendsto : Tendsto (fun n => ‖(hrem_mem n).toLp (rem_seq n)‖) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun n => √(∫ z in KB, rem_seq n z ^ 2 ∂volume)) atTop (𝓝 √0) :=
          hrem_sq_tendsto.sqrt
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun n => ?_
        rw [← hrem_norm_sq n, Real.sqrt_sq (norm_nonneg _)]
      have hbd_tendsto : Tendsto (fun n =>
          B_wψ * ‖(hg_mem n).toLp (g_seq n)‖ * ‖(hrem_mem n).toLp (rem_seq n)‖) atTop (𝓝 0) := by
        have hg_norm : Tendsto (fun n => B_wψ * ‖(hg_mem n).toLp (g_seq n)‖) atTop
            (𝓝 (B_wψ * ‖hh_mem.toLp h‖)) :=
          (hg_tendsto.norm).const_mul B_wψ
        simpa only [mul_zero] using hg_norm.mul hrem_norm_tendsto
      have hprod_int (n : ℕ) : Integrable (fun z => (ψ z * f_seq n z) * rem_seq n z) μ :=
        integrable_gibbs_compact hU hZ
          ((hψ_cd.continuous.mul (hf_cd n).continuous).mul (hrem_cont n))
          (hψ_supp.mul_right.mul_right)
      have hrem_eq_restrict (n : ℕ) :
          -∫ z, (ψ z * f_seq n z) * rem_seq n z ∂μ =
            -∫ z in KB, (w z * ψ z * g_seq n z) * rem_seq n z ∂volume := by
        congr 1
        rw [hμeq, integral_withDensity_eq_integral_toReal_smul
          ((hw_cd.continuous.measurable).ennreal_ofReal)
          (Eventually.of_forall fun z => ENNReal.ofReal_lt_top),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := KB) fun z hz => by
            rw [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul, hψ_out z hz]; ring]
        refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
        rw [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul, hfg_eq_on n z hz]
        ring
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbd_tendsto
      rw [sub_zero, Real.norm_eq_abs, hrem_eq_restrict n, abs_neg]
      exact (abs_integral_mul_le_norm_mul_norm (hwψ_g_mem n) (hrem_mem n)).trans
        (mul_le_mul_of_nonneg_right (hwψ_g_norm_le n) (norm_nonneg _))
    have hineq_seq (n : ℕ) :
        lam * (∫ z, ψ z * f_seq n z ^ 2 ∂μ) +
          (1 / 2 : ℝ) * (∫ z, langevinTransportOp U ψ z * f_seq n z ^ 2 ∂μ) -
          (γ / 2) * (∫ z, langevinOUOp ψ z * f_seq n z ^ 2 ∂μ) ≤
            -∫ z, (ψ z * f_seq n z) * rem_seq n z ∂μ := by
      have hf2 : ContDiff ℝ 2 (f_seq n) := (hf_cd n).of_le (by norm_num)
      obtain ⟨hi_obs, hi_Laψ, hi_grad, hi_Lsψ, hweighted⟩ :=
        integral_mul_langevinObservableGen_self_weighted U hU hZ γ (hψ_cd.of_le (by norm_num)) hψ_supp hf2
      have hψf2_int : Integrable (fun z => ψ z * f_seq n z ^ 2) μ :=
        integrable_gibbs_compact hU hZ (hψ_cd.continuous.mul (hf2.continuous.pow 2)) hψ_supp.mul_right
      have hψff_int : Integrable (fun z => (ψ z * f_seq n z) * (lam * f_seq n z)) μ := by
        refine (hψf2_int.const_mul lam).congr (Eventually.of_forall fun z => by ring)
      have htot_eq : (∫ z, (ψ z * f_seq n z) * (lam * f_seq n z - langevinObservableGen U γ (f_seq n) z) ∂μ) =
          -∫ z, (ψ z * f_seq n z) * rem_seq n z ∂μ := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        have hpde := mollified_pde_eq_zero U hU hZ γ lam hu horth (hε_pos n) z
        dsimp only [rem_seq, f_seq, ε_seq] at hpde ⊢
        have hneg : lam * f_seq n z - langevinObservableGen U γ (f_seq n) z =
            -(mollifierR1 (1 / ((n : ℝ) + 1)) u z + mollifierR2 U (1 / ((n : ℝ) + 1)) u z +
              mollifierR3 γ (1 / ((n : ℝ) + 1)) u z) := by linarith
        rw [hneg]; ring
      have hsplit_lhs :
          (∫ z, (ψ z * f_seq n z) * (lam * f_seq n z - langevinObservableGen U γ (f_seq n) z) ∂μ) =
            (∫ z, (ψ z * f_seq n z) * (lam * f_seq n z) ∂μ) -
              ∫ z, (ψ z * f_seq n z) * langevinObservableGen U γ (f_seq n) z ∂μ := by
        rw [← integral_sub hψff_int hi_obs]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      have hlam_eq : (∫ z, (ψ z * f_seq n z) * (lam * f_seq n z) ∂μ) =
          lam * ∫ z, ψ z * f_seq n z ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      have hgrad_nn : 0 ≤ γ * ∫ z, ψ z * ‖phaseVelGrad (f_seq n) z‖ ^ 2 ∂μ :=
        mul_nonneg hγ (integral_nonneg fun z =>
          mul_nonneg (hχ_range (E z / R)).1 (sq_nonneg _))
      linarith [htot_eq, hsplit_lhs, hlam_eq, hweighted, hgrad_nn]
    have hLa_supp : HasCompactSupport (langevinTransportOp U ψ) :=
      HasCompactSupport.of_support_subset_isCompact hcKB fun z hz => by
        by_contra hnot; exact hz (hLa_out z hnot)
    have hLs_supp : HasCompactSupport (langevinOUOp ψ) :=
      HasCompactSupport.of_support_subset_isCompact hcKB fun z hz => by
        by_contra hnot; exact hz (hLs_out z hnot)
    have hLa_cont : Continuous (langevinTransportOp U ψ) := by
      have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
        ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
          ((hU.fderiv_right (m := ∞) (by simp)).of_le (by simp)))
      exact ((hψ_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        (continuous_snd.prodMk (hgradU_cd.continuous.neg.comp continuous_fst))
    have hLs_cont : Continuous (langevinOUOp ψ) := by
      have hψ2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by norm_num)
      have hLap_cont : Continuous (phaseVelLaplacian ψ) :=
        continuous_finsetSum _ fun i _ =>
          (((hψ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
            one_ne_zero).clm_apply continuous_const
      exact hLap_cont.sub
        ((hψ2.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))
    have ht1 := (hquad_tendsto ψ hψ_cd.continuous hψ_out).const_mul lam
    have ht2 := (hquad_tendsto (langevinTransportOp U ψ) hLa_cont hLa_out).const_mul (1 / 2 : ℝ)
    have ht3 := (hquad_tendsto (langevinOUOp ψ) hLs_cont hLs_out).const_mul (γ / 2)
    have hlhs_tendsto := (ht1.add ht2).sub ht3
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrem_tendsto (Eventually.of_forall hineq_seq)
  let R_seq : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hR_ge (m : ℕ) : 1 ≤ R_seq m := by dsimp only [R_seq]; linarith
  have hmeas_u2 : AEStronglyMeasurable (fun z => u z ^ 2) μ := hu.aestronglyMeasurable.pow 2
  have hlim_1 : Tendsto (fun m : ℕ => ∫ z, χ (E z / R_seq m) * u z ^ 2 ∂μ) atTop (𝓝 (∫ z, u z ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => u z ^ 2)
      (fun m => ((hcut (R_seq m) (hR_ge m)).2.1.continuous.aestronglyMeasurable).mul hmeas_u2)
      hu.integrable_sq
      (fun m => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_range _).1, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (hχ_range _).2)
      (Eventually.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (E z)
        refine Filter.eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
        have hEz_le : E z ≤ R_seq m := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp only [R_seq]; linarith
        have hR_pos : 0 < R_seq m := by linarith [hR_ge m]
        dsimp only
        rw [hχ1 (E z / R_seq m) ((div_le_one hR_pos).mpr hEz_le), one_mul])
  have hlim_2 : Tendsto (fun m : ℕ => ∫ z, langevinTransportOp U (fun q => χ (E q / R_seq m)) z * u z ^ 2 ∂μ)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := P) (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun z => C_a * u z ^ 2)
      (fun m => by
        have hψm : ContDiff ℝ 2 (fun q => χ (E q / R_seq m)) :=
          (hcut (R_seq m) (hR_ge m)).2.1.of_le (by norm_num)
        have hgradU_cd : ContDiff ℝ ∞ (gradient U) :=
          ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
            ((hU.fderiv_right (m := ∞) (by simp)).of_le (by simp)))
        have hLa_c : Continuous (langevinTransportOp U (fun q => χ (E q / R_seq m))) :=
          (hψm.continuous_fderiv (by norm_num)).clm_apply
            (continuous_snd.prodMk (hgradU_cd.continuous.neg.comp continuous_fst))
        exact hLa_c.aestronglyMeasurable.mul hmeas_u2)
      (hu.integrable_sq.const_mul C_a)
      (fun m => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u z))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hbd := (hcut (R_seq m) (hR_ge m)).2.2.1 z
        dsimp only [E] at hbd ⊢
        by_cases hle : R_seq m ≤ U z.1 + c * ‖z.1‖ ^ 2 + C₀ + 1 / 2 * ‖z.2‖ ^ 2
        · simpa only [hle, ite_true] using hbd
        · simp only [hle, ite_false] at hbd; exact hbd.trans hCa_nn)
      (Eventually.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (E z)
        refine Filter.eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
        have hlt : E z < R_seq m := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp only [R_seq]; linarith
        have hbd := (hcut (R_seq m) (hR_ge m)).2.2.1 z
        dsimp only [E] at hlt hbd ⊢
        simp only [not_le.mpr hlt, ite_false] at hbd
        have h0 : langevinTransportOp U (fun q => χ ((U q.1 + c * ‖q.1‖ ^ 2 + C₀ + 1 / 2 * ‖q.2‖ ^ 2) / R_seq m)) z = 0 :=
          abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
        rw [h0, zero_mul])
  have hlim_3 : Tendsto (fun m : ℕ => ∫ z, langevinOUOp (fun q => χ (E q / R_seq m)) z * u z ^ 2 ∂μ)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := P) (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun z => C_s * u z ^ 2)
      (fun m => by
        have hψm : ContDiff ℝ 2 (fun q => χ (E q / R_seq m)) :=
          (hcut (R_seq m) (hR_ge m)).2.1.of_le (by norm_num)
        have hLap_c : Continuous (phaseVelLaplacian (fun q => χ (E q / R_seq m))) :=
          continuous_finsetSum _ fun i _ =>
            (((hψm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
              one_ne_zero).clm_apply continuous_const
        have hOU_c : Continuous (langevinOUOp (fun q => χ (E q / R_seq m))) :=
          hLap_c.sub ((hψm.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk continuous_snd))
        exact hOU_c.aestronglyMeasurable.mul hmeas_u2)
      (hu.integrable_sq.const_mul C_s)
      (fun m => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u z))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hbd := (hcut (R_seq m) (hR_ge m)).2.2.2 z
        dsimp only [E] at hbd ⊢
        by_cases hle : R_seq m ≤ U z.1 + c * ‖z.1‖ ^ 2 + C₀ + 1 / 2 * ‖z.2‖ ^ 2
        · simpa only [hle, ite_true] using hbd
        · simp only [hle, ite_false] at hbd; exact hbd.trans hCs_nn)
      (Eventually.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (E z)
        refine Filter.eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
        have hlt : E z < R_seq m := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp only [R_seq]; linarith
        have hbd := (hcut (R_seq m) (hR_ge m)).2.2.2 z
        dsimp only [E] at hlt hbd ⊢
        simp only [not_le.mpr hlt, ite_false] at hbd
        have h0 : langevinOUOp (fun q => χ ((U q.1 + c * ‖q.1‖ ^ 2 + C₀ + 1 / 2 * ‖q.2‖ ^ 2) / R_seq m)) z = 0 :=
          abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
        rw [h0, zero_mul])
  have hlim_tot : Tendsto (fun m : ℕ =>
      lam * (∫ z, χ (E z / R_seq m) * u z ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ z, langevinTransportOp U (fun q => χ (E q / R_seq m)) z * u z ^ 2 ∂μ) -
        (γ / 2) * (∫ z, langevinOUOp (fun q => χ (E q / R_seq m)) z * u z ^ 2 ∂μ))
      atTop (𝓝 (lam * ∫ z, u z ^ 2 ∂μ)) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      ((hlim_1.const_mul lam).add (hlim_2.const_mul (1 / 2 : ℝ))).sub (hlim_3.const_mul (γ / 2))
  have hlam_sq_le : lam * ∫ z, u z ^ 2 ∂μ ≤ 0 :=
    le_of_tendsto hlim_tot (Eventually.of_forall fun m => hfixed_cutoff (R_seq m) (hR_ge m))
  have hint_sq_zero : ∫ z, u z ^ 2 ∂μ = 0 := by
    have hnn : 0 ≤ ∫ z, u z ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
    nlinarith
  have hu2_ae : (fun z => u z ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg (u z))
      hu.integrable_sq).mp hint_sq_zero
  filter_upwards [hu2_ae] with z hz
  exact sq_eq_zero_iff.mp hz

private lemma langevinDensityGen_zero (U : V → ℝ) (γ : ℝ) (z : P) :
    langevinDensityGen U γ (0 : P → ℝ) z = 0 := by
  simp [langevinDensityGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian]

private lemma langevinDensityGen_add (U : V → ℝ) (γ : ℝ) {φ₁ φ₂ : P → ℝ}
    (h₁ : ContDiff ℝ 2 φ₁) (h₂ : ContDiff ℝ 2 φ₂) (z : P) :
    langevinDensityGen U γ (fun q => φ₁ q + φ₂ q) z =
      langevinDensityGen U γ φ₁ z + langevinDensityGen U γ φ₂ z := by
  have hd1 := (h₁.differentiable (by norm_num) z).hasFDerivAt
  have hd2 := (h₂.differentiable (by norm_num) z).hasFDerivAt
  have hLa : langevinTransportOp U (fun q => φ₁ q + φ₂ q) z =
      langevinTransportOp U φ₁ z + langevinTransportOp U φ₂ z := by
    dsimp only [langevinTransportOp]
    rw [fderiv_fun_add hd1.differentiableAt hd2.differentiableAt, add_apply]
  have hLap : phaseVelLaplacian (fun q => φ₁ q + φ₂ q) z =
      phaseVelLaplacian φ₁ z + phaseVelLaplacian φ₂ z := by
    dsimp only [phaseVelLaplacian]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs1 : DifferentiableAt ℝ (fun q => fderiv ℝ φ₁ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((h₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hs2 : DifferentiableAt ℝ (fun q => fderiv ℝ φ₂ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((h₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hfun : (fun q => fderiv ℝ (fun p => φ₁ p + φ₂ p) q (0, EuclideanSpace.single i (1 : ℝ))) =
        fun q => fderiv ℝ φ₁ q (0, EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ φ₂ q (0, EuclideanSpace.single i (1 : ℝ)) := by
      funext q
      rw [fderiv_fun_add (h₁.differentiable (by norm_num) q) (h₂.differentiable (by norm_num) q),
        add_apply]
    rw [hfun, fderiv_fun_add hs1 hs2, add_apply]
  have hOU : langevinOUOp (fun q => φ₁ q + φ₂ q) z = langevinOUOp φ₁ z + langevinOUOp φ₂ z := by
    dsimp only [langevinOUOp]
    rw [hLap, fderiv_fun_add hd1.differentiableAt hd2.differentiableAt, add_apply]
    ring
  dsimp only [langevinDensityGen]
  rw [hLa, hOU]
  ring

private lemma langevinDensityGen_smul (U : V → ℝ) (γ c : ℝ) {φ : P → ℝ}
    (hφ : ContDiff ℝ 2 φ) (z : P) :
    langevinDensityGen U γ (fun q => c * φ q) z = c * langevinDensityGen U γ φ z := by
  have hd := hφ.differentiable (by norm_num) z
  have hLa : langevinTransportOp U (fun q => c * φ q) z = c * langevinTransportOp U φ z := by
    dsimp only [langevinTransportOp]
    rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
  have hLap : phaseVelLaplacian (fun q => c * φ q) z = c * phaseVelLaplacian φ z := by
    dsimp only [phaseVelLaplacian]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : DifferentiableAt ℝ (fun q => fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ))) z :=
      (((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) z
    have hfun : (fun q => fderiv ℝ (fun p => c * φ p) q (0, EuclideanSpace.single i (1 : ℝ))) =
        fun q => c * fderiv ℝ φ q (0, EuclideanSpace.single i (1 : ℝ)) := by
      funext q
      rw [fderiv_const_mul (hφ.differentiable (by norm_num) q), smul_apply, smul_eq_mul]
    rw [hfun, fderiv_const_mul hs, smul_apply, smul_eq_mul]
  have hOU : langevinOUOp (fun q => c * φ q) z = c * langevinOUOp φ z := by
    dsimp only [langevinOUOp]
    rw [hLap, fderiv_const_mul hd, smul_apply, smul_eq_mul]
    ring
  dsimp only [langevinDensityGen]
  rw [hLa, hOU]
  ring

/-- The range of `λ I - A₀` on `C_c^∞(P)` as an explicit `ℝ`-submodule of `L²(μ)`. -/
def langevinDensityRangeSubmodule
    (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) :
    Submodule ℝ (Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) where
  carrier := { g | ∃ (φ : P → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
    (hg : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))), g = hg.toLp _ }
  zero_mem' := by
    have hpoint : (0 : P → ℝ) =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
        fun z => lam * (0 : P → ℝ) z - langevinDensityGen U γ 0 z :=
      Eventually.of_forall fun z => by simp [langevinDensityGen_zero]
    have h0 : MemLp (fun z => lam * (0 : P → ℝ) z - langevinDensityGen U γ 0 z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
      MemLp.zero.ae_eq hpoint
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, h0, Lp.ext ?_⟩
    exact (Lp.coeFn_zero ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))).trans
      (hpoint.trans (MemLp.coeFn_toLp h0).symm)
  add_mem' := by
    rintro g₁ g₂ ⟨φ₁, hφ₁, hsupp₁, hg₁, rfl⟩ ⟨φ₂, hφ₂, hsupp₂, hg₂, rfl⟩
    have hsum_mem : MemLp (fun z => lam * (φ₁ z + φ₂ z) - langevinDensityGen U γ (fun q => φ₁ q + φ₂ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg₁.add hg₂).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.add_apply, langevinDensityGen_add U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => φ₁ z + φ₂ z, hφ₁.add hφ₂, hsupp₁.add hsupp₂, hsum_mem, Lp.ext ?_⟩
    filter_upwards [hsum_mem.coeFn_toLp, Lp.coeFn_add (hg₁.toLp _) (hg₂.toLp _),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with z h0 h1 h2 h3
    rw [h0, h1, Pi.add_apply, h2, h3,
      langevinDensityGen_add U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
    ring
  smul_mem' := by
    rintro c g ⟨φ, hφ, hsupp, hg, rfl⟩
    have hsmul_mem : MemLp (fun z => lam * (c * φ z) - langevinDensityGen U γ (fun q => c * φ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg.const_smul c).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, langevinDensityGen_smul U γ c (hφ.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => c * φ z, contDiff_const.mul hφ, hsupp.comp_left (mul_zero c), hsmul_mem, Lp.ext ?_⟩
    filter_upwards [hsmul_mem.coeFn_toLp, Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp] with z h0 h1 h2
    rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2,
      langevinDensityGen_smul U γ c (hφ.of_le (by norm_num)) z]
    ring

/-- Range density of `λ I - A₀` on `C_c^∞(P)` in `L²(μ)` (`λ > 0`, `γ ≥ 0`) under a uniform
Hessian lower bound on `U`. -/
theorem dense_range_sub_langevinDensityGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)),
        ‖hmem.toLp _ - g‖ < ε := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let S := langevinDensityRangeSubmodule U hU hZ γ lam
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have horth : ∀ (φ : P → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, (lam * φ z - langevinDensityGen U γ φ z) * (v : P → ℝ) z ∂μ) = 0 := by
      intro φ hφ hφ_supp
      obtain ⟨hφ_mem, hA_mem, _⟩ :=
        memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam (hφ.of_le (by norm_num)) hφ_supp
      have hdiff_mem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ :=
        (hφ_mem.const_mul lam).sub hA_mem
      have hmem_S : hdiff_mem.toLp _ ∈ S := ⟨φ, hφ, hφ_supp, hdiff_mem, rfl⟩
      have h0 := hv _ hmem_S
      rw [MeasureTheory.L2.inner_def] at h0
      have hcongr : (∫ z, (lam * φ z - langevinDensityGen U γ φ z) * (v : P → ℝ) z ∂μ) =
          ∫ z, inner ℝ ((hdiff_mem.toLp _ : P → ℝ) z) ((v : P → ℝ) z) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hdiff_mem.coeFn_toLp] with z hz
        rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
      exact hcongr.trans h0
    have hv0 := eq_zero_of_orthogonal_sub_langevinDensityGen U hU hZ hK γ hγ lam hlam
      (Lp.memLp v) horth
    exact Lp.ext (hv0.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  have hclosure : S.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff (K := S)).mpr hbot
  have hdense : Dense (S : Set (Lp ℝ 2 μ)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top).mpr hclosure
  rw [Metric.dense_iff] at hdense
  obtain ⟨y, hy_ball, hy_mem⟩ := hdense g ε hε
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  rcases hy_mem with ⟨φ, hφ, hφ_supp, hmem, rfl⟩
  exact ⟨φ, hφ, hφ_supp, hmem, hy_ball⟩

private lemma stdGaussianPDFReal_neg (v : V) :
    stdGaussianPDFReal (-v) = stdGaussianPDFReal v := by
  dsimp only [stdGaussianPDFReal]
  rw [norm_neg]

private lemma measurePreserving_velNeg_gibbsProd
    (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    MeasurePreserving (fun z : P => (z.1, -z.2))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
  have hκ : MeasurePreserving (Neg.neg : V → V) (stdGaussian V) (stdGaussian V) := by
    refine ⟨measurable_neg, ?_⟩
    rw [stdGaussian_eq_withDensity]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_neg),
      ← lintegral_indicator hs]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure V)).lintegral_comp_emb
      (MeasurableEquiv.neg V).measurableEmbedding
      (s.indicator fun v => ENNReal.ofReal (stdGaussianPDFReal v))
    refine (lintegral_congr_ae (Eventually.of_forall fun v => ?_)).trans hcomp
    by_cases hv : -v ∈ s
    · simp [hv, stdGaussianPDFReal_neg v]
    · simp [hv]
  exact (MeasurePreserving.id (gibbsMeasure volume U hZ)).prod hκ

private lemma langevinObservableGen_comp_velNeg
    (U : V → ℝ) (γ : ℝ) {ψ : P → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : P) :
    langevinObservableGen U γ (fun q : P => ψ (q.1, -q.2)) z =
      langevinDensityGen U γ ψ (z.1, -z.2) := by
  let R : P → P := fun q => (q.1, -q.2)
  let L_flip : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ V V).prod (-(ContinuousLinearMap.snd ℝ V V))
  have hR_fderiv (q : P) : HasFDerivAt R L_flip q :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have hf_comp (q : P) : fderiv ℝ (fun p => ψ (R p)) q = (fderiv ℝ ψ (R q)).comp L_flip :=
    ((hψ.differentiable (by norm_num) (R q)).hasFDerivAt.comp q (hR_fderiv q)).fderiv
  have hLa : langevinTransportOp U (fun q => ψ (R q)) z = -langevinTransportOp U ψ (R z) := by
    dsimp only [langevinTransportOp]
    rw [hf_comp z, ContinuousLinearMap.comp_apply]
    have hvec : L_flip (z.2, -gradient U z.1) = -((-z.2), -gradient U z.1) := by
      ext <;> simp [L_flip]
    rw [hvec, map_neg]
  have hdrift : fderiv ℝ (fun q => ψ (R q)) z (0, z.2) = fderiv ℝ ψ (R z) (0, -z.2) := by
    rw [hf_comp z, ContinuousLinearMap.comp_apply]
    have hvec : L_flip (0, z.2) = (0, -z.2) := by ext <;> simp [L_flip]
    rw [hvec]
  have hLap : phaseVelLaplacian (fun q => ψ (R q)) z = phaseVelLaplacian ψ (R z) := by
    dsimp only [phaseVelLaplacian]
    refine Finset.sum_congr rfl fun i _ => ?_
    let ei : P := (0, EuclideanSpace.single i (1 : ℝ))
    have hfn : (fun q : P => fderiv ℝ (fun p => ψ (R p)) q ei) =
        fun q : P => -(fun p => fderiv ℝ ψ p ei) (R q) := by
      funext q
      rw [hf_comp q, ContinuousLinearMap.comp_apply]
      have hvec : L_flip ei = -ei := by ext <;> simp [L_flip, ei]
      rw [hvec, map_neg]
    have hdiff_s : DifferentiableAt ℝ (fun p : P => fderiv ℝ ψ p ei) (R z) :=
      (((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero) (R z)
    have hd : HasFDerivAt (fun q : P => -(fun p => fderiv ℝ ψ p ei) (R q))
        (-((fderiv ℝ (fun p => fderiv ℝ ψ p ei) (R z)).comp L_flip)) z :=
      (hdiff_s.hasFDerivAt.comp z (hR_fderiv z)).neg
    rw [hfn, hd.fderiv, neg_apply, ContinuousLinearMap.comp_apply]
    have hvec : L_flip ei = -ei := by ext <;> simp [L_flip, ei]
    rw [hvec, map_neg, neg_neg]
  dsimp only [langevinObservableGen, langevinDensityGen, langevinOUOp]
  rw [hLa, hdrift, hLap]

private lemma langevinObservableGen_zero (U : V → ℝ) (γ : ℝ) (z : P) :
    langevinObservableGen U γ (0 : P → ℝ) z = 0 := by
  have h := langevinObservableGen_comp_velNeg U γ (ψ := (0 : P → ℝ))
    (contDiff_zero_fun (E := P) (F := ℝ)) z
  change langevinObservableGen U γ (0 : P → ℝ) z =
    langevinDensityGen U γ (0 : P → ℝ) (z.1, -z.2) at h
  rwa [langevinDensityGen_zero] at h

private lemma langevinObservableGen_add (U : V → ℝ) (γ : ℝ) {φ₁ φ₂ : P → ℝ}
    (h₁ : ContDiff ℝ 2 φ₁) (h₂ : ContDiff ℝ 2 φ₂) (z : P) :
    langevinObservableGen U γ (fun q => φ₁ q + φ₂ q) z =
      langevinObservableGen U γ φ₁ z + langevinObservableGen U γ φ₂ z := by
  have hR_cd : ContDiff ℝ ∞ (fun q : P => (q.1, -q.2)) :=
    contDiff_fst.prodMk contDiff_snd.neg
  have h1 : ContDiff ℝ 2 (fun q : P => φ₁ (q.1, -q.2)) := h₁.comp (hR_cd.of_le (by norm_num))
  have h2 : ContDiff ℝ 2 (fun q : P => φ₂ (q.1, -q.2)) := h₂.comp (hR_cd.of_le (by norm_num))
  have hrw (ψ : P → ℝ) (hψ : ContDiff ℝ 2 ψ) :
      langevinObservableGen U γ ψ z = langevinDensityGen U γ (fun q => ψ (q.1, -q.2)) (z.1, -z.2) := by
    have heq := langevinObservableGen_comp_velNeg U γ (hψ.comp (hR_cd.of_le (by norm_num))) z
    change langevinObservableGen U γ (fun q => (fun p => ψ (p.1, -p.2)) (q.1, -q.2)) z =
      langevinDensityGen U γ (fun q => ψ (q.1, -q.2)) (z.1, -z.2) at heq
    have hid : (fun q : P => (fun p : P => ψ (p.1, -p.2)) (q.1, -q.2)) = ψ := by
      funext q; simp only [neg_neg]
    rwa [hid] at heq
  rw [hrw _ (h₁.add h₂), hrw _ h₁, hrw _ h₂]
  have hsum : (fun q : P => φ₁ (q.1, -q.2) + φ₂ (q.1, -q.2)) =
      fun q : P => (fun p => φ₁ (p.1, -p.2)) q + (fun p => φ₂ (p.1, -p.2)) q := rfl
  rw [hsum, langevinDensityGen_add U γ h1 h2 (z.1, -z.2)]

private lemma langevinObservableGen_smul (U : V → ℝ) (γ c : ℝ) {φ : P → ℝ}
    (hφ : ContDiff ℝ 2 φ) (z : P) :
    langevinObservableGen U γ (fun q => c * φ q) z = c * langevinObservableGen U γ φ z := by
  have hR_cd : ContDiff ℝ ∞ (fun q : P => (q.1, -q.2)) :=
    contDiff_fst.prodMk contDiff_snd.neg
  have h1 : ContDiff ℝ 2 (fun q : P => φ (q.1, -q.2)) := hφ.comp (hR_cd.of_le (by norm_num))
  have hrw (ψ : P → ℝ) (hψ : ContDiff ℝ 2 ψ) :
      langevinObservableGen U γ ψ z = langevinDensityGen U γ (fun q => ψ (q.1, -q.2)) (z.1, -z.2) := by
    have heq := langevinObservableGen_comp_velNeg U γ (hψ.comp (hR_cd.of_le (by norm_num))) z
    change langevinObservableGen U γ (fun q => (fun p => ψ (p.1, -p.2)) (q.1, -q.2)) z =
      langevinDensityGen U γ (fun q => ψ (q.1, -q.2)) (z.1, -z.2) at heq
    have hid : (fun q : P => (fun p : P => ψ (p.1, -p.2)) (q.1, -q.2)) = ψ := by
      funext q; simp only [neg_neg]
    rwa [hid] at heq
  rw [hrw _ (contDiff_const.mul hφ), hrw _ hφ, langevinDensityGen_smul U γ c h1 (z.1, -z.2)]

/-- `L²(μ)` membership and dissipativity for the observable generator `L₀ = L_a + γ L_s`. -/
theorem memLp_langevinObservableGen_and_dissipative
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    MemLp φ 2 μ ∧
      MemLp (langevinObservableGen U γ φ) 2 μ ∧
      (∫ z, (lam * φ z) ^ 2 ∂μ) ≤ ∫ z, (lam * φ z - langevinObservableGen U γ φ z) ^ 2 ∂μ := by
  intro μ
  have hR_mp := measurePreserving_velNeg_gibbsProd U hZ
  have hR_cd : ContDiff ℝ 2 (fun q : P => (q.1, -q.2)) :=
    contDiff_fst.prodMk contDiff_snd.neg
  let R_homeo : P ≃ₜ P := Homeomorph.prodCongr (Homeomorph.refl V) (Homeomorph.neg V)
  let ψ : P → ℝ := fun q => φ (q.1, -q.2)
  have hψ_cd : ContDiff ℝ 2 ψ := hφ.comp hR_cd
  have hψ_supp : HasCompactSupport ψ := hφ_supp.comp_homeomorph R_homeo
  obtain ⟨hψ_mem, hAψ_mem, hdiss⟩ :=
    memLp_langevinDensityGen_and_dissipative U hU hZ γ hγ lam hlam hψ_cd hψ_supp
  have hLφ_eq : langevinObservableGen U γ φ = fun z => langevinDensityGen U γ ψ (z.1, -z.2) :=
    funext fun z => by
      have heq := langevinObservableGen_comp_velNeg U γ hψ_cd z
      have hid : (fun q : P => ψ (q.1, -q.2)) = φ := funext fun q => by simp only [ψ, neg_neg]
      rwa [hid] at heq
  have hφ_mem : MemLp φ 2 μ := by
    have hcomp := hψ_mem.comp_measurePreserving hR_mp
    simpa only [Function.comp_def, ψ, neg_neg] using hcomp
  have hLφ_mem : MemLp (langevinObservableGen U γ φ) 2 μ := by
    rw [hLφ_eq]
    exact hAψ_mem.comp_measurePreserving hR_mp
  refine ⟨hφ_mem, hLφ_mem, ?_⟩
  have h1 : (∫ z, (lam * φ z) ^ 2 ∂μ) = ∫ z, (lam * ψ z) ^ 2 ∂μ := by
    have hmp := hR_mp.integral_comp (MeasurableEquiv.prodCongr (MeasurableEquiv.refl V)
      (MeasurableEquiv.neg V)).measurableEmbedding (fun q => (lam * ψ q) ^ 2)
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans hmp
    simp only [ψ, neg_neg]
  have h2 : (∫ z, (lam * φ z - langevinObservableGen U γ φ z) ^ 2 ∂μ) =
      ∫ z, (lam * ψ z - langevinDensityGen U γ ψ z) ^ 2 ∂μ := by
    have hmp := hR_mp.integral_comp (MeasurableEquiv.prodCongr (MeasurableEquiv.refl V)
      (MeasurableEquiv.neg V)).measurableEmbedding
      (fun q => (lam * ψ q - langevinDensityGen U γ ψ q) ^ 2)
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans hmp
    rw [hLφ_eq]
    simp only [ψ, neg_neg]
  rw [h1, h2]
  exact hdiss

/-- The range of `λ I - L₀` on `C_c^∞(P)` as an explicit `ℝ`-submodule of `L²(μ)`. -/
def langevinObservableRangeSubmodule
    (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ lam : ℝ) :
    Submodule ℝ (Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) where
  carrier := { g | ∃ (φ : P → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
    (hg : MemLp (fun z => lam * φ z - langevinObservableGen U γ φ z) 2
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))), g = hg.toLp _ }
  zero_mem' := by
    have hpoint : (0 : P → ℝ) =ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)]
        fun z => lam * (0 : P → ℝ) z - langevinObservableGen U γ 0 z :=
      Eventually.of_forall fun z => by simp [langevinObservableGen_zero]
    have h0 : MemLp (fun z => lam * (0 : P → ℝ) z - langevinObservableGen U γ 0 z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) :=
      MemLp.zero.ae_eq hpoint
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, h0, Lp.ext ?_⟩
    exact (Lp.coeFn_zero ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))).trans
      (hpoint.trans (MemLp.coeFn_toLp h0).symm)
  add_mem' := by
    rintro g₁ g₂ ⟨φ₁, hφ₁, hsupp₁, hg₁, rfl⟩ ⟨φ₂, hφ₂, hsupp₂, hg₂, rfl⟩
    have hsum_mem : MemLp (fun z => lam * (φ₁ z + φ₂ z) - langevinObservableGen U γ (fun q => φ₁ q + φ₂ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg₁.add hg₂).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.add_apply, langevinObservableGen_add U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => φ₁ z + φ₂ z, hφ₁.add hφ₂, hsupp₁.add hsupp₂, hsum_mem, Lp.ext ?_⟩
    filter_upwards [hsum_mem.coeFn_toLp, Lp.coeFn_add (hg₁.toLp _) (hg₂.toLp _),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with z h0 h1 h2 h3
    rw [h0, h1, Pi.add_apply, h2, h3,
      langevinObservableGen_add U γ (hφ₁.of_le (by norm_num)) (hφ₂.of_le (by norm_num)) z]
    ring
  smul_mem' := by
    rintro c g ⟨φ, hφ, hsupp, hg, rfl⟩
    have hsmul_mem : MemLp (fun z => lam * (c * φ z) - langevinObservableGen U γ (fun q => c * φ q) z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)) := by
      refine (hg.const_smul c).ae_eq (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, langevinObservableGen_smul U γ c (hφ.of_le (by norm_num)) z]
      ring
    refine ⟨fun z => c * φ z, contDiff_const.mul hφ, hsupp.comp_left (mul_zero c), hsmul_mem, Lp.ext ?_⟩
    filter_upwards [hsmul_mem.coeFn_toLp, Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp] with z h0 h1 h2
    rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2,
      langevinObservableGen_smul U γ c (hφ.of_le (by norm_num)) z]
    ring

/-- Range density of `λ I - L₀` on `C_c^∞(P)` in `L²(μ)` (`λ > 0`, `γ ≥ 0`) under a uniform
Hessian lower bound on `U`. -/
theorem dense_range_sub_langevinObservableGen
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp (fun z => lam * φ z - langevinObservableGen U γ φ z) 2
        ((gibbsMeasure volume U hZ).prod (stdGaussian V)),
        ‖hmem.toLp _ - g‖ < ε := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let S := langevinObservableRangeSubmodule U hU hZ γ lam
  have hR_mp := measurePreserving_velNeg_gibbsProd U hZ
  have hR_cd : ContDiff ℝ ∞ (fun q : P => (q.1, -q.2)) :=
    contDiff_fst.prodMk contDiff_snd.neg
  let R_homeo : P ≃ₜ P := Homeomorph.prodCongr (Homeomorph.refl V) (Homeomorph.neg V)
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    let u : P → ℝ := fun z => (v : P → ℝ) (z.1, -z.2)
    have hu_mem : MemLp u 2 μ := (Lp.memLp v).comp_measurePreserving hR_mp
    have horth : ∀ (φ : P → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, (lam * φ z - langevinDensityGen U γ φ z) * u z ∂μ) = 0 := by
      intro φ hφ hφ_supp
      let ψ : P → ℝ := fun q => φ (q.1, -q.2)
      have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp hR_cd
      have hψ_supp : HasCompactSupport ψ := hφ_supp.comp_homeomorph R_homeo
      obtain ⟨hψ_mem, hLψ_mem, _⟩ :=
        memLp_langevinObservableGen_and_dissipative U hU hZ γ hγ lam hlam (hψ_cd.of_le (by norm_num)) hψ_supp
      have hdiff_mem : MemLp (fun z => lam * ψ z - langevinObservableGen U γ ψ z) 2 μ :=
        (hψ_mem.const_mul lam).sub hLψ_mem
      have hmem_S : hdiff_mem.toLp _ ∈ S := ⟨ψ, hψ_cd, hψ_supp, hdiff_mem, rfl⟩
      have h0 := hv _ hmem_S
      rw [MeasureTheory.L2.inner_def] at h0
      have hobs_int0 : (∫ q, (lam * ψ q - langevinObservableGen U γ ψ q) * (v : P → ℝ) q ∂μ) = 0 := by
        refine (integral_congr_ae ?_).trans h0
        filter_upwards [hdiff_mem.coeFn_toLp] with q hq
        rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]
      have hmp := hR_mp.integral_comp
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl V) (MeasurableEquiv.neg V)).measurableEmbedding
        (fun q => (lam * ψ q - langevinObservableGen U γ ψ q) * (v : P → ℝ) q)
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (hmp.trans hobs_int0)
      have hcomp := langevinObservableGen_comp_velNeg U γ (hφ.of_le (by norm_num)) (z.1, -z.2)
      change langevinObservableGen U γ ψ (z.1, -z.2) =
        langevinDensityGen U γ φ ((z.1, -z.2).1, -(z.1, -z.2).2) at hcomp
      simp only [neg_neg] at hcomp
      dsimp only [ψ, u]
      rw [hcomp, neg_neg]
    have hu0 := eq_zero_of_orthogonal_sub_langevinDensityGen U hU hZ hK γ hγ lam hlam hu_mem horth
    have hv0 : (v : P → ℝ) =ᵐ[μ] 0 := by
      have hu_eq : (v : P → ℝ) = u ∘ (fun q : P => (q.1, -q.2)) :=
        funext fun q => by simp [u]
      rw [hu_eq]
      exact hR_mp.quasiMeasurePreserving.ae_eq_comp hu0
    exact Lp.ext (hv0.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  have hclosure : S.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff (K := S)).mpr hbot
  have hdense : Dense (S : Set (Lp ℝ 2 μ)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top).mpr hclosure
  rw [Metric.dense_iff] at hdense
  obtain ⟨y, hy_ball, hy_mem⟩ := hdense g ε hε
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  rcases hy_mem with ⟨φ, hφ, hφ_supp, hmem, rfl⟩
  exact ⟨φ, hφ, hφ_supp, hmem, hy_ball⟩

end EssentialMDissipativity

end SpaceTimeHWI.Kinetic

end
