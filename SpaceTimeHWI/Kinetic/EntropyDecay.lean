/-
Li--Lu, arXiv:2611.04831v2, Section 6.2 (`prop:entropy-drop` and `cor:decay`):
Interval entropy contraction under semiconvexity + Talagrand T₂(ρ),
cubic short-time decay, and exponential long-time decay at the kinetic scale.
-/
module

public import SpaceTimeHWI.Kinetic.KineticEVI
public import SpaceTimeHWI.Probability.StrongConvexTalagrand
public import SpaceTimeHWI.Algebra.IntervalCoefficient
public import SpaceTimeHWI.Analysis.TimeCutoff
public import SpaceTimeHWI.Kinetic.SpaceTimeHWI
import SpaceTimeHWI.Kinetic.CurveDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy decay under semiconvexity (Proposition 6.2 and Corollary 6.3)

Formalizes Section 6.2 of Li--Lu (`arXiv:2611.04831v2`):

1. `langevin_entropy_drop` (**Proposition 6.2**, `prop:entropy-drop`):
   Under `∇²U ⪰ K I` (`K ≤ 0`), spatial `T₂(ρ)`, `α = 1 + K / ρ > 0`, and `μ ∈ P₂(ℝ^{2d})`,
   for every `γ > 0`, `τ > 0`, and finite-entropy density `f`,
   `Ent_μ(P_τ^* f) ≤ (1 - c * intervalCoefficient α ρ γ τ) * Ent_μ(f)`.
2. `langevin_entropy_decay` (**Corollary 6.3**, `cor:decay`):
   for every `γ > 0` and `t ≥ 0`,
   `Ent_μ(P_t^* f) ≤ exp (-c α² min(ρ γ t³, γ t, ρ t / γ)) * Ent_μ(f)`.
3. `langevin_entropy_decay_balanced_friction`: choice `γ = √ρ` yielding kinetic time scale
   `min((√ρ t)³, √ρ t)`.
4. `langevin_entropy_decay_convex`: convex specialization `K = 0`, `α = 1`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section EntropyDecaySection

private lemma gibbs_spatial_second_moment_lt_top
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖x‖ ^ 2) ∂(gibbsMeasure volume U hZ)) < ⊤ := by
  let μ_X := gibbsMeasure volume U hZ
  have hfst : μ_X = (μ_X.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).fst :=
    (Measure.fst_prod (μ := μ_X) (ν := stdGaussian (EuclideanSpace ℝ (Fin d)))).symm
  change (∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖x‖ ^ 2) ∂μ_X) < ⊤
  rw [hfst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

private lemma neg_add_le_to_le {a b c : ℝ} (h : -a + b ≤ c) : b ≤ c + a := by linarith

/-- Purely real algebraic step for Proposition 6.2: from the integrated comparison bound and
Cauchy--Schwarz for the time cutoff, Young's inequality and the four-term interval minimum
yield `Hτ ≤ (1 - c * intervalCoefficient α ρ γ τ) * H0`. -/
private lemma entropy_drop_algebra
    {H0 Hτ Δ α ρ γ τ C₁ c W_cs : ℝ}
    (hH0_nn : 0 ≤ H0) (hΔ_nn : 0 ≤ Δ) (hHτ_eq : Hτ = H0 - Δ)
    (hα : 0 < α) (hρ : 0 < ρ) (hγ : 0 < γ) (hτ : 0 < τ)
    (hC₁_ge1 : 1 ≤ C₁) (hc_def : c = 1 / (13 * C₁))
    (hW_cs : W_cs ≤ Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) *
      Real.sqrt ((2 / (ρ * γ)) * H0 * Δ))
    (h_int : α * Hτ ≤ (3 * C₁ / (2 * γ * τ)) * Δ + W_cs) :
    Hτ ≤ (1 - c * intervalCoefficient α ρ γ τ) * H0 := by
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let X : ℝ := (4 * C₁ / (ρ * γ)) * (1 / τ ^ 3 + γ ^ 2 / τ) * Δ
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have ha_nn : 0 ≤ 2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ) := by positivity
  have hb_nn : 0 ≤ (2 / (ρ * γ)) * Δ := by positivity
  have hprod_eq : Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) *
      Real.sqrt ((2 / (ρ * γ)) * H0 * Δ) = Real.sqrt H0 * Real.sqrt X := by
    calc
      Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) * Real.sqrt ((2 / (ρ * γ)) * H0 * Δ)
          = Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) *
              (Real.sqrt H0 * Real.sqrt ((2 / (ρ * γ)) * Δ)) := by
            rw [show (2 / (ρ * γ)) * H0 * Δ = H0 * ((2 / (ρ * γ)) * Δ) by ring,
              Real.sqrt_mul hH0_nn]
      _ = Real.sqrt H0 * (Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) *
            Real.sqrt ((2 / (ρ * γ)) * Δ)) := by ring
      _ = Real.sqrt H0 * Real.sqrt X := by
          rw [← Real.sqrt_mul ha_nn]
          congr 2
          dsimp only [X]
          ring
  have hyoung : Real.sqrt H0 * Real.sqrt X ≤ (α / 2) * H0 + (1 / (2 * α)) * X := by
    have hsq : 0 ≤ (Real.sqrt α * Real.sqrt H0 - (1 / Real.sqrt α) * Real.sqrt X) ^ 2 := sq_nonneg _
    have ha_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have ha_sq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    have hH0_sq : Real.sqrt H0 ^ 2 = H0 := Real.sq_sqrt hH0_nn
    have hX_sq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_nn
    have hexp : (Real.sqrt α * Real.sqrt H0 - (1 / Real.sqrt α) * Real.sqrt X) ^ 2 =
        α * H0 + (1 / α) * X - 2 * (Real.sqrt H0 * Real.sqrt X) := by
      calc
        (Real.sqrt α * Real.sqrt H0 - (1 / Real.sqrt α) * Real.sqrt X) ^ 2
            = (Real.sqrt α * Real.sqrt α) * Real.sqrt H0 ^ 2 +
                (1 / (Real.sqrt α * Real.sqrt α)) * Real.sqrt X ^ 2 -
                2 * (Real.sqrt α * (1 / Real.sqrt α)) * (Real.sqrt H0 * Real.sqrt X) := by ring
        _ = α * H0 + (1 / α) * X - 2 * (Real.sqrt H0 * Real.sqrt X) := by
          rw [ha_sq, hH0_sq, hX_sq, mul_one_div_cancel ha_pos.ne', mul_one]
    have h2xy : 2 * (Real.sqrt H0 * Real.sqrt X) ≤ α * H0 + (1 / α) * X := by linarith
    calc
      Real.sqrt H0 * Real.sqrt X = (1 / 2 : ℝ) * (2 * (Real.sqrt H0 * Real.sqrt X)) := by ring
      _ ≤ (1 / 2 : ℝ) * (α * H0 + (1 / α) * X) :=
        mul_le_mul_of_nonneg_left h2xy (by norm_num)
      _ = (α / 2) * H0 + (1 / (2 * α)) * X := by ring
  have hW_bd : W_cs ≤ (α / 2) * H0 + (1 / (2 * α)) * X :=
    hW_cs.trans (hprod_eq ▸ hyoung)
  have h_half_H0 : (α / 2) * H0 ≤ (α + 3 * C₁ / (2 * γ * τ)) * Δ + (1 / (2 * α)) * X := by
    have h1 : α * H0 = α * Hτ + α * Δ := by rw [hHτ_eq]; ring
    linarith
  have h_H0_bd : H0 ≤ (2 + 3 * C₁ / (α * γ * τ) +
      4 * C₁ / (α ^ 2 * ρ * γ * τ ^ 3) + 4 * C₁ * γ / (α ^ 2 * ρ * τ)) * Δ := by
    have hdiv := mul_le_mul_of_nonneg_left h_half_H0 (by positivity : 0 ≤ 2 / α)
    have hlhs : (2 / α) * ((α / 2) * H0) = H0 := by field_simp [hα.ne']
    have hrhs : (2 / α) * ((α + 3 * C₁ / (2 * γ * τ)) * Δ + (1 / (2 * α)) * X) =
        (2 + 3 * C₁ / (α * γ * τ) +
          4 * C₁ / (α ^ 2 * ρ * γ * τ ^ 3) + 4 * C₁ * γ / (α ^ 2 * ρ * τ)) * Δ := by
      dsimp only [X]
      field_simp [hα.ne', hρ.ne', hγ.ne', hτ.ne']
      ring
    linarith
  let m : ℝ := intervalCoefficient α ρ γ τ
  have hm_pos : 0 < m := intervalCoefficient_pos hα hρ hγ hτ
  have hm_le_1 : m ≤ 1 := intervalCoefficient_le_one α ρ γ τ
  have hm_le_2 : m ≤ α * γ * τ := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le_3 : m ≤ α ^ 2 * ρ * γ * τ ^ 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_le_4 : m ≤ α ^ 2 * ρ * τ / γ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbr_le : 2 + 3 * C₁ / (α * γ * τ) + 4 * C₁ / (α ^ 2 * ρ * γ * τ ^ 3) +
      4 * C₁ * γ / (α ^ 2 * ρ * τ) ≤ 13 * C₁ / m := by
    have h1 : 2 ≤ 2 * C₁ / m := by
      rw [le_div_iff₀ hm_pos]
      nlinarith [hC₁_ge1, hm_le_1]
    have h2 : 3 * C₁ / (α * γ * τ) ≤ 3 * C₁ / m :=
      div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_2
    have h3 : 4 * C₁ / (α ^ 2 * ρ * γ * τ ^ 3) ≤ 4 * C₁ / m :=
      div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_3
    have h4 : 4 * C₁ * γ / (α ^ 2 * ρ * τ) ≤ 4 * C₁ / m := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have hm4 : m * γ ≤ α ^ 2 * ρ * τ := (le_div_iff₀ hγ).mp hm_le_4
      calc
        4 * C₁ * γ * m = 4 * C₁ * (m * γ) := by ring
        _ ≤ 4 * C₁ * (α ^ 2 * ρ * τ) :=
          mul_le_mul_of_nonneg_left hm4 (by positivity)
    have hsum : 2 * C₁ / m + 3 * C₁ / m + 4 * C₁ / m + 4 * C₁ / m = 13 * C₁ / m := by ring
    linarith [h1, h2, h3, h4, hsum]
  have hH0_le : H0 ≤ (13 * C₁ / m) * Δ :=
    h_H0_bd.trans (mul_le_mul_of_nonneg_right hbr_le hΔ_nn)
  have hcm_pos : 0 < c * m := by
    rw [hc_def]; exact mul_pos (by positivity) hm_pos
  have h_mul := mul_le_mul_of_nonneg_left hH0_le hcm_pos.le
  have hsimp : (c * m) * ((13 * C₁ / m) * Δ) = Δ := by
    rw [hc_def]
    field_simp [hC₁_pos.ne', hm_pos.ne']
  change Hτ ≤ (1 - c * m) * H0
  linarith [h_mul, hsimp, hHτ_eq]

private lemma langevin_fisher_lt_top_ae
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
    {γ : ℝ} (hγ : 0 < γ) {τ : ℝ} (hτ : 0 < τ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
      (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
    (hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
    (hinitial2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))) < ⊤)
    (hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
      (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤) :
    let g : Icc (0 : ℝ) τ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s z =>
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : _ → ℝ) z
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      velocityFisherInformation U hZ (g (projIcc 0 τ hτ.le t))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 f).trans hf1) < ⊤ := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let μ : Measure P := μ_X.prod (stdGaussian V)
  let τ_meas : Measure ℝ := volume.restrict (Ioo 0 τ)
  let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1
  let g : Icc (0 : ℝ) τ → P → ℝ := fun s z =>
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z
  have hbal := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
    U hU hZ hK hμ2 hγ hτ.le f hf0 hf1 hinitial2 hH0
  obtain ⟨_, _, _, ⟨H, hH_sm, hH_mem, hH_wg, _⟩, _, _, _, _, _⟩ := hbal
  let κ_cur := probabilityCurveKernel hτ.le ν
  let f_joint : ℝ × P → ℝ := fun p => (κ_cur.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  have hg0_s : ∀ s : Icc (0 : ℝ) τ, ∀ᵐ z ∂μ, 0 ≤ g s z := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s.1 hf0
  have hmass_s : ∀ s : Icc (0 : ℝ) τ, (∫ z, g s z ∂μ) = 1 := fun s => by
    dsimp only [g]; rw [integral_langevinDensitySemigroupL1, hf1]
  have hν_s : ∀ s : Icc (0 : ℝ) τ,
      (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)) := fun s =>
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hτ.le f hf0 hf1 s
  have hrn := narrow_curve_joint_density hτ.le ν μ g hg0_s hmass_s hν_s
  have hagree (t : ℝ) : (fun z => f_joint (t, z)) =ᵐ[μ] g (projIcc 0 τ hτ.le t) :=
    kernel_density_ae_eq_of_withDensity κ_cur μ t
      (integrable_of_integral_eq_one (hmass_s (projIcc 0 τ hτ.le t))).aemeasurable
      (hg0_s (projIcc 0 τ hτ.le t)) (hν_s (projIcc 0 τ hτ.le t))
  have hH_sq_int : Integrable (fun p : ℝ × P => ‖H p‖ ^ 2) (τ_meas.prod μ) :=
    (memLp_two_iff_integrable_sq hH_mem.norm.aestronglyMeasurable).mp hH_mem.norm
  have hH_en_lt : (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ_meas) < ⊤ := by
    have hm0 : Measurable fun p : ℝ × P => ENNReal.ofReal (‖H p‖ ^ 2) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have hm_t : (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ_meas) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ_meas.prod μ := by
      calc
        (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ_meas)
            = ∫⁻ t, ∫⁻ z, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ_meas :=
              lintegral_congr fun t => (lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)).symm
        _ = ∫⁻ p, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2) ∂τ_meas.prod μ :=
              (lintegral_prod _ (measurable_const.mul hm0).aemeasurable).symm
        _ = (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ_meas.prod μ :=
              lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)
    have h_prod_lt : (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ_meas.prod μ) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    rw [hm_t]
    exact ENNReal.mul_lt_top (by simp) h_prod_lt
  have hH_aem : AEMeasurable
      (fun t : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) τ_meas :=
    (measurable_const.mul
      ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
  have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
  filter_upwards [hH_wg, hH_lt_ae] with t ht_wg ht_lt
  have hf_t_nn : ∀ z, 0 ≤ f_joint (t, z) := fun z => hrn.2.1 (t, z)
  have hf_t_mass : (∫ z, f_joint (t, z) ∂μ) = 1 := (hrn.2.2.1 t).2.1
  have hcongr := velocityFisherInformation_congr_ae U hZ (g (projIcc 0 τ hτ.le t))
    (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 hf0)
    ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 f).trans hf1) hU
    (Eventually.of_forall hf_t_nn) hf_t_mass (hagree t).symm
  have heq := velocityFisherInformation_eq_lintegral U hZ _
    (Eventually.of_forall hf_t_nn) hf_t_mass ht_wg
  rw [hcongr, heq]
  exact ht_lt

private lemma langevin_current_sq_integral_le
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
          (gibbsMeasure volume U hZ))
    {γ : ℝ} (hγ : 0 < γ) {τ : ℝ} (hτ : 0 < τ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
      (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
    (hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
    (hinitial2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))) < ⊤)
    (hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
      (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (T_opt : Icc 0 τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT_meas : ∀ t : Icc 0 τ, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 τ,
      (((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))).map (T_opt t) = gibbsMeasure volume U hZ)
    (hT_opt : ∀ t : Icc 0 τ,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x (T_opt t x) ^ (2 : ℝ)
        ∂((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst)
          ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩)
    (hC_cont : Continuous fun t : Icc 0 τ =>
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ⟪z.2, z.1 - T_opt t z.1⟫
        ∂(langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t :
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (hkl_all : ∀ t : Icc 0 τ,
      klDiv (langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ ∧
      klDiv (((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
        (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1
    let C_ext : ℝ → ℝ := fun t =>
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪z.2, z.1 - T_opt (projIcc 0 τ hτ.le t) z.1⟫ ∂(ν (projIcc 0 τ hτ.le t) : _)
    let H0 : ℝ := (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal
    let Hτ : ℝ := (klDiv (μ.withDensity fun z => ENNReal.ofReal
      ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : _ → ℝ) z)) μ).toReal
    IntegrableOn (fun t => (C_ext t) ^ 2) (Ioo 0 τ) volume ∧
      (∫ t in Ioo 0 τ, (C_ext t) ^ 2) ≤ (2 / (ρ * γ)) * H0 * (H0 - Hτ) := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let μ : Measure P := μ_X.prod (stdGaussian V)
  let τ_meas : Measure ℝ := volume.restrict (Ioo 0 τ)
  let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1
  let g : Icc (0 : ℝ) τ → P → ℝ := fun s z =>
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z
  let C_ext : ℝ → ℝ := fun t =>
    ∫ z : P, ⟪z.2, z.1 - T_opt (projIcc 0 τ hτ.le t) z.1⟫ ∂(ν (projIcc 0 τ hτ.le t) : Measure P)
  let I_v : ℝ → ℝ := fun t =>
    (velocityFisherInformation U hZ (g (projIcc 0 τ hτ.le t))
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 f).trans hf1)).toReal
  let H0 : ℝ := (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ).toReal
  let Hτ : ℝ := (klDiv (μ.withDensity fun z => ENNReal.ofReal
    ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : P → ℝ) z)) μ).toReal
  let Δ : ℝ := H0 - Hτ
  have hbal := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
    U hU hZ hK hμ2 hγ hτ.le f hf0 hf1 hinitial2 hH0
  obtain ⟨_, _, _, _, _, _, hFisher_ii, h_real_bal, _⟩ := hbal
  have hFisher_lt_ae := langevin_fisher_lt_top_ae U hU hZ hK hμ2 hγ hτ f hf0 hf1 hinitial2 hH0
  have hC_sq_int : IntegrableOn (fun t => (C_ext t) ^ 2) (Ioo 0 τ) volume :=
    ((hC_cont.comp continuous_projIcc).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hν0_eq : (ν ⟨0, ⟨le_rfl, hτ.le⟩⟩ : Measure P) =
      μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)) := by
    rw [langevinProbabilityCurve_apply_coe]
    congr 1; funext z
    rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
  have hντ_eq : (ν ⟨τ, ⟨hτ.le, le_rfl⟩⟩ : Measure P) =
      μ.withDensity (fun z =>
        ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : P → ℝ) z)) :=
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hτ.le f hf0 hf1 ⟨τ, ⟨hτ.le, le_rfl⟩⟩
  have hΔ_eq : Δ = γ * ∫ r in Ioo 0 τ, I_v r := by
    have hb := h_real_bal 0 ⟨le_rfl, hτ.le⟩ τ ⟨hτ.le, le_rfl⟩ hτ.le
    rw [projIcc_of_mem hτ.le ⟨le_rfl, hτ.le⟩, projIcc_of_mem hτ.le ⟨hτ.le, le_rfl⟩,
      hν0_eq, hντ_eq] at hb
    change Hτ + γ * (∫ r in (0 : ℝ)..τ, I_v r) = H0 at hb
    rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo] at hb
    dsimp only [Δ]; linarith
  have hν_s : ∀ s : Icc (0 : ℝ) τ,
      (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)) := fun s =>
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hτ.le f hf0 hf1 s
  have hg0_s : ∀ s : Icc (0 : ℝ) τ, ∀ᵐ z ∂μ, 0 ≤ g s z := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s.1 hf0
  have hmass_s : ∀ s : Icc (0 : ℝ) τ, (∫ z, g s z ∂μ) = 1 := fun s => by
    dsimp only [g]; rw [integral_langevinDensitySemigroupL1, hf1]
  have hC_sq_ae : (fun t => (C_ext t) ^ 2) ≤ᵐ[τ_meas] fun t => ((2 / ρ) * H0) * I_v t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hFisher_lt_ae] with t ht hIt
    let s := projIcc 0 τ hτ.le t
    have hcur := abs_current_sq_le_two_div_rho_mul_spatial_entropy_mul_fisher_of_talagrand
      hZ hρ hT2 (hg0_s s) (hmass_s s) (hν_s s) (hkl_all s).1.lt_top hIt (hT_meas s) (hT_push s) (hT_opt s)
    have hfst : ((ν s : Measure P).fst) = ((ν s).map Prod.fst : ProbabilityMeasure V) := rfl
    rw [hfst] at hcur
    have hHx_le_tot : (klDiv ((ν s).map Prod.fst : Measure V) μ_X).toReal ≤
        (klDiv (ν s : Measure P) μ).toReal := by
      have hsplit := toReal_klDiv_prod_eq_fst_add (μ := μ_X) (κ := stdGaussian V) (hkl_all s).1
      have hnn : 0 ≤ (klDiv (ν s : Measure P) (((ν s : Measure P).fst).prod (stdGaussian V))).toReal :=
        ENNReal.toReal_nonneg
      change (klDiv (ν s : Measure P) μ).toReal =
        (klDiv ((ν s : Measure P).fst) μ_X).toReal +
          (klDiv (ν s : Measure P) (((ν s : Measure P).fst).prod (stdGaussian V))).toReal at hsplit
      rw [hfst] at hsplit hnn
      linarith
    have hHtot_le_0 : (klDiv (ν s : Measure P) μ).toReal ≤ H0 := by
      have hb := h_real_bal 0 ⟨le_rfl, hτ.le⟩ t ⟨ht.1.le, ht.2.le⟩ ht.1.le
      rw [projIcc_of_mem hτ.le ⟨le_rfl, hτ.le⟩, hν0_eq] at hb
      have h_int_nn : 0 ≤ ∫ r in (0 : ℝ)..t, I_v r := by
        rw [intervalIntegral.integral_of_le ht.1.le]
        exact integral_nonneg fun _ => ENNReal.toReal_nonneg
      have hmul_nn : 0 ≤ γ * ∫ r in (0 : ℝ)..t, I_v r := mul_nonneg hγ.le h_int_nn
      dsimp only [s, H0, μ]
      change (klDiv (ν (projIcc 0 τ hτ.le t) : Measure P) μ).toReal +
          γ * (∫ r in (0 : ℝ)..t, I_v r) = H0 at hb
      linarith
    have hHx_le : (klDiv ((ν s).map Prod.fst : Measure V) μ_X).toReal ≤ H0 :=
      hHx_le_tot.trans hHtot_le_0
    have hIv_nn_t : 0 ≤ I_v t := ENNReal.toReal_nonneg
    have hmul_hx : (2 / ρ) * (klDiv ((ν s).map Prod.fst : Measure V) μ_X).toReal * I_v t ≤
        ((2 / ρ) * H0) * I_v t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHx_le (by positivity)) hIv_nn_t
    exact hcur.trans hmul_hx
  have hI_v_int : IntegrableOn I_v (Ioo 0 τ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).1 hFisher_ii
  refine ⟨hC_sq_int, ?_⟩
  calc
    (∫ t in Ioo 0 τ, (C_ext t) ^ 2) ≤ ∫ t in Ioo 0 τ, ((2 / ρ) * H0) * I_v t :=
      integral_mono_ae hC_sq_int (hI_v_int.const_mul _) hC_sq_ae
    _ = ((2 / ρ) * H0) * ∫ t in Ioo 0 τ, I_v t := integral_const_mul _ _
    _ = (2 / (ρ * γ)) * H0 * Δ := by
      rw [hΔ_eq]
      field_simp [hρ.ne', hγ.ne']

private lemma cutoff_weight_sq_integral_le
    {η : ℝ → ℝ} {C₁ γ τ : ℝ} (hη_sm : ContDiff ℝ ∞ η)
    (hη_sq_int : Integrable (fun t => (η t) ^ 2) volume)
    (hη_d_sq_int : Integrable (fun t => (deriv η t) ^ 2) volume)
    (hη_sq_le : (∫ t in Ioo 0 τ, (η t) ^ 2) ≤ C₁ / τ)
    (hη_d_sq_le : (∫ t in Ioo 0 τ, (deriv η t) ^ 2) ≤ C₁ / τ ^ 3) :
    Continuous (fun t => deriv η t - γ * η t) ∧
      IntegrableOn (fun t => (deriv η t - γ * η t) ^ 2) (Ioo 0 τ) volume ∧
      (∫ t in Ioo 0 τ, (deriv η t - γ * η t) ^ 2) ≤ 2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ) := by
  let w : ℝ → ℝ := fun t => deriv η t - γ * η t
  have hw_cont : Continuous w :=
    (hη_sm.continuous_deriv (by norm_num)).sub (continuous_const.mul hη_sm.continuous)
  have hw_sq_int : IntegrableOn (fun t => (w t) ^ 2) (Ioo 0 τ) volume :=
    (hw_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : (fun t => (w t) ^ 2) ≤ fun t => 2 * (deriv η t) ^ 2 + 2 * (γ ^ 2 * (η t) ^ 2) := fun t => by
    dsimp only [w]
    nlinarith [sq_nonneg (deriv η t + γ * η t)]
  have hrhs_int : IntegrableOn (fun t => 2 * (deriv η t) ^ 2 + 2 * (γ ^ 2 * (η t) ^ 2)) (Ioo 0 τ) volume :=
    (hη_d_sq_int.integrableOn.const_mul 2).add ((hη_sq_int.integrableOn.const_mul (γ ^ 2)).const_mul 2)
  refine ⟨hw_cont, hw_sq_int, ?_⟩
  calc
    (∫ t in Ioo 0 τ, (w t) ^ 2) ≤ ∫ t in Ioo 0 τ, (2 * (deriv η t) ^ 2 + 2 * (γ ^ 2 * (η t) ^ 2)) :=
      setIntegral_mono_on hw_sq_int hrhs_int measurableSet_Ioo fun t _ => hpt t
    _ = 2 * (∫ t in Ioo 0 τ, (deriv η t) ^ 2) + 2 * γ ^ 2 * (∫ t in Ioo 0 τ, (η t) ^ 2) := by
      rw [integral_add (hη_d_sq_int.integrableOn.const_mul 2)
        ((hη_sq_int.integrableOn.const_mul (γ ^ 2)).const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    _ ≤ 2 * (C₁ / τ ^ 3) + 2 * γ ^ 2 * (C₁ / τ) :=
      add_le_add (mul_le_mul_of_nonneg_left hη_d_sq_le (by norm_num))
        (mul_le_mul_of_nonneg_left hη_sq_le (by positivity))
    _ = 2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ) := by ring

/-- **Proposition 6.2 (`prop:entropy-drop`) of Li--Lu (`arXiv:2611.04831v2`)**:
under semiconvexity `∇²U ⪰ K I` (`K ≤ 0`), spatial `T₂(ρ)`, `α = 1 + K / ρ > 0`, and
`μ ∈ P₂(ℝ^{2d})`, there is a universal constant `c ∈ (0, 1)` such that for every `γ > 0`,
`τ > 0`, and finite-entropy initial density `f`,
`Ent_μ(P_τ^* f) ≤ (1 - c * min{1, α γ τ, α² ρ γ τ³, α² ρ τ / γ}) Ent_μ(f)`. -/
theorem langevin_entropy_drop :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
        (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
        {K : ℝ} (_hK_le : K ≤ 0)
        (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
        {ρ : ℝ} (_hρ : 0 < ρ)
        (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
            ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
              (gibbsMeasure volume U hZ))
        (_hα : 0 < 1 + K / ρ)
        {γ : ℝ} (hγ : 0 < γ) {τ : ℝ} (_hτ : 0 < τ)
        (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
        (_hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
          (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
        (_hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
        (_hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
          ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤),
        let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        let α : ℝ := 1 + K / ρ
        let δ_τ : ℝ := c * intervalCoefficient α ρ γ τ
        (klDiv (μ.withDensity fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : _ → ℝ) z)) μ).toReal ≤
          (1 - δ_τ) * (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal := by
  obtain ⟨χ, C₀, hC₀_pos, hχ_sm, hχ_supp, hχ_sub, hχ_nn, hχ_int1, hrescale⟩ :=
    exists_uniform_time_cutoff
  let C₁ : ℝ := max C₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₀_le_C₁ : C₀ ≤ C₁ := le_max_left C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let c : ℝ := 1 / (13 * C₁)
  refine ⟨c, by positivity, ?_, ?_⟩
  · dsimp only [c]
    rw [div_lt_one (by positivity)]
    linarith
  intro d U hU hZ hμ2 K hK_le hK ρ hρ hT2 hα γ hγ τ hτ f hf0 hf1 hH0
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
  let μ : Measure P := μ_X.prod (stdGaussian V)
  let α : ℝ := 1 + K / ρ
  have hα_le : α ≤ 1 := by
    have hKρ : K / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hK_le hρ.le
    dsimp only [α]; linarith
  have hμX2_real : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X_pm : Measure V)) < ⊤ :=
    gibbs_spatial_second_moment_lt_top U hZ hμ2
  have hμX2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    have heq : (fun y : V => ‖y‖ₑ ^ (2 : ℝ)) = fun y : V => ENNReal.ofReal (‖y‖ ^ 2) := by
      funext y; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    change (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    rwa [heq]
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤
    simp [klDiv_self]
  let ν₀ : ProbabilityMeasure P :=
    ⟨μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)),
      by
        have h := isProbabilityMeasure_langevin_slice U hU hZ hK γ hγ.le 0 f hf0 hf1
        rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self] at h
        exact h⟩
  have hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z))) < ⊤ :=
    lintegral_phase_norm_sq_lt_top_of_talagrand_klDiv (ν := ν₀) hμX2_real hρ hT2 hH0
  have hbal := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
    U hU hZ hK hμ2 hγ hτ.le f hf0 hf1 hinitial2 hH0
  obtain ⟨_, _, _, _, _, _, hFisher_ii, h_real_bal, _⟩ := hbal
  have hevi := kinetic_evi_on_interval U hU hZ hK hμ2 hγ hτ f hf0 hf1
    hinitial2 hH0 μ_X_pm hμX2 hσ_ent
  obtain ⟨T_opt, hT_opt_all⟩ := hevi.1
  have hT_meas : ∀ t : Icc 0 τ, Measurable (T_opt t) := fun t => (hT_opt_all t).1
  have hT_push : ∀ t : Icc 0 τ,
      (((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst : ProbabilityMeasure V) : Measure V).map
        (T_opt t) = (μ_X_pm : Measure V) := fun t => (hT_opt_all t).2.1
  have hT_opt : ∀ t : Icc 0 τ,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ)
        ∂((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst : ProbabilityMeasure V)) =
        transportCost 2 ((langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1 t).map Prod.fst) μ_X_pm :=
    fun t => (hT_opt_all t).2.2
  have hevi_T := hevi.2 T_opt hT_meas hT_push hT_opt
  obtain ⟨hD_cont, hC_cont, _, _, _, _, hkl_all, hInt_all, hHv_le_Iv, hdist⟩ := hevi_T
  let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hτ.le f hf0 hf1
  let μ_spatial : Icc 0 τ → ProbabilityMeasure V := fun t => (ν t).map Prod.fst
  let D : Icc 0 τ → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) μ_X_pm).toReal
  let D_ext : ℝ → ℝ := fun t => D (projIcc 0 τ hτ.le t)
  let C : Icc 0 τ → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  let C_ext : ℝ → ℝ := fun t => C (projIcc 0 τ hτ.le t)
  let H_tot : Icc 0 τ → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
  let H_x : Icc 0 τ → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
  let H_v : Icc 0 τ → ℝ := fun t => H_tot t - H_x t
  let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 τ hτ.le t)
  let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 τ hτ.le t)
  let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 τ hτ.le t)
  let g : Icc (0 : ℝ) τ → P → ℝ := fun s z =>
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z
  let I_v : ℝ → ℝ := fun t =>
    (velocityFisherInformation U hZ (g (projIcc 0 τ hτ.le t))
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 τ hτ.le t).1 f).trans hf1)).toReal
  let η : ℝ → ℝ := timeRescale τ χ
  obtain ⟨hη_sm, hη_supp, hη_sub, hη_bd, hη_int, hη_int1, hη_sq_int, hη_d_sq_int, hη_sq_bd, hη_d_sq_bd⟩ :=
    hrescale τ hτ
  have hη_cd2 : ContDiff ℝ 2 η := hη_sm.of_le (by simp)
  have hη_nn : ∀ t, 0 ≤ η t := fun t => (hη_bd t).1
  have hη_le : ∀ t, η t ≤ C₁ / τ := fun t =>
    (hη_bd t).2.trans (div_le_div_of_nonneg_right hC₀_le_C₁ hτ.le)
  have hη_sq_le : (∫ t in Ioo 0 τ, (η t) ^ 2) ≤ C₁ / τ :=
    hη_sq_bd.trans (div_le_div_of_nonneg_right hC₀_le_C₁ hτ.le)
  have hη_d_sq_le : (∫ t in Ioo 0 τ, (deriv η t) ^ 2) ≤ C₁ / τ ^ 3 :=
    hη_d_sq_bd.trans (div_le_div_of_nonneg_right hC₀_le_C₁ (pow_nonneg hτ.le 3))
  obtain ⟨_, hcmp1, hcmp_iv⟩ := hdist η hη_cd2 hη_supp hη_sub hη_nn
  change -(∫ t in Ioo 0 τ, C_ext t * deriv η t) +
      γ * (∫ t in Ioo 0 τ, C_ext t * η t) +
      (∫ t in Ioo 0 τ, (H_tot_ext t - (klDiv (μ_X_pm : Measure V) μ_X).toReal + K * D_ext t) * η t) ≤
    ∫ t in Ioo 0 τ, (3 * H_v_ext t) * η t at hcmp1
  change (∫ t in Ioo 0 τ, (3 * H_v_ext t) * η t) ≤
    ∫ t in Ioo 0 τ, ((3 / 2 : ℝ) * I_v t) * η t at hcmp_iv
  have hHσ0 : (klDiv (μ_X_pm : Measure V) μ_X).toReal = 0 := by
    change (klDiv μ_X μ_X).toReal = 0; simp [klDiv_self]
  simp_rw [hHσ0, sub_zero] at hcmp1
  let τ_meas : Measure ℝ := volume.restrict (Ioo 0 τ)
  have : IsFiniteMeasure τ_meas :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hν0_eq : (ν ⟨0, ⟨le_rfl, hτ.le⟩⟩ : Measure P) =
      μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)) := by
    rw [langevinProbabilityCurve_apply_coe]
    congr 1; funext z
    rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
  have hντ_eq : (ν ⟨τ, ⟨hτ.le, le_rfl⟩⟩ : Measure P) =
      μ.withDensity (fun z =>
        ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : P → ℝ) z)) :=
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hτ.le f hf0 hf1 ⟨τ, ⟨hτ.le, le_rfl⟩⟩
  have hp0 : projIcc 0 τ hτ.le 0 = ⟨0, ⟨le_rfl, hτ.le⟩⟩ :=
    projIcc_of_mem hτ.le ⟨le_rfl, hτ.le⟩
  have hpτ : projIcc 0 τ hτ.le τ = ⟨τ, ⟨hτ.le, le_rfl⟩⟩ :=
    projIcc_of_mem hτ.le ⟨hτ.le, le_rfl⟩
  let H0 : ℝ := (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ).toReal
  let Hτ : ℝ := (klDiv (μ.withDensity fun z =>
    ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ f : P → ℝ) z)) μ).toReal
  let Δ : ℝ := H0 - Hτ
  have hH0_eq : H_tot_ext 0 = H0 := by
    dsimp only [H_tot_ext, H_tot, H0]; rw [hp0, hν0_eq]
  have hHτ_eq : H_tot_ext τ = Hτ := by
    dsimp only [H_tot_ext, H_tot, Hτ]; rw [hpτ, hντ_eq]
  have h_bal_0τ : Hτ + γ * (∫ r in Ioo 0 τ, I_v r) = H0 := by
    have hb := h_real_bal 0 ⟨le_rfl, hτ.le⟩ τ ⟨hτ.le, le_rfl⟩ hτ.le
    rw [hp0, hpτ] at hb
    change (klDiv (ν ⟨τ, ⟨hτ.le, le_rfl⟩⟩ : Measure P) μ).toReal +
        γ * (∫ r in (0 : ℝ)..τ, I_v r) =
      (klDiv (ν ⟨0, ⟨le_rfl, hτ.le⟩⟩ : Measure P) μ).toReal at hb
    rw [hν0_eq, hντ_eq, intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo] at hb
    exact hb
  have hΔ_eq : Δ = γ * ∫ r in Ioo 0 τ, I_v r := by dsimp only [Δ]; linarith [h_bal_0τ]
  have hIv_nn : ∀ t, 0 ≤ I_v t := fun _ => ENNReal.toReal_nonneg
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact mul_nonneg hγ.le (integral_nonneg hIv_nn)
  have hHtot_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ τ → H_tot_ext t ≤ H_tot_ext s := by
    intro s t hs hst ht
    have hb := h_real_bal s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩ hst
    change H_tot_ext t + γ * ∫ r in s..t, I_v r = H_tot_ext s at hb
    have h_int_nn : 0 ≤ ∫ r in s..t, I_v r := by
      rw [intervalIntegral.integral_of_le hst]
      exact integral_nonneg hIv_nn
    linarith [mul_nonneg hγ.le h_int_nn]
  have hD_le_Hx : ∀ t : Icc 0 τ, ρ * D t ≤ H_x t := fun t => by
    have h2 := hT2 (μ_spatial t)
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_all t).2) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    calc
      ρ * D t = (ρ * (1 / 2 : ℝ)) * (transportCost 2 (μ_spatial t) μ_X_pm).toReal := by
        dsimp only [D]; ring
      _ ≤ (ρ * (1 / 2 : ℝ)) * ((2 / ρ) * (klDiv (μ_spatial t : Measure V) μ_X).toReal) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
      _ = H_x t := by
        dsimp only [H_x]; field_simp [hρ.ne']
  have hHv_nn : ∀ t : Icc 0 τ, 0 ≤ H_v t := fun t => by
    have hsplit := toReal_klDiv_prod_eq_fst_add (μ := μ_X) (κ := stdGaussian V) (hkl_all t).1
    have hnn : 0 ≤ (klDiv (ν t : Measure P) (((ν t : Measure P).fst).prod (stdGaussian V))).toReal :=
      ENNReal.toReal_nonneg
    dsimp only [H_v, H_tot, H_x, μ_spatial]
    change (klDiv (ν t : Measure P) μ).toReal - (klDiv ((ν t : Measure P).fst) μ_X).toReal ≥ 0
    linarith
  have hKD_pt : ∀ t : Icc 0 τ, α * H_tot t ≤ H_tot t + K * D t := fun t => by
    have hDx : K * (H_x t / ρ) ≤ K * D t := by
      have h1 : D t ≤ H_x t / ρ := (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact hD_le_Hx t)
      exact mul_le_mul_of_nonpos_left h1 hK_le
    have hKx : α * H_x t ≤ H_x t + K * D t := by
      have heq : α * H_x t = H_x t + K * (H_x t / ρ) := by
        dsimp only [α]; field_simp [hρ.ne']
      linarith
    have hKv : α * H_v t ≤ H_v t := mul_le_of_le_one_left (hHv_nn t) hα_le
    dsimp only [H_v] at hKv ⊢
    linarith
  have hH_η_int : IntegrableOn (fun t => H_tot_ext t * η t) (Ioo 0 τ) volume := by
    refine (hInt_all.1.norm.const_mul (C₁ / τ)).mono'
      (hInt_all.1.aestronglyMeasurable.mul hη_sm.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm (C₁ / τ) _, Real.norm_of_nonneg (hη_nn t)]
    exact mul_le_mul_of_nonneg_left (hη_le t) (norm_nonneg _)
  have hKD_η_int : IntegrableOn (fun t => (H_tot_ext t + K * D_ext t) * η t) (Ioo 0 τ) volume := by
    have hD_ext_int : IntegrableOn D_ext (Ioo 0 τ) volume :=
      (hD_cont.comp continuous_projIcc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsum_int : IntegrableOn (fun t => H_tot_ext t + K * D_ext t) (Ioo 0 τ) volume :=
      hInt_all.1.add (hD_ext_int.const_mul K)
    refine (hsum_int.norm.const_mul (C₁ / τ)).mono'
      (hsum_int.aestronglyMeasurable.mul hη_sm.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm (C₁ / τ) _, Real.norm_of_nonneg (hη_nn t)]
    exact mul_le_mul_of_nonneg_left (hη_le t) (norm_nonneg _)
  have h_lower_Hτ : α * Hτ ≤ ∫ t in Ioo 0 τ, (H_tot_ext t + K * D_ext t) * η t := by
    have hαH_int : IntegrableOn (fun t => α * (H_tot_ext t * η t)) (Ioo 0 τ) volume :=
      hH_η_int.const_mul α
    have hαH_int' : IntegrableOn (fun t => (α * H_tot_ext t) * η t) (Ioo 0 τ) volume :=
      hαH_int.congr_fun (fun t _ => (mul_assoc _ _ _).symm) measurableSet_Ioo
    calc
      α * Hτ = ∫ t in Ioo 0 τ, (α * Hτ) * η t := by
          rw [integral_const_mul, hη_int1, mul_one]
      _ ≤ ∫ t in Ioo 0 τ, (α * H_tot_ext t) * η t := by
          refine setIntegral_mono_on (hη_int.integrableOn.const_mul _) hαH_int'
            measurableSet_Ioo fun t ht => ?_
          have hmt := hHtot_mono t τ ht.1.le ht.2.le le_rfl
          rw [hHτ_eq] at hmt
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmt hα.le) (hη_nn t)
      _ ≤ ∫ t in Ioo 0 τ, (H_tot_ext t + K * D_ext t) * η t := by
          refine setIntegral_mono_on hαH_int' hKD_η_int measurableSet_Ioo fun t _ => ?_
          exact mul_le_mul_of_nonneg_right (hKD_pt (projIcc 0 τ hτ.le t)) (hη_nn t)
  have hIv_η_bd : (∫ t in Ioo 0 τ, ((3 / 2 : ℝ) * I_v t) * η t) ≤
      (3 * C₁ / (2 * γ * τ)) * Δ := by
    have hI_v_int : IntegrableOn I_v (Ioo 0 τ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).1 hFisher_ii
    have hIv_η_int : IntegrableOn (fun t => ((3 / 2 : ℝ) * I_v t) * η t) (Ioo 0 τ) volume := by
      refine ((hI_v_int.const_mul (3 / 2 : ℝ)).norm.const_mul (C₁ / τ)).mono'
        ((hI_v_int.aestronglyMeasurable.const_mul (3 / 2 : ℝ)).mul
          hη_sm.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, mul_comm (C₁ / τ) _, Real.norm_of_nonneg (hη_nn t)]
      exact mul_le_mul_of_nonneg_left (hη_le t) (norm_nonneg _)
    calc
      (∫ t in Ioo 0 τ, ((3 / 2 : ℝ) * I_v t) * η t)
          ≤ ∫ t in Ioo 0 τ, ((3 / 2 : ℝ) * (C₁ / τ)) * I_v t := by
        refine setIntegral_mono_on hIv_η_int (hI_v_int.const_mul _) measurableSet_Ioo fun t _ => ?_
        calc
          ((3 / 2 : ℝ) * I_v t) * η t ≤ ((3 / 2 : ℝ) * I_v t) * (C₁ / τ) :=
            mul_le_mul_of_nonneg_left (hη_le t) (mul_nonneg (by norm_num) (hIv_nn t))
          _ = ((3 / 2 : ℝ) * (C₁ / τ)) * I_v t := by ring
      _ = ((3 / 2 : ℝ) * (C₁ / τ)) * ∫ t in Ioo 0 τ, I_v t := integral_const_mul _ _
      _ = (3 * C₁ / (2 * γ * τ)) * Δ := by
        rw [hΔ_eq]
        field_simp [hγ.ne', hτ.ne']
  have hC_sq_bd := langevin_current_sq_integral_le U hU hZ hK hμ2 hρ hT2 hγ hτ f hf0 hf1
    hinitial2 hH0 T_opt hT_meas hT_push hT_opt hC_cont hkl_all
  change IntegrableOn (fun t => (C_ext t) ^ 2) (Ioo 0 τ) volume ∧
    (∫ t in Ioo 0 τ, (C_ext t) ^ 2) ≤ (2 / (ρ * γ)) * H0 * Δ at hC_sq_bd
  let w : ℝ → ℝ := fun t => deriv η t - γ * η t
  obtain ⟨hw_cont, hw_sq_int, hw_sq_le⟩ :=
    cutoff_weight_sq_integral_le hη_sm hη_sq_int hη_d_sq_int hη_sq_le hη_d_sq_le
  have hwC_cs := integral_mul_le_sqrt_mul_sqrt_gen (μ := τ_meas)
    (fun t => abs_nonneg (w t)) (fun t => abs_nonneg (C_ext t))
    hw_cont.abs.aestronglyMeasurable (hC_cont.comp continuous_projIcc).abs.aestronglyMeasurable
    (hw_sq_int.congr_fun (fun t _ => (sq_abs (w t)).symm) measurableSet_Ioo)
    (hC_sq_bd.1.congr_fun (fun t _ => (sq_abs (C_ext t)).symm) measurableSet_Ioo)
  have hwC_int : IntegrableOn (fun t => w t * C_ext t) (Ioo 0 τ) volume :=
    (hw_cont.mul (hC_cont.comp continuous_projIcc)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h_abs_le : (∫ t in Ioo 0 τ, w t * C_ext t) ≤ ∫ t in Ioo 0 τ, |w t| * |C_ext t| :=
    setIntegral_mono_on hwC_int hwC_cs.1 measurableSet_Ioo fun t _ => by
      rw [← abs_mul]; exact le_abs_self _
  have hsq1 : (∫ t in Ioo 0 τ, |w t| ^ 2) = ∫ t in Ioo 0 τ, (w t) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ => sq_abs (w t)
  have hsq2 : (∫ t in Ioo 0 τ, |C_ext t| ^ 2) = ∫ t in Ioo 0 τ, (C_ext t) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ => sq_abs (C_ext t)
  have hcs_bd : (∫ t in Ioo 0 τ, w t * C_ext t) ≤
      Real.sqrt (2 * C₁ * (1 / τ ^ 3 + γ ^ 2 / τ)) * Real.sqrt ((2 / (ρ * γ)) * H0 * Δ) := by
    refine h_abs_le.trans (hwC_cs.2.trans ?_)
    rw [hsq1, hsq2]
    exact mul_le_mul (Real.sqrt_le_sqrt hw_sq_le) (Real.sqrt_le_sqrt hC_sq_bd.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC_dη_int : IntegrableOn (fun t => C_ext t * deriv η t) (Ioo 0 τ) volume :=
    ((hC_cont.comp continuous_projIcc).mul (hη_sm.continuous_deriv (by norm_num))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hC_η_int : IntegrableOn (fun t => C_ext t * η t) (Ioo 0 τ) volume :=
    ((hC_cont.comp continuous_projIcc).mul hη_sm.continuous).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hwC_eq : -(∫ t in Ioo 0 τ, C_ext t * deriv η t) + γ * (∫ t in Ioo 0 τ, C_ext t * η t) =
      -(∫ t in Ioo 0 τ, w t * C_ext t) := by
    have hpt : (fun t => w t * C_ext t) = fun t => C_ext t * deriv η t - γ * (C_ext t * η t) := by
      funext t; dsimp only [w]; ring
    rw [hpt, integral_sub hC_dη_int (hC_η_int.const_mul γ), integral_const_mul]
    ring
  have h_int_bd : α * Hτ ≤ (3 * C₁ / (2 * γ * τ)) * Δ + ∫ t in Ioo 0 τ, w t * C_ext t := by
    have h_step1 : -(∫ t in Ioo 0 τ, w t * C_ext t) + α * Hτ ≤
        -(∫ t in Ioo 0 τ, w t * C_ext t) + ∫ t in Ioo 0 τ, (H_tot_ext t + K * D_ext t) * η t :=
      add_le_add_right h_lower_Hτ _
    have h_step2 : -(∫ t in Ioo 0 τ, w t * C_ext t) + ∫ t in Ioo 0 τ, (H_tot_ext t + K * D_ext t) * η t ≤
        ∫ t in Ioo 0 τ, (3 * H_v_ext t) * η t := by
      rw [← hwC_eq]
      exact hcmp1
    exact neg_add_le_to_le (h_step1.trans (h_step2.trans (hcmp_iv.trans hIv_η_bd)))
  have hH0_nn : 0 ≤ H0 := ENNReal.toReal_nonneg
  have hHτ_eq_sub : Hτ = H0 - Δ := by dsimp only [Δ]; ring
  exact entropy_drop_algebra hH0_nn hΔ_nn hHτ_eq_sub hα hρ hγ hτ hC₁_ge1 rfl hcs_bd h_int_bd

/-- At the balanced friction `γ = √ρ`, the three-term minimum simplifies to the kinetic minimum
`min((√ρ t)³, √ρ t)`. -/
theorem kinetic_min_balanced_friction {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    min (ρ * Real.sqrt ρ * t ^ 3) (min (Real.sqrt ρ * t) (ρ * t / Real.sqrt ρ)) =
      min ((Real.sqrt ρ * t) ^ 3) (Real.sqrt ρ * t) := by
  have h1 : Real.sqrt ρ * t = min (Real.sqrt ρ) (ρ / Real.sqrt ρ) * t := by
    rw [kinetic_rate_sqrt hρ]
  have h2 : ρ * Real.sqrt ρ * t ^ 3 = (Real.sqrt ρ * t) ^ 3 := by
    have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
    calc
      ρ * Real.sqrt ρ * t ^ 3 = (Real.sqrt ρ * Real.sqrt ρ) * Real.sqrt ρ * t ^ 3 := by rw [hsq]
      _ = (Real.sqrt ρ * t) ^ 3 := by ring
  rw [← kinetic_min_eq_three_term_min ht, h1, h2, kinetic_rate_sqrt hρ]

/-- **Corollary 6.3 (`cor:decay`) of Li--Lu (`arXiv:2611.04831v2`)**:
under `∇²U ⪰ K I` (`K ≤ 0`), spatial `T₂(ρ)`, `α = 1 + K / ρ > 0`, and `μ ∈ P₂(ℝ^{2d})`,
there is a universal constant `c > 0` such that for every `γ > 0`, `t ≥ 0`, and finite-entropy
initial density `f`,
`Ent_μ(P_t^* f) ≤ exp(-c α² min{ρ γ t³, γ t, ρ t / γ}) Ent_μ(f)`. -/
theorem langevin_entropy_decay :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
        (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
        {K : ℝ} (_hK_le : K ≤ 0)
        (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
        {ρ : ℝ} (_hρ : 0 < ρ)
        (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
            ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
              (gibbsMeasure volume U hZ))
        (_hα : 0 < 1 + K / ρ)
        {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (_ht : 0 ≤ t)
        (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
        (_hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
          (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
        (_hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
        (_hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
          ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤),
        let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        let α : ℝ := 1 + K / ρ
        (klDiv (μ.withDensity fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : _ → ℝ) z)) μ).toReal ≤
          Real.exp (-c * α ^ 2 * min (ρ * γ * t ^ 3) (min (γ * t) (ρ * t / γ))) *
            (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal := by
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hdrop⟩ := langevin_entropy_drop
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro d U hU hZ hμ2 K hK_le hK ρ hρ hT2 hα γ hγ t ht f hf0 hf1 hH0
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let μ_X : Measure V := gibbsMeasure volume U hZ
  let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
  let μ : Measure P := μ_X.prod (stdGaussian V)
  let α : ℝ := 1 + K / ρ
  have hα_le : α ≤ 1 := by
    have hKρ : K / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hK_le hρ.le
    dsimp only [α]; linarith
  have hμX2_real : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X_pm : Measure V)) < ⊤ :=
    gibbs_spatial_second_moment_lt_top U hZ hμ2
  let ν₀ : ProbabilityMeasure P :=
    ⟨μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)),
      by
        have h := isProbabilityMeasure_langevin_slice U hU hZ hK γ hγ.le 0 f hf0 hf1
        rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self] at h
        exact h⟩
  have hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z))) < ⊤ :=
    lintegral_phase_norm_sq_lt_top_of_talagrand_klDiv (ν := ν₀) hμX2_real hρ hT2 hH0
  let E : ℝ → ℝ := fun r =>
    (klDiv (μ.withDensity fun z => ENNReal.ofReal
      ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ) z)) μ).toReal
  have hE_nonneg : ∀ s, 0 ≤ s → 0 ≤ E s := fun _ _ => ENNReal.toReal_nonneg
  have hE_bal : ∀ r s, 0 ≤ r → r ≤ s →
      E s ≤ E r ∧
      klDiv (μ.withDensity fun z => ENNReal.ofReal
        ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s f : P → ℝ) z)) μ < ⊤ := by
    intro r s hr hrs
    have hs0 : 0 ≤ s := hr.trans hrs
    have hbal := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
      U hU hZ hK hμ2 hγ hs0 f hf0 hf1 hinitial2 hH0
    obtain ⟨_, _, _, _, hkl_lt, _, _, h_real_bal, _⟩ := hbal
    have hlt_s := hkl_lt s ⟨hs0, le_rfl⟩
    rw [projIcc_of_mem hs0 ⟨hs0, le_rfl⟩, langevinProbabilityCurve_apply_coe] at hlt_s
    have hbr := h_real_bal r ⟨hr, hrs⟩ s ⟨hs0, le_rfl⟩ hrs
    rw [projIcc_of_mem hs0 ⟨hr, hrs⟩, projIcc_of_mem hs0 ⟨hs0, le_rfl⟩,
      langevinProbabilityCurve_apply_coe, langevinProbabilityCurve_apply_coe] at hbr
    have h_int_nn : 0 ≤ ∫ u in r..s,
        (velocityFisherInformation U hZ
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 f : P → ℝ))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 f).trans hf1)).toReal := by
      rw [intervalIntegral.integral_of_le hrs]
      exact integral_nonneg fun _ => ENNReal.toReal_nonneg
    refine ⟨?_, hlt_s⟩
    have hγ_int : 0 ≤ γ * ∫ u in r..s,
        (velocityFisherInformation U hZ
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 f : P → ℝ))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 s hs0 u).1 f).trans hf1)).toReal :=
      mul_nonneg hγ.le h_int_nn
    dsimp only [E]
    linarith [hbr]
  have hE_antitone : AntitoneOn E (Set.Ici 0) := fun r hr s _ hrs => (hE_bal r s hr hrs).1
  have hE_interval : ∀ s τ, 0 ≤ s → 0 < τ →
      E (s + τ) ≤ (1 - c₀ * intervalCoefficient α ρ γ τ) * E s := by
    intro s τ hs hτ
    let fs := langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s f
    have hfs0 : 0 ≤ᵐ[μ] (fs : P → ℝ) :=
      langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s hf0
    have hfs1 : (∫ z, (fs : P → ℝ) z ∂μ) = 1 :=
      (integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s f).trans hf1
    have hH_s : klDiv (μ.withDensity fun z => ENNReal.ofReal ((fs : P → ℝ) z)) μ < ⊤ :=
      (hE_bal 0 s le_rfl hs).2
    have h_one := hdrop U hU hZ hμ2 hK_le hK hρ hT2 hα hγ hτ fs hfs0 hfs1 hH_s
    have hsemi : langevinDensitySemigroupL1 U hU hZ hK γ hγ.le τ fs =
        langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (s + τ) f := by
      dsimp only [fs]
      rw [← ContinuousLinearMap.comp_apply,
        ← langevinDensitySemigroupL1_add U hU hZ hK γ hγ.le hτ.le hs,
        add_comm τ s]
    simpa only [E, fs, hsemi] using h_one
  have hdec := SpaceTimeHWI.Algebra.kinetic_decay_of_interval_coefficient
    hα hα_le hρ hγ hc₀_pos hc₀_lt1.le hE_nonneg hE_antitone hE_interval ht
  have hE0 : E 0 = (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ).toReal := by
    dsimp only [E]
    rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
  rw [hE0] at hdec
  simpa only [neg_div, neg_mul] using hdec

/-- **Corollary 6.3 (`eq:decay-kinetic`) at balanced friction `γ = √ρ`**:
`Ent_μ(P_t^* f) ≤ exp(-c α² min{(√ρ t)³, √ρ t}) Ent_μ(f)`. -/
theorem langevin_entropy_decay_balanced_friction :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
        (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
        {K : ℝ} (_hK_le : K ≤ 0)
        (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
        {ρ : ℝ} (hρ : 0 < ρ)
        (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
            ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
              (gibbsMeasure volume U hZ))
        (_hα : 0 < 1 + K / ρ)
        {t : ℝ} (_ht : 0 ≤ t)
        (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
        (_hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
          (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
        (_hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
        (_hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
          ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤),
        let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        let α : ℝ := 1 + K / ρ
        (klDiv (μ.withDensity fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK (Real.sqrt ρ) (Real.sqrt_pos.mpr hρ).le t f :
            _ → ℝ) z)) μ).toReal ≤
          Real.exp (-c * α ^ 2 * min ((Real.sqrt ρ * t) ^ 3) (Real.sqrt ρ * t)) *
            (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal := by
  obtain ⟨c, hc_pos, hdec⟩ := langevin_entropy_decay
  refine ⟨c, hc_pos, ?_⟩
  intro d U hU hZ hμ2 K hK_le hK ρ hρ hT2 hα t ht f hf0 hf1 hH0
  have h := hdec U hU hZ hμ2 hK_le hK hρ hT2 hα (Real.sqrt_pos.mpr hρ) ht f hf0 hf1 hH0
  rwa [kinetic_min_balanced_friction hρ ht] at h

/-- **Corollary 6.3 (`cor:decay`), convex specialization (`K = 0`, `α = 1`)**. -/
theorem langevin_entropy_decay_convex :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
        (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ⊤)
        (hK : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ U) x v v)
        {ρ : ℝ} (_hρ : 0 < ρ)
        (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
            ENNReal.ofReal (2 / ρ) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d)))
              (gibbsMeasure volume U hZ))
        {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (_ht : 0 ≤ t)
        (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
        (_hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))]
          (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ))
        (_hf1 : (∫ z, (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) z
          ∂((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
        (_hH0 : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal ((f : _ → ℝ) z)))
          ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤),
        let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        let hK0 : ∀ x v, (0 : ℝ) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v := fun x v => by
          simpa using hK x v
        (klDiv (μ.withDensity fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK0 γ hγ.le t f : _ → ℝ) z)) μ).toReal ≤
          Real.exp (-c * min (ρ * γ * t ^ 3) (min (γ * t) (ρ * t / γ))) *
            (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : _ → ℝ) z)) μ).toReal := by
  obtain ⟨c, hc_pos, hdec⟩ := langevin_entropy_decay
  refine ⟨c, hc_pos, ?_⟩
  intro d U hU hZ hμ2 hK ρ hρ hT2 γ hγ t ht f hf0 hf1 hH0
  let hK0 : ∀ x v, (0 : ℝ) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v := fun x v => by
    simpa using hK x v
  have h := hdec U hU hZ hμ2 le_rfl hK0 hρ hT2 (by norm_num) hγ ht f hf0 hf1 hH0
  simpa using h

end EntropyDecaySection

end SpaceTimeHWI.Kinetic

end
