/-
Actual L1 averages of continuous measure-preserving transformations.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong L1 approximation by measure-preserving averages

The statements use the actual parameter integrals of representatives. Product
integrability is obtained by a measure-preserving skew product, and Fubini
then identifies the error. This also applies when the transformations move
phase space while keeping time fixed.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

variable {P X F : Type*} [MeasurableSpace P] [MeasurableSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ν : Measure P} {μ : Measure X} [SFinite ν] [SFinite μ]
variable {A : P → X → X} {k : P → ℝ} {f : X → F}

/-- The actual weighted representative is integrable on parameter times
state space. The parameter-dependent change of variables is proved here. -/
theorem integrable_smul_measurePreserving_integrand
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hf : Integrable f μ) :
    Integrable (fun z : P × X => k z.1 • f (A z.1 z.2)) (ν.prod μ) := by
  have hskew : MeasurePreserving (fun z : P × X => (z.1, A z.1 z.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hA
      (Eventually.of_forall fun p => (hmp p).map_eq)
  exact hskew.integrable_comp_of_integrable (hk.smul_prod hf)

/-- The parameter average is an actual integrable Bochner function. -/
theorem integrable_measurePreserving_average [CompleteSpace F]
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hf : Integrable f μ) :
    Integrable (fun x => ∫ p, k p • f (A p x) ∂ν) μ :=
  (integrable_smul_measurePreserving_integrand hA hmp hk hf).integral_prod_right

/-- Fubini bounds the raw L1 error by the average of the transformation
errors, without replacing the Bochner integral by an abstract operator. -/
theorem integral_norm_measurePreserving_average_sub_le [CompleteSpace F]
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hf : Integrable f μ) (hmass : ∫ p, k p ∂ν = 1) :
    (∫ x, ‖(∫ p, k p • f (A p x) ∂ν) - f x‖ ∂μ) ≤
      ∫ p, ‖k p‖ * (∫ x, ‖f (A p x) - f x‖ ∂μ) ∂ν := by
  let G : X × P → F := fun z => k z.2 • f (A z.2 z.1)
  let H : X × P → F := fun z => k z.2 • f z.1
  let K : X × P → F := G - H
  have hG : Integrable G (μ.prod ν) := by
    simpa [G, Function.comp_def] using
      (integrable_smul_measurePreserving_integrand hA hmp hk hf).swap
  have hH : Integrable H (μ.prod ν) := by
    simpa [H, Function.comp_def] using (hk.smul_prod hf).swap
  have hK : Integrable K (μ.prod ν) := hG.sub hH
  have herror : (∫ x, ‖(∫ p, k p • f (A p x) ∂ν) - f x‖ ∂μ) =
      ∫ x, ‖∫ p, K (x, p) ∂ν‖ ∂μ := by
    calc
      _ = ∫ x, ‖(∫ p, G (x, p) ∂ν) - ∫ p, H (x, p) ∂ν‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [G, H, integral_smul_const, hmass, one_smul]
      _ = _ := (integral_fn_integral_sub norm hG hH).symm
  rw [herror]
  calc
    (∫ x, ‖∫ p, K (x, p) ∂ν‖ ∂μ) ≤ ∫ x, ∫ p, ‖K (x, p)‖ ∂ν ∂μ := by
      exact integral_mono hK.integral_prod_left.norm hK.integral_norm_prod_left
        (fun x => norm_integral_le_integral_norm (fun p => K (x, p)))
    _ = ∫ p, ∫ x, ‖K (x, p)‖ ∂μ ∂ν := integral_integral_swap hK.norm
    _ = ∫ p, ‖k p‖ * (∫ x, ‖f (A p x) - f x‖ ∂μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [K, G, H, Pi.sub_apply, ← smul_sub, norm_smul, integral_const_mul]

/-- Uniform control of the transformation errors on a positive normalized
kernel support bounds the actual L1 averaging error. -/
theorem norm_toL1_measurePreserving_average_sub_le [CompleteSpace F]
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hf : Integrable f μ)
    (hkn : ∀ p, 0 ≤ k p) (hmass : ∫ p, k p ∂ν = 1) {a : ℝ}
    (herror : ∀ p ∈ Function.support k, (∫ x, ‖f (A p x) - f x‖ ∂μ) ≤ a) :
    ‖(integrable_measurePreserving_average hA hmp hk hf).toL1
        (fun x => ∫ p, k p • f (A p x) ∂ν) - hf.toL1 f‖ ≤ a := by
  rw [← Integrable.toL1_sub _ _ _ hf, L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply]
  calc
    (∫ x, ‖(∫ p, k p • f (A p x) ∂ν) - f x‖ ∂μ) ≤
        ∫ p, ‖k p‖ * (∫ x, ‖f (A p x) - f x‖ ∂μ) ∂ν :=
      integral_norm_measurePreserving_average_sub_le hA hmp hk hf hmass
    _ ≤ ∫ p, k p * a ∂ν := by
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _)
          (integral_nonneg fun x => norm_nonneg _)) (hk.mul_const a)
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (hkn p)]
      by_cases hp : k p = 0
      · simp only [hp, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (herror p hp) (hkn p)
    _ = a := by rw [integral_mul_const, hmass, one_mul]

section Continuous

variable [TopologicalSpace P] [BorelSpace P]
variable [TopologicalSpace X] [BorelSpace X] [R1Space X] [SecondCountableTopology X]
variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ F] [SFinite ν] [SFinite μ]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology X] in
/-- At the identity parameter, continuous measure-preserving compositions
converge in the raw L1 integral of representatives. -/
theorem tendsto_integral_norm_measurePreserving_comp_sub_zero
    (hA : Continuous (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    {p₀ : P} (hidentity : ∀ x, A p₀ x = x) (hf : Integrable f μ) :
    Tendsto (fun p => ∫ x, ‖f (A p x) - f x‖ ∂μ) (𝓝 p₀) (𝓝 0) := by
  let u : Lp F 1 μ := hf.toL1 f
  let a : C(P, C(X, X)) := (⟨Function.uncurry A, hA⟩ : C(P × X, X)).curry
  have hcont : Continuous (fun p => Lp.compMeasurePreserving (a p) (hmp p) u) :=
    continuous_const.compMeasurePreservingLp a.continuous hmp ENNReal.one_ne_top
  have ha₀ : (a p₀ : X → X) = id := funext hidentity
  have hconv : Tendsto (fun p => Lp.compMeasurePreserving (a p) (hmp p) u)
      (𝓝 p₀) (𝓝 u) := by
    simpa only [ha₀, Lp.compMeasurePreserving_id_apply] using hcont.tendsto p₀
  have heq (p : P) :
      ‖Lp.compMeasurePreserving (a p) (hmp p) u - u‖ =
        ∫ x, ‖f (A p x) - f x‖ ∂μ := by
    change ‖Lp.compMeasurePreserving (A p) (hmp p) u - u‖ = _
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    have hshift : (fun x => u (A p x)) =ᵐ[μ] fun x => f (A p x) :=
      (hmp p).quasiMeasurePreserving.ae hf.coeFn_toL1
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (A p) (hmp p) u) u,
      Lp.coeFn_compMeasurePreserving u (hmp p), hf.coeFn_toL1, hshift]
      with x hsub htr hux hsh
    rw [hsub, Pi.sub_apply, hux]
    rw [htr]
    exact congrArg (fun z : F => ‖z - f x‖) hsh
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hconv).congr'
    (Eventually.of_forall heq)

/-- Shrinking normalized kernels approximate the identity through actual
Bochner averages of a continuous measure-preserving family. -/
theorem tendsto_toL1_measurePreserving_average_of_support_tendsto [CompleteSpace F]
    (hA : Continuous (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    {p₀ : P} (hidentity : ∀ x, A p₀ x = x)
    {ι : Type*} {l : Filter ι} {k : ι → P → ℝ}
    (hk : ∀ i, Integrable (k i) ν) (hf : Integrable f μ)
    (hkn : ∀ i p, 0 ≤ k i p) (hmass : ∀ i, ∫ p, k i p ∂ν = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 p₀).smallSets) :
    Tendsto (fun i => (integrable_measurePreserving_average hA.measurable hmp (hk i) hf).toL1
        (fun x => ∫ p, k i p • f (A p x) ∂ν)) l (𝓝 (hf.toL1 f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ p in 𝓝 p₀, (∫ x, ‖f (A p x) - f x‖ ∂μ) < ε / 2 :=
    (tendsto_integral_norm_measurePreserving_comp_sub_zero hA hmp hidentity hf).eventually
      (eventually_lt_nhds (half_pos hε))
  have hs : ∀ᶠ i in l, Function.support (k i) ⊆
      {p | (∫ x, ‖f (A p x) - f x‖ ∂μ) < ε / 2} :=
    (tendsto_smallSets_iff.mp hsupport) _ he
  filter_upwards [hs] with i hi
  rw [dist_eq_norm]
  exact (norm_toL1_measurePreserving_average_sub_le hA.measurable hmp (hk i) hf
    (hkn i) (hmass i) (fun p hp => (hi hp).le)).trans_lt (half_lt_self hε)

end Continuous

end SpaceTimeHWI.Analysis

end
