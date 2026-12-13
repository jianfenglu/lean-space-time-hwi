/-
Actual L2 averaging and the squared transformation-error estimate.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import SpaceTimeHWI.Analysis.WeightedActionJensen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strong L2 approximation by actual averages

Probability averaging of a jointly L2 representative has actual integrable
parameter sections and satisfies the squared Jensen bound. A measurable
family of measure-preserving transformations supplies those joint L2
representatives. Positive normalized kernels therefore give genuine L2
averages, whose squared error is controlled by the squared transformation
errors. Strong Lp continuity then proves convergence for shrinking kernels.

These ordinary tools support weak-gradient mollification. They do not assume
a weak chain rule or assert the source Fisher-information identities.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SpaceTimeHWI.Analysis

variable {P X F : Type*} [MeasurableSpace P] [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ν : Measure P} {μ : Measure X} [IsProbabilityMeasure ν] [SFinite μ]

/-- Integrating an actual jointly L2 representative against a probability
measure gives an L2 representative, with the squared Jensen bound. The
parameter sections are proved integrable before the average is used. -/
theorem memLp_integral_and_integral_norm_sq_le [CompleteSpace F] {g : P × X → F}
    (hg : MemLp g 2 (ν.prod μ)) :
    (∀ᵐ x ∂μ, Integrable (fun p => g (p, x)) ν) ∧
      MemLp (fun x => ∫ p, g (p, x) ∂ν) 2 μ ∧
      (∫ x, ‖∫ p, g (p, x) ∂ν‖ ^ 2 ∂μ) ≤
        ∫ p, ∫ x, ‖g (p, x)‖ ^ 2 ∂μ ∂ν := by
  have hsq : Integrable (fun z => ‖g z‖ ^ 2) (ν.prod μ) := hg.norm.integrable_sq
  have hsec : ∀ᵐ x ∂μ, MemLp (fun p => g (p, x)) 2 ν := by
    filter_upwards [hg.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae]
      with x hx hxint
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hxint
  have hbound : ∀ᵐ x ∂μ,
      ‖∫ p, g (p, x) ∂ν‖ ^ 2 ≤ ∫ p, ‖g (p, x)‖ ^ 2 ∂ν := by
    filter_upwards [hsec] with x hx
    simpa only [one_smul, one_pow, integral_const, probReal_univ, one_mul]
      using norm_integral_smul_sq_le (memLp_const (1 : ℝ)) hx
  have hmean : AEStronglyMeasurable (fun x => ∫ p, g (p, x) ∂ν) μ :=
    hg.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hmean_sq : Integrable (fun x => ‖∫ p, g (p, x) ∂ν‖ ^ 2) μ := by
    apply hsq.integral_prod_right.mono' (hmean.norm.pow 2)
    filter_upwards [hbound] with x hx
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hx
  refine ⟨hsec.mono fun _ hx => hx.integrable (by norm_num),
    (memLp_two_iff_integrable_sq_norm hmean).mpr hmean_sq, ?_⟩
  exact (integral_mono_ae hmean_sq hsq.integral_prod_right hbound).trans_eq
    (integral_integral_swap hsq).symm

variable {A : P → X → X} {f : X → F}

omit [InnerProductSpace ℝ F] in
/-- A measurable family of measure-preserving transformations sends an
actual L2 representative to an actual jointly L2 representative. -/
theorem memLp_measurePreserving_integrand
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ) (hf : MemLp f 2 μ) :
    MemLp (fun z : P × X => f (A z.1 z.2)) 2 (ν.prod μ) := by
  have hskew : MeasurePreserving (fun z : P × X => (z.1, A z.1 z.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hA
      (Eventually.of_forall fun p => (hmp p).map_eq)
  simpa only [Function.comp_def] using (hf.comp_snd ν).comp_measurePreserving hskew

variable [CompleteSpace F]

/-- Actual probability averages satisfy the integrated squared-error
bound. Only the original representative's L2 membership is assumed. -/
theorem memLp_average_sub_and_integral_norm_sq_le
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ) (hf : MemLp f 2 μ) :
    MemLp (fun x => (∫ p, f (A p x) ∂ν) - f x) 2 μ ∧
      (∫ x, ‖(∫ p, f (A p x) ∂ν) - f x‖ ^ 2 ∂μ) ≤
        ∫ p, ∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ ∂ν := by
  have hF := memLp_measurePreserving_integrand (ν := ν) hA hmp hf
  have hdiff : MemLp (fun z : P × X => f (A z.1 z.2) - f z.2) 2 (ν.prod μ) :=
    hF.sub (hf.comp_snd ν)
  have hsec := (memLp_integral_and_integral_norm_sq_le hF).1
  have hmem := (memLp_integral_and_integral_norm_sq_le hdiff).2.1
  have hbound := (memLp_integral_and_integral_norm_sq_le hdiff).2.2
  have heq : (fun x => ∫ p, f (A p x) - f x ∂ν) =ᵐ[μ]
      fun x => (∫ p, f (A p x) ∂ν) - f x := by
    filter_upwards [hsec] with x hx
    rw [integral_sub hx (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  refine ⟨(memLp_congr_ae heq).mp hmem, ?_⟩
  have heq_sq := integral_congr_ae (heq.mono fun x hx => congrArg (fun y => ‖y‖ ^ 2) hx)
  rwa [heq_sq] at hbound

section Weighted

variable {σ : Measure P} {k : P → ℝ}

/-- A nonnegative normalized kernel gives the literal weighted average,
whose L2 error is bounded by its average squared transformation errors. -/
theorem memLp_weighted_average_sub_and_integral_norm_sq_le
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k σ) (hkn : ∀ p, 0 ≤ k p) (hmass : ∫ p, k p ∂σ = 1)
    (hf : MemLp f 2 μ) :
    MemLp (fun x => (∫ p, k p • f (A p x) ∂σ) - f x) 2 μ ∧
      (∫ x, ‖(∫ p, k p • f (A p x) ∂σ) - f x‖ ^ 2 ∂μ) ≤
        ∫ p, k p * (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) ∂σ := by
  let τ : Measure P := σ.withDensity (fun p => ENNReal.ofReal (k p))
  have hkw : AEMeasurable (fun p => ENNReal.ofReal (k p)) σ :=
    hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hkt : ∀ᵐ p ∂σ, ENNReal.ofReal (k p) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let : IsProbabilityMeasure τ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hkn), hmass]
    simp⟩
  have hraw (x : X) : (∫ p, f (A p x) ∂τ) = ∫ p, k p • f (A p x) ∂σ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hkw hkt]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hkn p)]
  have hraw_sq : (∫ p, ∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ ∂τ) =
      ∫ p, k p * (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) ∂σ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hkw hkt]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hkn p), smul_eq_mul]
  obtain ⟨hmem, hbound⟩ :=
    memLp_average_sub_and_integral_norm_sq_le (ν := τ) hA hmp hf
  simpa only [hraw, hraw_sq] using And.intro hmem hbound

/-- The normalized weighted average itself is an actual L2 function. -/
theorem memLp_weighted_average
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k σ) (hkn : ∀ p, 0 ≤ k p) (hmass : ∫ p, k p ∂σ = 1)
    (hf : MemLp f 2 μ) :
    MemLp (fun x => ∫ p, k p • f (A p x) ∂σ) 2 μ := by
  have h := (memLp_weighted_average_sub_and_integral_norm_sq_le
    hA hmp hk hkn hmass hf).1.add hf
  apply (memLp_congr_ae ?_).mp h
  filter_upwards with x
  simp only [Pi.add_apply, sub_add_cancel]

/-- A squared translation-error bound over the support of a normalized
nonnegative kernel bounds the actual squared L2 averaging error. -/
theorem integral_norm_sq_weighted_average_sub_le
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k σ) (hkn : ∀ p, 0 ≤ k p) (hmass : ∫ p, k p ∂σ = 1)
    (hf : MemLp f 2 μ) {a : ℝ}
    (herror : ∀ p ∈ Function.support k, (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) ≤ a) :
    (∫ x, ‖(∫ p, k p • f (A p x) ∂σ) - f x‖ ^ 2 ∂μ) ≤ a := by
  calc
    _ ≤ ∫ p, k p * (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) ∂σ :=
      (memLp_weighted_average_sub_and_integral_norm_sq_le hA hmp hk hkn hmass hf).2
    _ ≤ ∫ p, k p * a ∂σ := by
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun p => mul_nonneg (hkn p)
          (integral_nonneg fun x => sq_nonneg _)) (hk.mul_const a)
      filter_upwards with p
      by_cases hp : k p = 0
      · simp only [hp, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (herror p hp) (hkn p)
    _ = a := by rw [integral_mul_const, hmass, one_mul]

end Weighted

section Continuous

variable [TopologicalSpace P] [BorelSpace P]
  [TopologicalSpace X] [BorelSpace X] [R1Space X] [SecondCountableTopology X]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

omit [MeasurableSpace P] [CompleteSpace F] [SFinite μ]
    [BorelSpace P] [SecondCountableTopology X] in
/-- Continuous measure-preserving transformations converge at the identity
in the literal integrated squared difference of an L2 representative. -/
theorem tendsto_integral_norm_sq_measurePreserving_comp_sub_zero
    (hA : Continuous (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    {p₀ : P} (hidentity : ∀ x, A p₀ x = x) (hf : MemLp f 2 μ) :
    Tendsto (fun p => ∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) (𝓝 p₀) (𝓝 0) := by
  let u : Lp F 2 μ := hf.toLp f
  let a : C(P, C(X, X)) := (⟨Function.uncurry A, hA⟩ : C(P × X, X)).curry
  have hcont : Continuous (fun p => Lp.compMeasurePreserving (a p) (hmp p) u) :=
    continuous_const.compMeasurePreservingLp a.continuous hmp (by norm_num)
  have ha₀ : (a p₀ : X → X) = id := funext hidentity
  have hconv : Tendsto (fun p => Lp.compMeasurePreserving (a p) (hmp p) u)
      (𝓝 p₀) (𝓝 u) := by
    simpa only [ha₀, Lp.compMeasurePreserving_id_apply] using hcont.tendsto p₀
  have heq (p : P) :
      ‖Lp.compMeasurePreserving (a p) (hmp p) u - u‖ ^ 2 =
        ∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ := by
    change ‖Lp.compMeasurePreserving (A p) (hmp p) u - u‖ ^ 2 = _
    calc
      _ = ∫ x, ‖(Lp.compMeasurePreserving (A p) (hmp p) u - u) x‖ ^ 2 ∂μ := by
        simpa only [Lp.toLp_coeFn] using norm_toLp_sq_eq_integral_norm_sq
          (Lp.memLp (Lp.compMeasurePreserving (A p) (hmp p) u - u))
      _ = _ := by
        apply integral_congr_ae
        have hshift : (fun x => u (A p x)) =ᵐ[μ] fun x => f (A p x) :=
          (hmp p).quasiMeasurePreserving.ae hf.coeFn_toLp
        filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (A p) (hmp p) u) u,
          Lp.coeFn_compMeasurePreserving u (hmp p), hf.coeFn_toLp, hshift]
          with x hsub htr hux hsh
        rw [hsub, Pi.sub_apply, hux, htr]
        exact congrArg (fun z : F => ‖z - f x‖ ^ 2) hsh
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hconv).pow 2
  simpa only [zero_pow (by decide : 2 ≠ 0)] using
    ht.congr' (Eventually.of_forall heq)

variable {σ : Measure P}

/-- Shrinking normalized kernels approximate the identity in the actual
L2 space through their literal Bochner averages. -/
theorem tendsto_toLp_two_weighted_average_of_support_tendsto
    (hA : Continuous (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    {p₀ : P} (hidentity : ∀ x, A p₀ x = x)
    {ι : Type*} {l : Filter ι} {k : ι → P → ℝ}
    (hk : ∀ i, Integrable (k i) σ) (hf : MemLp f 2 μ)
    (hkn : ∀ i p, 0 ≤ k i p) (hmass : ∀ i, ∫ p, k i p ∂σ = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 p₀).smallSets) :
    Tendsto (fun i => (memLp_weighted_average hA.measurable hmp (hk i)
        (hkn i) (hmass i) hf).toLp (fun x => ∫ p, k i p • f (A p x) ∂σ))
      l (𝓝 (hf.toLp f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : 0 < ε ^ 2 / 2 := half_pos (sq_pos_of_pos hε)
  have he : ∀ᶠ p in 𝓝 p₀, (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) < ε ^ 2 / 2 :=
    (tendsto_integral_norm_sq_measurePreserving_comp_sub_zero hA hmp hidentity hf).eventually
      (eventually_lt_nhds ha)
  have hs : ∀ᶠ i in l, Function.support (k i) ⊆
      {p | (∫ x, ‖f (A p x) - f x‖ ^ 2 ∂μ) < ε ^ 2 / 2} :=
    (tendsto_smallSets_iff.mp hsupport) _ he
  filter_upwards [hs] with i hi
  rw [dist_eq_norm]
  let hmem := memLp_weighted_average hA.measurable hmp (hk i) (hkn i) (hmass i) hf
  have heq : ‖hmem.toLp (fun x => ∫ p, k i p • f (A p x) ∂σ) - hf.toLp f‖ ^ 2 =
      ∫ x, ‖(∫ p, k i p • f (A p x) ∂σ) - f x‖ ^ 2 ∂μ := by
    rw [← MemLp.toLp_sub hmem hf, norm_toLp_sq_eq_integral_norm_sq]
    simp only [Pi.sub_apply]
  have hb := integral_norm_sq_weighted_average_sub_le hA.measurable hmp
    (hk i) (hkn i) (hmass i) hf (fun p hp => (hi hp).le)
  rw [← heq] at hb
  nlinarith [norm_nonneg (hmem.toLp (fun x => ∫ p, k i p • f (A p x) ∂σ) - hf.toLp f)]

end Continuous

end SpaceTimeHWI.Analysis

end
