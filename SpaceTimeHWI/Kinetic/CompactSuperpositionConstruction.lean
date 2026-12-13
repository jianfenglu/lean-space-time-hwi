/-
Actual characteristic laws constructed from compact weak probability curves.
-/
module

public import SpaceTimeHWI.Kinetic.CompactCharacteristicLimit
public import SpaceTimeHWI.Kinetic.GaussianBackgroundMoment
public import SpaceTimeHWI.Kinetic.NormalizedKernelSequence
public import SpaceTimeHWI.Kinetic.RegularizedCurrentComponents
public import SpaceTimeHWI.Kinetic.RegularizedOccupationCompatibility
public import SpaceTimeHWI.Kinetic.SmoothedOccupationConvergence
public import SpaceTimeHWI.Kinetic.SmoothedOccupationMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Constructing compact-stage rough characteristic laws

One common compact, a genuinely integrable original drift and the actual weak
continuity equation construct the approximating marginal and path laws. The
time and space kernels use one explicit geometric scale. Stationary extension
retains both original endpoints; a fixed Gaussian background supplies strict
positivity and one finite initial first-moment bound.

The literal current identities, all-time narrow convergence and common-observable
occupation compatibility feed the compact characteristic-law limit. The final
law, every marginal, every endpoint integral identity and a.e. ODE are outputs.
No approximation family, tightness, convergence or compatibility is assumed.

This is an ordinary compact-localized construction. Global drift integrability
is explicit at this stage and does not replace the radial assumption of source
Lemma A.5. Applying the construction to actual compact conditional pushforwards
and recovering the original law remain separate obligations.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ContDiff Convolution BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

private theorem hasCompactSupport_product_kernel
    {E : Type*} [NormedAddCommGroup E] {χ : ℝ → ℝ} {ψ : E → ℝ}
    (hχ : HasCompactSupport χ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun z : ℝ × E => χ z.1 * ψ z.2) := by
  apply HasCompactSupport.intro (hχ.isCompact.prod hψ.isCompact)
  intro z hz
  by_cases ht : z.1 ∈ tsupport χ
  · have hx : z.2 ∉ tsupport ψ := fun hx => hz ⟨ht, hx⟩
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_literal_regularized_path_law
    {c a b d ε δ : ℝ} (hcd : c ≤ d) (hab : a ≤ b)
    (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    {K : Set E} (hK : IsCompact K) (hνK : ∀ t : Icc c d, (ν t : Measure E) Kᶜ = 0)
    {B : ℝ × E → E}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hcd ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν) B)
    {χ : ℝ → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ tsupport χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x = 1)
    {p : E → ℝ} (hps : ContDiff ℝ ∞ p) (hp0 : ∀ x, 0 < p x)
    (hpmass : ∫ x, p x = 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let η := occupationMeasure hcd ν
    let k : ℝ × E → ℝ := fun z => χ z.1 * ψ z.2
    let r : ℝ × E → ℝ := fun y => ∫ x, k (y - x) ∂η
    let j : ℝ × E → E := fun y => ∫ x, k (y - x) • B x ∂η
    let q : ℝ × E → ℝ := fun y => (1 - δ) * r y + δ * p y.2
    let v : ℝ × E → E := fun y => (q y)⁻¹ • ((1 - δ) • j y)
    ∃ ν' : C(Icc a b, ProbabilityMeasure E),
      (∀ t : Icc a b, (ν' t : Measure E) =
        volume.withDensity (fun x => ENNReal.ofReal (q (t, x)))) ∧
      ∃ P : ProbabilityMeasure C(Icc a b, E),
        (∀ t : Icc a b, P.map (fun γ : C(Icc a b, E) => γ t) = ν' t) ∧
        ∀ᵐ γ ∂(P : Measure C(Icc a b, E)),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (v (t, γ (projIcc a b hab t))) t := by
  intro η k r j q v
  let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let J : ℝ × E → ℝ × E := (fun z => ((1 : ℝ), B z)) ⋆[L, η] k
  let J' : ℝ × E → ℝ × E := fun z => (1 - δ) • J z + δ • (p z.2, (0 : E))
  have hk : Continuous k :=
    (hχs.continuous.comp continuous_fst).mul (hψs.continuous.comp continuous_snd)
  have hparts : (∀ y, (J' y).1 = q y) ∧
      (∀ y, (J' y).2 = (1 - δ) • j y) ∧
      (fun y => ((J' y).1)⁻¹ • (J' y).2) = v :=
    regularized_current_components_and_quotient η hJ hk
      (hasCompactSupport_product_kernel hχc hψc) (fun z => p z.2) δ
  obtain ⟨_hvs, _hvc, _hpositive, ν', hν', _hνw, P, hP, hchar⟩ :=
    exists_path_probability_of_regularized_compact_curve
      hcd hab hca hbd ν (volume : Measure E) hK hνK hJ hweak
      hχs hχc hχ0 hχmass hχsupport hψs hψc hψ0 hψmass hps hp0 hpmass hδ0 hδ1
  change ∀ t : Icc a b, (ν' t : Measure E) =
    volume.withDensity (fun x => ENNReal.ofReal ((J' (t, x)).1)) at hν'
  refine ⟨ν', ?_, P, hP, ?_⟩
  · intro t
    refine (hν' t).trans ?_
    apply congrArg (fun f : E → ℝ≥0∞ => volume.withDensity f)
    exact funext fun x => congrArg ENNReal.ofReal (hparts.1 ((t : ℝ), x))
  · filter_upwards [hchar] with γ hγ
    refine ⟨hγ.1, ?_⟩
    filter_upwards [hγ.2] with t ht
    have hv := congrFun hparts.2.2 (t, γ (projIcc a b hab t))
    rw [← hv]
    exact ht

/-- An actual narrowly continuous compactly concentrated weak probability
curve with integrable measurable drift has an actual characteristic path law.
The complete approximation family is constructed internally. Marginals and
integral identities hold at every closed time, including both endpoints. -/
theorem exists_characteristic_law_of_compact_weak_curve
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure E))
    {B : ℝ × E → E} (hBm : Measurable B)
    (hBi : Integrable B (occupationMeasure hab ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) B)
    {K : Set E} (hK : IsCompact K)
    (hνK : ∀ t : Icc a b, (ν t : Measure E) Kᶜ = 0) :
    ∃ Q : ProbabilityMeasure C(Icc a b, E),
      (∀ t : Icc a b, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t) ∧
      ∀ᵐ γ ∂(Q : Measure C(Icc a b, E)),
        (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), B (u, γ (projIcc a b hab u))) ∧
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (B (t, γ (projIcc a b hab t))) t := by
  classical
  obtain ⟨χ, hχ, hχshrink⟩ := exists_normalized_geometric_kernel_sequence (E := ℝ)
  obtain ⟨ψ, hψ, _hψshrink⟩ := exists_normalized_geometric_kernel_sequence (E := E)
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hεpos (n : ℕ) : 0 < ε n := pow_pos (by norm_num) n
  have hε0 (n : ℕ) : 0 ≤ ε n := (hεpos n).le
  have hε1 (n : ℕ) : ε n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hχs (n : ℕ) := (hχ n).1
  have hχc (n : ℕ) := (hχ n).2.1
  have hχ0 (n : ℕ) := (hχ n).2.2.1
  have hχi (n : ℕ) := (hχ n).2.2.2.1
  have hχmass (n : ℕ) := (hχ n).2.2.2.2.1
  have hχsupport (n : ℕ) (s : ℝ) (hs : s ∈ tsupport (χ n)) : |s| ≤ ε n := by
    simpa only [Real.norm_eq_abs] using ((hχ n).2.2.2.2.2 s hs).1
  have hχsupport' (n : ℕ) (s : ℝ) (hs : s ∈ Function.support (χ n)) : |s| ≤ ε n :=
    hχsupport n s (subset_tsupport (χ n) hs)
  have hψs (n : ℕ) := (hψ n).1
  have hψc (n : ℕ) := (hψ n).2.1
  have hψ0 (n : ℕ) := (hψ n).2.2.1
  have hψi (n : ℕ) := (hψ n).2.2.2.1
  have hψmass (n : ℕ) := (hψ n).2.2.2.2.1
  have hψsupport (n : ℕ) (x : E) (hx : ψ n x ≠ 0) : ‖x‖ ≤ ε n :=
    ((hψ n).2.2.2.2.2 x (subset_tsupport (ψ n) hx)).1
  have hψsupport1 (n : ℕ) (x : E) (hx : ψ n x ≠ 0) : ‖x‖ ≤ 1 :=
    (hψsupport n x hx).trans (hε1 n)
  let c : ℕ → ℝ := fun n => a - 2 * ε n
  let d : ℕ → ℝ := fun n => b + 2 * ε n
  have hca (n : ℕ) : c n ≤ a := by dsimp [c]; linarith only [hε0 n]
  have hbd (n : ℕ) : b ≤ d n := by dsimp [d]; linarith only [hε0 n]
  have hcd (n : ℕ) : c n ≤ d n := (hca n).trans (hab.trans (hbd n))
  have hleft (n : ℕ) : c n + ε n < a := by dsimp [c]; linarith only [hεpos n]
  have hright (n : ℕ) : b < d n - ε n := by dsimp [d]; linarith only [hεpos n]
  have hleftlen (n : ℕ) : a - c n ≤ 2 * ε n := by dsimp [c]; linarith
  have hrightlen (n : ℕ) : d n - b ≤ 2 * ε n := by dsimp [d]; linarith
  let νe : (n : ℕ) → C(Icc (c n) (d n), ProbabilityMeasure E) := fun n =>
    ⟨fun t => ν (projIcc a b hab (t : ℝ)),
      ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
  let ηe : ℕ → Measure (ℝ × E) := fun n => occupationMeasure (hcd n) (νe n)
  let B' : ℝ × E → E := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
  have hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν) :=
    ((integrable_const (1 : ℝ)).prodMk hBi).locallyIntegrable
  have hJe (n : ℕ) : LocallyIntegrable (fun z => ((1 : ℝ), B' z)) (ηe n) :=
    locallyIntegrable_stationary_extension_current (hca n) hab (hbd n) ν hJ
  have hweake (n : ℕ) : HasWeakContinuityEquation
      ⟨Ioo (c n) (d n) ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ (ηe n) B' :=
    hasWeakContinuityEquation_stationary_extension (hca n) hab (hbd n) ν hJ hweak
  let ks : ℕ → ℝ × E → ℝ := fun n z => χ n z.1 * ψ n z.2
  have hks (n : ℕ) : Continuous (ks n) :=
    ((hχs n).continuous.comp continuous_fst).mul ((hψs n).continuous.comp continuous_snd)
  have hkc (n : ℕ) : HasCompactSupport (ks n) :=
    hasCompactSupport_product_kernel (hχc n) (hψc n)
  have hki (n : ℕ) : Integrable (ks n) ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hχi n).mul_prod (hψi n)
  have hk0 (n : ℕ) (z : ℝ × E) : 0 ≤ ks n z := mul_nonneg (hχ0 n _) (hψ0 n _)
  have hkmass (n : ℕ) : (∫ z, ks n z ∂((volume : Measure ℝ).prod (volume : Measure E))) = 1 := by
    rw [integral_prod_mul, hχmass n, hψmass n, one_mul]
  have hshrink : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ z, ks n z ≠ 0 → ‖z‖ < r :=
    eventually_product_kernel_support_norm_lt hχshrink hψsupport hεlim
  obtain ⟨p, hps, hp0, hpi, hpmass, _hpweighted, hpmoment⟩ :=
    exists_smooth_positive_gaussian_background_first_moment (E := E)
  have hprob : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpi (Eventually.of_forall fun x => (hp0 x).le),
      hpmass, ENNReal.ofReal_one]
  let τ : ProbabilityMeasure E :=
    ⟨volume.withDensity (fun x => ENNReal.ofReal (p x)), hprob⟩
  have hpiS : IntegrableOn (fun z : ℝ × E => p z.2) (Ioo a b ×ˢ (univ : Set E))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ]
    exact hpi.comp_snd (volume.restrict (Ioo a b))
  let rs : ℕ → ℝ × E → ℝ := fun n y => ∫ x, ks n (y - x) ∂ηe n
  let js : ℕ → ℝ × E → E := fun n y => ∫ x, ks n (y - x) • B' x ∂ηe n
  let qs : ℕ → ℝ × E → ℝ := fun n y => (1 - ε n) * rs n y + ε n * p y.2
  let bs : ℕ → ℝ × E → E := fun n y => (qs n y)⁻¹ • ((1 - ε n) • js n y)
  have hconstruct (n : ℕ) : ∃ νn : C(Icc a b, ProbabilityMeasure E),
      (∀ t : Icc a b, (νn t : Measure E) =
        volume.withDensity (fun x => ENNReal.ofReal (qs n (t, x)))) ∧
      ∃ Pn : ProbabilityMeasure C(Icc a b, E),
        (∀ t : Icc a b, Pn.map (fun γ : C(Icc a b, E) => γ t) = νn t) ∧
        ∀ᵐ γ ∂(Pn : Measure C(Icc a b, E)),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (bs n (t, γ (projIcc a b hab t))) t :=
    exists_literal_regularized_path_law (hcd n) hab (hleft n) (hright n) (νe n) hK
      (fun t => hνK (projIcc a b hab (t : ℝ))) (hJe n) (hweake n)
      (hχs n) (hχc n) (hχ0 n) (hχmass n) (hχsupport n)
      (hψs n) (hψc n) (hψ0 n) (hψmass n) hps hp0 hpmass (hεpos n) (hε1 n)
  choose νs hνs Ps hPs hchar using hconstruct
  have hbase (n : ℕ) : ∃ νn : C(Icc a b, ProbabilityMeasure E),
      ∀ t : Icc a b, (νn t : Measure E) =
        volume.withDensity (fun x => ENNReal.ofReal (rs n (t, x))) :=
    exists_narrow_product_kernel_probability_curve (hcd n) (hleft n) (hright n)
      (νe n) (volume : Measure E) (hχs n).continuous (hχc n) (hχ0 n) (hχmass n)
      (hχsupport' n) (hψs n).continuous (hψc n) (hψ0 n) (hψmass n)
  choose ν₀ hν₀ using hbase
  have hbaseLimit : ∀ t : Icc a b, Tendsto (fun n => ν₀ n t) atTop (𝓝 (ν t)) :=
    tendsto_stationary_product_kernel_probability hab ν (volume : Measure E) hcd
      hleft hright (fun n => (hχs n).continuous) hχc hχ0 hχmass hχsupport' hχshrink
      (fun n => (hψs n).continuous) hψc hψ0 hψmass hψsupport hεlim
      (fun n t => ν₀ n t) hν₀
  have hrs (n : ℕ) : Continuous (rs n) :=
    continuous_product_kernel_occupation (ηe n) (hχs n).continuous (hχc n)
      (hψs n).continuous (hψc n)
  have hrs0 (n : ℕ) (y : ℝ × E) : 0 ≤ rs n y := integral_nonneg fun x => hk0 n (y - x)
  have hmix (n : ℕ) (t : Icc a b) : (νs n t : Measure E) =
      ENNReal.ofReal (1 - ε n) • (ν₀ n t : Measure E) +
        ENNReal.ofReal (ε n) • (τ : Measure E) := by
    rw [hνs n t, hν₀ n t]
    exact withDensity_ofReal_convex_mixture volume
      ((hrs n).comp (continuous_const.prodMk continuous_id)).measurable
      hps.continuous.measurable (fun x => hrs0 n (t, x)) (fun x => (hp0 x).le)
      (hε0 n) (hε1 n)
  have hνlim (t : Icc a b) : Tendsto (fun n => νs n t) atTop (𝓝 (ν t)) :=
    tendsto_probability_mixture_of_weight_tendsto_zero (hbaseLimit t) τ hε0 hε1 hεlim
      (fun n => hmix n t)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hνR (t : Icc a b) : (ν t : Measure E) (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hKR) (hνK t)
  let M : ℝ≥0∞ := ENNReal.ofReal (R + 1) +
    ∫⁻ x, ‖x‖ₑ ∂volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hmoment (n : ℕ) := positive_product_kernel_probability_first_moment
    (r := 1) (hcd n) (hleft n) (hright n) (νe n) (volume : Measure E)
    (fun s => hνR (projIcc a b hab (s : ℝ)))
    (hχs n).continuous (hχc n) (hχ0 n) (hχmass n) (hχsupport' n)
    (hψs n).continuous (hψc n) (hψ0 n) (hψmass n) (hψsupport1 n)
    hps.continuous.measurable (fun x => (hp0 x).le) hpmoment (hε0 n) (hε1 n)
    ⟨a, le_rfl, hab⟩ (νs n ⟨a, le_rfl, hab⟩) (hνs n ⟨a, le_rfl, hab⟩)
  have hM : M ≠ ⊤ := (hmoment 0).1
  have hinit (n : ℕ) : (∫⁻ x, ‖x‖ₑ ∂(νs n ⟨a, le_rfl, hab⟩ : Measure E)) ≤ M :=
    (hmoment n).2.2.1
  have hcompatible := occupation_compatibility_of_stationary_regularization
    hab ν hBi hK hνK hca hbd hε0 hε1 hleftlen hrightlen hεlim hεpos hε1 hεlim
    (volume : Measure E) hks hkc hki hk0 hkmass hshrink
    (hps.continuous.measurable.comp measurable_snd) (fun z => hp0 z.2) hpiS νs hνs
  obtain ⟨Q, _f, _hf, _hsubseq, hQ, hQchar⟩ :=
    exists_characteristic_law_of_occupation_compatible_approximations hab νs ν Ps hPs hνlim
      hcompatible.1 hBm hcompatible.2.1 hBi hM hinit hchar hcompatible.2.2
  exact ⟨Q, hQ, hQchar⟩

end SpaceTimeHWI.Kinetic

end
