/-
Energy moments derived from the actual weak continuity equation.
-/
module

public import SpaceTimeHWI.Kinetic.ContinuityEquationEndpoints
public import SpaceTimeHWI.Kinetic.EnergyDynamics
import SpaceTimeHWI.Analysis.SmoothEnergyTruncation
import SpaceTimeHWI.Analysis.IntegralGronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy propagation before construction of a path law

These ordinary providers derive a uniform energy moment directly from the
actual weak continuity equation. Compact smooth caps give genuine test
functions; the weak equation supplies their endpoint identities and
absolute continuity. Grönwall and Fatou then remove the caps.

The physical specialization uses the literal modified energy from Appendix
A, equation (energy), and the controlled Hamiltonian cancellation from
(energyderivatives) and the proof of Lemma A.5. It proves the preliminary
moment estimate without assuming a path law or all-time second moments.
It does not construct the rough superposition law or close Lemma A.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

private theorem hasCompactSupport_truncated_energy
    {X : Type*} [TopologicalSpace X] [T2Space X] {E : X → ℝ}
    (hsublevels : ∀ R : ℝ, IsCompact {x | E x ≤ R})
    {Φ : ℝ → ℝ} {R : ℝ} (hflat : ∀ s, R ≤ s → Φ s = Φ R) :
    HasCompactSupport (fun x => Φ (E x) - Φ R) := by
  apply HasCompactSupport.of_support_subset_isCompact (hsublevels R)
  intro x hx
  by_contra hnot
  exact hx (sub_eq_zero.mpr (hflat (E x) (le_of_lt (lt_of_not_ge hnot))))

private theorem fderiv_truncated_energy_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {Φ : ℝ → ℝ} {x v : X} {K q C : ℝ}
    (hE : DifferentiableAt ℝ E x) (hΦ : DifferentiableAt ℝ Φ (E x))
    (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hd : 0 ≤ deriv Φ (E x) ∧ deriv Φ (E x) ≤ 1)
    (hcap : E x * deriv Φ (E x) ≤ Φ (E x))
    (hgrowth : fderiv ℝ E x v ≤ K * E x + q) :
    fderiv ℝ (fun y => Φ (E y) - C) x v ≤ K * Φ (E x) + q := by
  have hchain := (hΦ.hasDerivAt.comp_hasFDerivAt x hE.hasFDerivAt).sub_const C
  rw [show (fun y => Φ (E y) - C) = (fun y => (Φ ∘ E) y - C) by rfl,
    hchain.fderiv]
  simp only [smul_apply, smul_eq_mul]
  calc
    deriv Φ (E x) * fderiv ℝ E x v ≤ deriv Φ (E x) * (K * E x + q) :=
      mul_le_mul_of_nonneg_left hgrowth hd.1
    _ = K * (E x * deriv Φ (E x)) + deriv Φ (E x) * q := by ring
    _ ≤ K * Φ (E x) + q := by
      exact add_le_add (mul_le_mul_of_nonneg_left hcap hK)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd.2 hq)

private theorem capped_lyapunov_integral_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {T : ℝ} (hT : 0 ≤ T) (ν : C(Icc 0 T, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hT ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν) b)
    {E : X → ℝ} (hEs : ContDiff ℝ ∞ E) (hEn : ∀ x, 0 ≤ E x)
    (hsublevels : ∀ R : ℝ, IsCompact {x | E x ≤ R})
    (hinit : Integrable E (ν ⟨0, le_rfl, hT⟩ : Measure X))
    {q : ℝ × X → ℝ} (hq : Integrable q (occupationMeasure hT ν)) (hqn : ∀ z, 0 ≤ q z)
    {K : ℝ} (hK : 0 ≤ K) (hgrowth : ∀ z, fderiv ℝ E z.2 (b z) ≤ K * E z.2 + q z)
    {Φ : ℝ → ℝ} (hΦs : ContDiff ℝ ∞ Φ)
    (hΦd : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1)
    (hΦp : ∀ s, 0 ≤ s → 0 ≤ Φ s ∧ Φ s ≤ s ∧ s * deriv Φ s ≤ Φ s)
    {R : ℝ} (hflat : ∀ s, R ≤ s → Φ s = Φ R) :
    ∀ t : Icc 0 T, (∫ x, Φ (E x) ∂(ν t : Measure X)) ≤
      Real.exp (K * T) * ((∫ x, E x ∂(ν ⟨0, le_rfl, hT⟩ : Measure X)) +
        ∫ z, q z ∂occupationMeasure hT ν) := by
  let φ : 𝓓((⊤ : Opens X), ℝ) :=
    ⟨fun x => Φ (E x) - Φ R, (hΦs.comp hEs).sub contDiff_const,
      hasCompactSupport_truncated_energy hsublevels hflat, subset_univ _⟩
  let κ := probabilityCurveKernel hT ν
  let D : ℝ × X → ℝ := fun z => fderiv ℝ φ z.2 (b z)
  let G : ℝ → ℝ := fun t => ∫ x, D (t, x) ∂κ t
  let Q : ℝ → ℝ := fun t => ∫ x, q (t, x) ∂κ t
  let F : ℝ → ℝ := fun t => (∫ x, φ x ∂κ t) + Φ R
  have hφi (μ : Measure X) [IsFiniteMeasure μ] : Integrable φ μ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hΦi (μ : Measure X) [IsFiniteMeasure μ] : Integrable (fun x => Φ (E x)) μ := by
    apply ((hφi μ).add (integrable_const (Φ R))).congr
    exact Eventually.of_forall fun x => by
      change (Φ (E x) - Φ R) + Φ R = Φ (E x)
      ring
  have hF (t : ℝ) : F t = ∫ x, Φ (E x) ∂κ t := by
    calc
      F t = ∫ x, φ x + Φ R ∂κ t := by
        rw [integral_add (hφi _) (integrable_const _)]
        simp [F]
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
        change (Φ (E x) - Φ R) + Φ R = Φ (E x)
        ring)
  have hD : Integrable D (occupationMeasure hT ν) :=
    integrable_test_fderiv_drift_occupationMeasure hT ν hJ φ
  have hGi : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2
      (integrable_integral_occupationMeasure hT ν hD)
  have hQi : IntervalIntegrable Q volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2
      (integrable_integral_occupationMeasure hT ν hq)
  have hQtotal : (∫ t in 0..T, Q t) = ∫ z, q z ∂occupationMeasure hT ν := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    exact (integral_occupationMeasure hT ν hq).symm
  have htest := probabilityCurve_integral_eq_sub_of_weakContinuityEquation hT ν hJ hweak φ
  have hFac : AbsolutelyContinuousOnInterval F 0 T := by
    simpa only [F, Pi.add_def] using htest.1.add
      (contDiff_const.contDiffOn.absolutelyContinuousOnInterval :
        AbsolutelyContinuousOnInterval (fun _ : ℝ => Φ R) 0 T)
  have hκ₀ : κ 0 = (ν ⟨0, le_rfl, hT⟩ : Measure X) :=
    probabilityCurveKernel_of_mem hT ν ⟨le_rfl, hT⟩
  have hFeq (t : ℝ) (ht : t ∈ Icc 0 T) : F t - F 0 = ∫ r in 0..t, G r := by
    have hκt : κ t = (ν ⟨t, ht⟩ : Measure X) := probabilityCurveKernel_of_mem hT ν ht
    change ((∫ x, φ x ∂κ t) + Φ R) - ((∫ x, φ x ∂κ 0) + Φ R) = _
    rw [hκt, hκ₀, add_sub_add_right_eq_sub]
    exact htest.2 0 ⟨le_rfl, hT⟩ t ht
  have hFderiv := SpaceTimeHWI.Analysis.ae_hasDerivAt_of_intervalIntegral_eq hT hGi hFeq
  have hDf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun x => D (t, x)) (κ t) :=
    ((Measure.integrable_compProd_iff (μ := volume.restrict (Ioo 0 T)) (κ := κ)
      hD.aestronglyMeasurable).1 hD).1
  have hqf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun x => q (t, x)) (κ t) :=
    ((Measure.integrable_compProd_iff (μ := volume.restrict (Ioo 0 T)) (κ := κ)
      hq.aestronglyMeasurable).1 hq).1
  rw [restrict_Ioo_eq_restrict_Icc] at hDf hqf
  have hDle (z : ℝ × X) : D z ≤ K * Φ (E z.2) + q z := by
    exact fderiv_truncated_energy_le
      (hEs.differentiable (by simp) |>.differentiableAt)
      (hΦs.differentiable (by simp) |>.differentiableAt)
      hK (hqn z) (hΦd (E z.2)) (hΦp (E z.2) (hEn z.2)).2.2 (hgrowth z)
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv F t ≤ K * F t + Q t := by
    filter_upwards [hFderiv, hDf, hqf] with t ht hDt hqt
    rw [ht.deriv, hF]
    calc
      G t ≤ ∫ x, K * Φ (E x) + q (t, x) ∂κ t :=
        integral_mono hDt (((hΦi _).const_mul K).add hqt) (fun x => hDle (t, x))
      _ = K * (∫ x, Φ (E x) ∂κ t) + Q t := by
        rw [integral_add ((hΦi _).const_mul K) hqt, integral_const_mul]
  have hF₀n : 0 ≤ F 0 := by
    rw [hF]
    exact integral_nonneg (fun x => (hΦp (E x) (hEn x)).1)
  have hF₀le : F 0 ≤ ∫ x, E x ∂(ν ⟨0, le_rfl, hT⟩ : Measure X) := by
    rw [hF, hκ₀]
    exact integral_mono (hΦi _) hinit (fun x => (hΦp (E x) (hEn x)).2.1)
  have hQn : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ Q t :=
    Eventually.of_forall fun t => integral_nonneg (fun x => hqn (t, x))
  intro t
  have hbound := SpaceTimeHWI.Analysis.ac_le_exp_mul_total_of_ae_deriv_le
    hK hFac hQi hF₀n hQn hderiv t t.property
  rw [hQtotal, sub_zero] at hbound
  have hκt : κ t = (ν t : Measure X) := probabilityCurveKernel_of_mem hT ν t.property
  rw [← hκt, ← hF]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add hF₀le le_rfl) (Real.exp_pos _).le)

/-- The actual compact-test weak equation propagates a nonnegative smooth
Lyapunov moment with compact sublevels. Only its initial moment and the
integrable forcing are inputs; no path law or all-time moment is assumed.
The extended-valued conclusion is obtained by smooth truncation and Fatou. -/
theorem lintegral_lyapunov_le_of_weak_equation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {T : ℝ} (hT : 0 ≤ T) (ν : C(Icc 0 T, ProbabilityMeasure X))
    {b : ℝ × X → X}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) (occupationMeasure hT ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν) b)
    {E : X → ℝ} (hEs : ContDiff ℝ ∞ E) (hEn : ∀ x, 0 ≤ E x)
    (hsublevels : ∀ R : ℝ, IsCompact {x | E x ≤ R})
    (hinit : (∫⁻ x, ENNReal.ofReal (E x) ∂(ν ⟨0, le_rfl, hT⟩ : Measure X)) < ⊤)
    {q : ℝ × X → ℝ} (hq : Integrable q (occupationMeasure hT ν)) (hqn : ∀ z, 0 ≤ q z)
    {K : ℝ} (hK : 0 ≤ K) (hgrowth : ∀ z, fderiv ℝ E z.2 (b z) ≤ K * E z.2 + q z) :
    ∀ t : Icc 0 T, (∫⁻ x, ENNReal.ofReal (E x) ∂(ν t : Measure X)) ≤
      ENNReal.ofReal (Real.exp (K * T)) *
        ((∫⁻ x, ENNReal.ofReal (E x) ∂(ν ⟨0, le_rfl, hT⟩ : Measure X)) +
          ∫⁻ z, ENNReal.ofReal (q z) ∂occupationMeasure hT ν) := by
  classical
  have hEi : Integrable E (ν ⟨0, le_rfl, hT⟩ : Measure X) :=
    ⟨hEs.continuous.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hEn)).2 hinit⟩
  let B := Real.exp (K * T) * ((∫ x, E x ∂(ν ⟨0, le_rfl, hT⟩ : Measure X)) +
    ∫ z, q z ∂occupationMeasure hT ν)
  have hR (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  choose Φ hΦs hΦd hΦp hΦid hΦflat using
    (fun n : ℕ => SpaceTimeHWI.Analysis.exists_smooth_energy_truncation (hR n))
  have hbound (n : ℕ) (t : Icc 0 T) : (∫ x, Φ n (E x) ∂(ν t : Measure X)) ≤ B :=
    capped_lyapunov_integral_le hT ν hJ hweak hEs hEn hsublevels hEi hq hqn hK hgrowth
      (hΦs n) (hΦd n) (hΦp n) (hΦflat n) t
  have hΦnorm (n : ℕ) (x : X) : ‖Φ n (E x)‖ ≤ 2 * ((n : ℝ) + 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦp n (E x) (hEn x)).1]
    by_cases hx : E x ≤ 2 * ((n : ℝ) + 1)
    · exact (hΦp n (E x) (hEn x)).2.1.trans hx
    · rw [hΦflat n (E x) (le_of_lt (lt_of_not_ge hx))]
      exact (hΦp n (2 * ((n : ℝ) + 1)) (by positivity)).2.1
  have hΦi (n : ℕ) (t : Icc 0 T) : Integrable (fun x => Φ n (E x)) (ν t : Measure X) :=
    (integrable_const (2 * ((n : ℝ) + 1))).mono'
      ((hΦs n).continuous.comp hEs.continuous).aestronglyMeasurable
      (Eventually.of_forall (hΦnorm n))
  have hlintegral (n : ℕ) (t : Icc 0 T) :
      (∫⁻ x, ENNReal.ofReal (Φ n (E x)) ∂(ν t : Measure X)) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hΦi n t)
      (Eventually.of_forall fun x => (hΦp n (E x) (hEn x)).1)]
    exact ENNReal.ofReal_le_ofReal (hbound n t)
  have hlim (x : X) : Tendsto (fun n => ENNReal.ofReal (Φ n (E x))) atTop
      (𝓝 (ENNReal.ofReal (E x))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (E x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [hΦid n (E x) (by linarith)]
  have hB : ENNReal.ofReal B = ENNReal.ofReal (Real.exp (K * T)) *
      ((∫⁻ x, ENNReal.ofReal (E x) ∂(ν ⟨0, le_rfl, hT⟩ : Measure X)) +
        ∫⁻ z, ENNReal.ofReal (q z) ∂occupationMeasure hT ν) := by
    dsimp only [B]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (integral_nonneg hEn) (integral_nonneg hqn),
      ofReal_integral_eq_lintegral_ofReal hEi (Eventually.of_forall hEn),
      ofReal_integral_eq_lintegral_ofReal hq (Eventually.of_forall hqn)]
  intro t
  rw [← hB]
  calc
    (∫⁻ x, ENNReal.ofReal (E x) ∂(ν t : Measure X)) =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (Φ n (E x))) atTop ∂(ν t : Measure X) := by
      apply lintegral_congr
      intro x
      exact (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (Φ n (E x)) ∂(ν t : Measure X)) atTop :=
      lintegral_liminf_le (fun n => ((hΦs n).continuous.comp hEs.continuous).measurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal B := by
      have hle : (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (Φ n (E x)) ∂(ν t : Measure X))
          ≤ᶠ[atTop] (fun _ => ENNReal.ofReal B) :=
        Eventually.of_forall (fun n => hlintegral n t)
      simpa only [liminf_const] using
        (liminf_le_liminf hle)

variable {d : ℕ}
local notation "H" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (H × H)

private theorem contDiff_physical_modified_energy {U : H → ℝ}
    (hU : ContDiff ℝ ∞ U) (c C₀ : ℝ) :
    ContDiff ℝ ∞ (fun z : P => U z.fst + c * ‖z.fst‖ ^ 2 + C₀ +
      (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) := by
  have hfst : ContDiff ℝ ∞ (fun z : P => z.fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).contDiff.fst
  have hsnd : ContDiff ℝ ∞ (fun z : P => z.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).contDiff.snd
  exact (((hU.comp hfst).add (contDiff_const.mul (hfst.norm_sq (𝕜 := ℝ)))).add
    contDiff_const).add (contDiff_const.mul (hsnd.norm_sq (𝕜 := ℝ)))

private theorem isCompact_physical_energy_sublevel {U : H → ℝ}
    (hU : ContDiff ℝ ∞ U) (c C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    (R : ℝ) :
    IsCompact {z : P | U z.fst + c * ‖z.fst‖ ^ 2 + C₀ +
      (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤ R} := by
  have hcont := (contDiff_physical_modified_energy hU c C₀).continuous
  apply (isCompact_closedBall (0 : P) (Real.sqrt (2 * max R 0))).of_isClosed_subset
    (isClosed_le hcont continuous_const)
  intro z hz
  have hs : ‖z‖ ^ 2 ≤ 2 * max R 0 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have he := hE z.ofLp
    change 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 at he
    change U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤ R at hz
    nlinarith [sq_nonneg ‖z.fst‖, le_max_left R 0]
  simpa only [Metric.mem_closedBall, dist_zero_right] using Real.le_sqrt_of_sq_le hs

private theorem fderiv_physical_modified_energy_controlled_le {U : H → ℝ}
    (hU : ContDiff ℝ ∞ U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ) (z : P) (A : H)
    (hE : 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :
    fderiv ℝ (fun w : P => U w.fst + c * ‖w.fst‖ ^ 2 + C₀ +
      (1 / 2 : ℝ) * ‖w.snd‖ ^ 2) z
        (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)) ≤
      (2 * c + 1) * (U z.fst + c * ‖z.fst‖ ^ 2 + C₀ +
        (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) + (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
  let E₀ : H × H → ℝ := fun w => U w.1 + c * ‖w.1‖ ^ 2 + C₀ +
    (1 / 2 : ℝ) * ‖w.2‖ ^ 2
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hE₀ : DifferentiableAt ℝ E₀ z.ofLp := by
    have hE₀smooth : ContDiff ℝ ∞ E₀ := by
      dsimp [E₀]
      exact (((hU.comp contDiff_fst).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst))).add
          contDiff_const).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))
    exact hE₀smooth.differentiable (by simp) |>.differentiableAt
  have hchain := hE₀.hasFDerivAt.comp z L.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt
    (fun w : P => U w.fst + c * ‖w.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w.snd‖ ^ 2)
    ((fderiv ℝ E₀ z.ofLp).comp L.toContinuousLinearMap) z at hchain
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ E₀ z.ofLp (z.snd, -gradient U z.fst + A) ≤ _
  exact (le_abs_self _).trans (abs_fderiv_modified_energy_controlled_drift_le
    (hU.differentiable (by simp) |>.differentiableAt) hc C₀ z.snd A hE)

/-- The literal controlled Hamiltonian weak PDE propagates the source
modified energy at every closed-interval time. Compact sublevels, local
current integrability, the energy cancellation, and all capped expectation
regularity are derived. No path law, all-time P2, or energy-moment premise
is imposed. The coefficients are exactly the proved `2 c + 1` and `1/2`. -/
theorem lintegral_modified_energy_le_of_weak_equation
    {T : ℝ} (hT : 0 ≤ T) (ν : C(Icc 0 T, ProbabilityMeasure P))
    {U : H → ℝ} (hU : ContDiff ℝ ∞ U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : H × H, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    (A : ℝ × P → H) (hA : Measurable A)
    (haction : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν) < ⊤)
    (hweak : HasWeakContinuityEquation
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hT ν)
      (fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)))
    (hinit : (∫⁻ z : P, ENNReal.ofReal
      (U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
      ∂(ν ⟨0, le_rfl, hT⟩ : Measure P)) < ⊤) :
    ∀ t : Icc 0 T, (∫⁻ z : P, ENNReal.ofReal
      (U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
      ∂(ν t : Measure P)) ≤
      ENNReal.ofReal (Real.exp ((2 * c + 1) * T)) *
        ((∫⁻ z : P, ENNReal.ofReal
          (U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
          ∂(ν ⟨0, le_rfl, hT⟩ : Measure P)) +
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂occupationMeasure hT ν) := by
  let E : P → ℝ := fun z => U z.fst + c * ‖z.fst‖ ^ 2 + C₀ +
    (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
  let q : ℝ × P → ℝ := fun z => (1 / 2 : ℝ) * ‖A z‖ ^ 2
  have hEn (z : P) : 0 ≤ E z :=
    (by positivity : 0 ≤ 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2).trans
      (hE z.ofLp)
  have hq : Integrable q (occupationMeasure hT ν) :=
    ((memLp_two_of_quadratic_action hA haction).norm.integrable_sq).const_mul (1 / 2 : ℝ)
  have hqn (z : ℝ × P) : 0 ≤ q z := mul_nonneg (by norm_num) (sq_nonneg _)
  have hgrowth (z : ℝ × P) :
      fderiv ℝ E z.2 (WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)) ≤
        (2 * c + 1) * E z.2 + q z :=
    fderiv_physical_modified_energy_controlled_le hU hc C₀ z.2 (A z) (hE z.2.ofLp)
  have hbound := lintegral_lyapunov_le_of_weak_equation hT ν
    (locallyIntegrable_controlled_hamiltonian_current (hU.of_le (by simp)) hA haction) hweak
    (contDiff_physical_modified_energy hU c C₀) hEn
    (isCompact_physical_energy_sublevel hU c C₀ hE) hinit hq hqn
    (by linarith only [hc] : 0 ≤ 2 * c + 1) hgrowth
  intro t
  have ht := hbound t
  dsimp only [q] at ht
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ht
  exact ht

end SpaceTimeHWI.Kinetic

end
