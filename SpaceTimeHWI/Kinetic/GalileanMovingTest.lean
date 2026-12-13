/-
Actual Galilean smoothing traces and their integrable weak time derivatives.
-/
module

public import SpaceTimeHWI.Analysis.GalileanKernelIntegrability
public import SpaceTimeHWI.Kinetic.MovingTestEndpoints
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Actual time traces of Galilean smoothing

The actual moving-kernel integral against the prescribed narrowly continuous
law is jointly continuous in time and the observation point. Genuine compact
spacetime tests then yield its absolute continuity and every endpoint
identity from the actual weak continuity equation.

The derivative-kernel pairing is also genuinely integrable jointly in time
and any compact observation region. A common time cutoff gives the proved
compact input support, and actual composition-product Fubini marginalizes
the original occupation measure. No time derivative or regularity of the
original density is assumed. These are ordinary providers for the temporal
step in the source local renormalization argument, not the full entropy
identity or its limiting argument.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

/-- An actually product-integrable family over the occupation measure has a
jointly integrable conditional integral in time and its parameter. The
conditional law is the prescribed curve's actual kernel. -/
theorem integrable_parameter_probabilityCurveKernel
    {P X : Type*} [MeasurableSpace P]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure P} [SFinite σ] {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {F : P × (ℝ × X) → ℝ}
    (hF : Integrable F (σ.prod (occupationMeasure hab ν))) :
    Integrable (fun p : ℝ × P => ∫ x, F (p.2, (p.1, x)) ∂probabilityCurveKernel hab ν p.1)
      ((volume.restrict (Ioo a b)).prod σ) := by
  let τ : Measure ℝ := volume.restrict (Ioo a b)
  let κ : Kernel ℝ X := probabilityCurveKernel hab ν
  have hk : Kernel.const P (τ ⊗ₘ κ) =
      Kernel.const P τ ⊗ₖ Kernel.prodMkLeft P κ := by
    ext p s hs
    rw [Kernel.const_apply, Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.const_apply, Kernel.sectR_prodMkLeft]
  have hmap : (σ.prod (occupationMeasure hab ν)).map MeasurableEquiv.prodAssoc.symm =
      (σ.prod τ) ⊗ₘ Kernel.prodMkLeft P κ := by
    change (σ.prod (τ ⊗ₘ κ)).map MeasurableEquiv.prodAssoc.symm = _
    calc
      _ = (σ ⊗ₘ (Kernel.const P τ ⊗ₖ Kernel.prodMkLeft P κ)).map
          MeasurableEquiv.prodAssoc.symm := by rw [← hk, Measure.compProd_const]
      _ = (σ ⊗ₘ Kernel.const P τ) ⊗ₘ Kernel.prodMkLeft P κ := Measure.compProd_assoc
      _ = _ := by rw [Measure.compProd_const]
  have hF' : Integrable (fun p : (P × ℝ) × X => F (p.1.1, (p.1.2, p.2)))
      ((σ.prod τ) ⊗ₘ Kernel.prodMkLeft P κ) := by
    rw [← hmap]
    exact (integrable_map_equiv MeasurableEquiv.prodAssoc.symm _).2 hF
  have hG : Integrable (fun p : P × ℝ => ∫ x, F (p.1, (p.2, x)) ∂κ p.2)
      (σ.prod τ) := by
    rw [Measure.compProd] at hF'
    simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using hF'.integral_compProd
  exact hG.swap

section Galilean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal moving Galilean convolution against the prescribed law is
jointly continuous in time and phase. The only measure continuity input is
narrow continuity; the kernel is actually smooth and compactly supported. -/
theorem continuous_galilean_kernel_probabilityCurve
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) :
    Continuous (fun p : Z => ∫ w,
      k (p.2.1 - w.1 - p.1 • (p.2.2 - w.2), p.2.2 - w.2)
        ∂probabilityCurveKernel hac ν p.1) := by
  let φ : 𝓓((⊤ : Opens P), ℝ) := ⟨k, hk, hkc, subset_univ _⟩
  let A : C(Z × P, P) :=
    ⟨fun q => (q.1.2.1 - q.2.1 - q.1.1 • (q.1.2.2 - q.2.2), q.1.2.2 - q.2.2),
      ((continuous_fst.snd.fst.sub continuous_snd.fst).sub
        (continuous_fst.fst.smul (continuous_fst.snd.snd.sub continuous_snd.snd))).prodMk
        (continuous_fst.snd.snd.sub continuous_snd.snd)⟩
  let f : (Z × P) →ᵇ ℝ := (φ : P →ᵇ ℝ).compContinuous A
  let η (p : Z) : ProbabilityMeasure (Z × P) :=
    (diracProba p).prod (ν (projIcc a c hac p.1))
  have hη : Continuous η := ProbabilityMeasure.continuous_prod.comp
    (continuous_diracProba.prodMk
      (ν.continuous.comp (continuous_projIcc.comp continuous_fst)))
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hη
  apply h.congr
  intro p
  change (∫ q, f q ∂(Measure.dirac p).prod (ν (projIcc a c hac p.1) : Measure P)) = _
  have hi : Integrable f ((Measure.dirac p).prod (ν (projIcc a c hac p.1) : Measure P)) :=
    f.integrable (η p)
  rw [integral_prod _ hi, integral_dirac]
  rfl

/-- The literal Galilean observable has the actual compact-test weak time
derivative supplied by the current. No derivative or chain rule for the
original density is an assumption. -/
theorem galilean_kernel_probabilityCurve_weak_deriv
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {b : Z → P}
    (hJ : LocallyIntegrable (fun q => ((1 : ℝ), b q)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) (z : P)
    (η : 𝓓(⟨Ioo a c, isOpen_Ioo⟩, ℝ)) :
    (∫ t in Ioo a c, deriv η t *
      (∫ w, k (z.1 - w.1 - t • (z.2 - w.2), z.2 - w.2)
        ∂probabilityCurveKernel hac ν t)) =
      -(∫ t in Ioo a c, η t * (∫ w,
        fderiv ℝ (fun y : Z => k
          (z.1 - y.2.1 - y.1 • (z.2 - y.2.2), z.2 - y.2.2))
          (t, w) (1, b (t, w)) ∂probabilityCurveKernel hac ν t)) := by
  let K (q : Z) : ℝ := k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)
  obtain ⟨Φ, hΦ⟩ := Analysis.exists_testFunction_galilean_kernel_near_interval hk hkc a c z
  have hval (t : ℝ) (ht : t ∈ Ioo a c) (w : P) : Φ (t, w) = K (t, w) :=
    (hΦ t ⟨ht.1.le, ht.2.le⟩ w).eq_of_nhds
  have hd (t : ℝ) (ht : t ∈ Ioo a c) (w : P) :
      fderiv ℝ Φ (t, w) = fderiv ℝ K (t, w) :=
    (hΦ t ⟨ht.1.le, ht.2.le⟩ w).fderiv_eq
  have hweak := probabilityCurve_moving_test_weak_deriv hac ν hJ h Φ η
  calc
    _ = ∫ t in Ioo a c, deriv η t *
        (∫ w, Φ (t, w) ∂probabilityCurveKernel hac ν t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun w => (hval t ht w).symm)
    _ = -(∫ t in Ioo a c, η t *
        (∫ w, fderiv ℝ Φ (t, w) (1, b (t, w)) ∂probabilityCurveKernel hac ν t)) := hweak
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      rw [hd t ht w]

/-- The actual weak equation gives absolute continuity and every prescribed
endpoint identity for the literal Galilean kernel integral. Its derivative
pairing is genuinely integrable against the full occupation measure. -/
theorem galilean_kernel_integral_eq_sub_of_weakContinuityEquation
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {b : Z → P}
    (hJ : LocallyIntegrable (fun q => ((1 : ℝ), b q)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) (z : P) :
    Integrable (fun q : Z =>
      fderiv ℝ (fun y : Z => k
        (z.1 - y.2.1 - y.1 • (z.2 - y.2.2), z.2 - y.2.2)) q (1, b q))
      (occupationMeasure hac ν) ∧
    AbsolutelyContinuousOnInterval
      (fun t => ∫ w, k (z.1 - w.1 - t • (z.2 - w.2), z.2 - w.2)
        ∂probabilityCurveKernel hac ν t) a c ∧
    ∀ (s : ℝ) (hs : s ∈ Icc a c) (t : ℝ) (ht : t ∈ Icc a c),
      (∫ w, k (z.1 - w.1 - t • (z.2 - w.2), z.2 - w.2) ∂(ν ⟨t, ht⟩ : Measure P)) -
        (∫ w, k (z.1 - w.1 - s • (z.2 - w.2), z.2 - w.2) ∂(ν ⟨s, hs⟩ : Measure P)) =
      ∫ r in s..t, ∫ w,
        fderiv ℝ (fun y : Z => k
          (z.1 - y.2.1 - y.1 • (z.2 - y.2.2), z.2 - y.2.2)) (r, w) (1, b (r, w))
          ∂probabilityCurveKernel hac ν r := by
  let K (q : Z) : ℝ := k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)
  obtain ⟨Φ, hΦ⟩ := Analysis.exists_testFunction_galilean_kernel_near_interval hk hkc a c z
  have hval (t : ℝ) (ht : t ∈ Icc a c) (w : P) : Φ (t, w) = K (t, w) :=
    (hΦ t ht w).eq_of_nhds
  have hd (t : ℝ) (ht : t ∈ Icc a c) (w : P) :
      fderiv ℝ Φ (t, w) = fderiv ℝ K (t, w) := (hΦ t ht w).fderiv_eq
  have hi : Integrable (fun q : Z => fderiv ℝ K q (1, b q)) (occupationMeasure hac ν) := by
    apply (integrable_moving_test_fderiv_current_occupationMeasure hac ν hJ Φ).congr
    filter_upwards [ae_mem_time_interval_occupationMeasure hac ν] with q hq
    rw [hd q.1 ⟨hq.1.le, hq.2.le⟩ q.2]
  obtain ⟨hAC, hEnd⟩ :=
    probabilityCurve_moving_test_integral_eq_sub_of_weakContinuityEquation hac ν hJ h Φ
  have hTrace : Set.EqOn
      (fun t => ∫ w, Φ (t, w) ∂probabilityCurveKernel hac ν t)
      (fun t => ∫ w, K (t, w) ∂probabilityCurveKernel hac ν t) (Icc a c) := by
    intro t ht
    exact integral_congr_ae (Eventually.of_forall fun w => hval t ht w)
  refine ⟨hi, hAC.congr (by simpa only [uIcc_of_le hac] using hTrace), ?_⟩
  intro s hs t ht
  change (∫ w, K (t, w) ∂(ν ⟨t, ht⟩ : Measure P)) -
      (∫ w, K (s, w) ∂(ν ⟨s, hs⟩ : Measure P)) = _
  calc
    _ = (∫ w, Φ (t, w) ∂(ν ⟨t, ht⟩ : Measure P)) -
        (∫ w, Φ (s, w) ∂(ν ⟨s, hs⟩ : Measure P)) := by
      congr 1
      · exact integral_congr_ae (Eventually.of_forall fun w => (hval t ht w).symm)
      · exact integral_congr_ae (Eventually.of_forall fun w => (hval s hs w).symm)
    _ = ∫ r in s..t, ∫ w, fderiv ℝ Φ (r, w) (1, b (r, w))
        ∂probabilityCurveKernel hac ν r := hEnd s hs t ht
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r hr
      apply integral_congr_ae
      filter_upwards with w
      rw [hd r (uIcc_subset_Icc hs ht hr) w]

/-- The actual derivative of the moving kernel, integrated against its
current, is L1 jointly in time and every compact phase observation region.
The common time cutoff and the compact-input integrability are proved. -/
theorem integrable_galilean_kernel_time_derivative
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {b : Z → P}
    (hJ : LocallyIntegrable (fun q => ((1 : ℝ), b q)) (occupationMeasure hac ν))
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {Q : Set P} (hQ : IsCompact Q) :
    Integrable (fun p : Z => ∫ w,
      fderiv ℝ (fun y : Z => k
        (p.2.1 - y.2.1 - y.1 • (p.2.2 - y.2.2), p.2.2 - y.2.2))
        (p.1, w) (1, b (p.1, w)) ∂probabilityCurveKernel hac ν p.1)
      ((volume.restrict (Ioo a c)).prod (volume.restrict Q)) := by
  obtain ⟨R, hR, hIR⟩ :=
    (isCompact_Icc : IsCompact (Icc a c)).isBounded.subset_ball_lt 0 (0 : ℝ)
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := lt_add_one R }
  let K (z : P) (q : Z) : ℝ :=
    k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)
  have hi := Analysis.integrable_galilean_kernel_fderiv_current
    hJ χ.contDiff χ.hasCompactSupport hk hkc hQ
  have hG := integrable_parameter_probabilityCurveKernel hac ν hi
  apply hG.congr
  filter_upwards
    [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
  apply integral_congr_ae
  filter_upwards with w
  have hχt : (χ : ℝ → ℝ) =ᶠ[𝓝 p.1] fun _ => 1 :=
    χ.eventuallyEq_one_of_mem_ball (hIR ⟨hp.1.le, hp.2.le⟩)
  have hnear : (fun q : Z => χ q.1 * K p.2 q) =ᶠ[𝓝 (p.1, w)] K p.2 := by
    filter_upwards [hχt.comp_tendsto continuous_fst.continuousAt] with q hq
    change χ q.1 = 1 at hq
    rw [hq, one_mul]
  rw [hnear.fderiv_eq]

end Galilean

end SpaceTimeHWI.Kinetic

end
