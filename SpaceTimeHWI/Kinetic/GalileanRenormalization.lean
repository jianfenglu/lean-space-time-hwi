/-
Actual local time renormalization of the Galilean-smoothed density ratio.
-/
module

public import SpaceTimeHWI.Kinetic.GalileanMovingTest
public import SpaceTimeHWI.Analysis.SpatialRenormalization
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Time renormalization of actual smoothed density ratios

The density is the literal Galilean moving-kernel integral against the
prescribed probability curve. Dividing by a continuous positive reference
weight gives its actual density ratio. The weak continuity equation supplies
the genuine weak time derivative, joint continuity, and local L1 derivative
through the preceding moving-test providers.

The proved scalar and spatial chain rules therefore apply. The inverse
reference weight is bounded only on the compact test support, and the full
space integrals are justified by actual support and integrability arguments.
No derivative, absolute continuity, or chain identity for the original
unsmoothed density is assumed.

This is the time-chain step for the source local renormalization proof. It
does not identify the time derivative with the spatially integrated
Hamiltonian/velocity-current expression or pass to the smoothing limit.
-/

public section

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Distributions NNReal

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual weak kinetic equation gives the local time-renormalization
formula of its genuinely smoothed density divided by a positive reference
weight. All full-space trace and chain integrals are proved integrable, and
the formula preserves every prescribed endpoint time. -/
theorem galilean_kernel_local_time_renormalization
    {a c : ℝ} (hac : a ≤ c) (ν : C(Icc a c, ProbabilityMeasure P))
    {b : Z → P}
    (hJ : LocallyIntegrable (fun q => ((1 : ℝ), b q)) (occupationMeasure hac ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo a c ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hac ν) b)
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {w : P → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 < w z)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) {C : ℝ≥0} (hC : ∀ r, ‖deriv β r‖₊ ≤ C)
    (ψ : 𝓓((⊤ : Opens P), ℝ)) :
    let R : Z → ℝ := fun p => ∫ y,
      k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
        ∂probabilityCurveKernel hac ν p.1
    let D : Z → ℝ := fun p => ∫ y,
      fderiv ℝ (fun q : Z => k
        (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2))
        (p.1, y) (1, b (p.1, y)) ∂probabilityCurveKernel hac ν p.1
    Integrable (fun p => (ψ p.2 * w p.2) * deriv β (R p / w p.2) * (D p / w p.2))
      ((volume.restrict (Ioo a c)).prod volume) ∧
    (∀ t ∈ Icc a c, Integrable (fun z => (ψ z * w z) * β (R (t, z) / w z)) volume) ∧
    AbsolutelyContinuousOnInterval
      (fun t => ∫ z, (ψ z * w z) * β (R (t, z) / w z)) a c ∧
    ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      (∫ z, (ψ z * w z) * β (R (t, z) / w z)) -
        (∫ z, (ψ z * w z) * β (R (s, z) / w z)) =
      ∫ r in s..t, ∫ z, (ψ z * w z) * deriv β (R (r, z) / w z) * (D (r, z) / w z) := by
  let R : Z → ℝ := fun p => ∫ y,
    k (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
      ∂probabilityCurveKernel hac ν p.1
  let D : Z → ℝ := fun p => ∫ y,
    fderiv ℝ (fun q : Z => k
      (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2))
      (p.1, y) (1, b (p.1, y)) ∂probabilityCurveKernel hac ν p.1
  let g : Z → ℝ := fun p => R p / w p.2
  let G : Z → ℝ := fun p => D p / w p.2
  let Q : Set P := tsupport ψ
  let μ : Measure P := volume.restrict Q
  have hQ : IsCompact Q := ψ.hasCompactSupport
  let : IsFiniteMeasure μ :=
    ⟨by simpa only [μ, Measure.restrict_apply_univ] using hQ.measure_lt_top (μ := volume)⟩
  have hRc : Continuous R := continuous_galilean_kernel_probabilityCurve hac ν hk hkc
  have hgc : Continuous g := hRc.div (hw.comp continuous_snd) (fun p => (hw0 p.2).ne')
  have hDi : Integrable D ((volume.restrict (Ioo a c)).prod μ) :=
    integrable_galilean_kernel_time_derivative hac ν hJ hk hkc hQ
  have hwi : Continuous (fun z => (w z)⁻¹) := hw.inv₀ (fun z => (hw0 z).ne')
  obtain ⟨N, hN⟩ := hQ.exists_bound_of_continuousOn hwi.continuousOn
  have hbound : ∀ᵐ p : Z ∂(volume.restrict (Ioo a c)).prod μ, ‖(w p.2)⁻¹‖ ≤ N := by
    filter_upwards
      [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)] with p hp
    exact hN p.2 hp
  have hGi : Integrable G ((volume.restrict (Ioo a c)).prod μ) := by
    simpa only [G, div_eq_mul_inv, Function.comp_def, mul_comm] using
      hDi.bdd_mul (hwi.comp continuous_snd).aestronglyMeasurable hbound
  have hgt : ∀ t ∈ Icc a c, Integrable (fun z => g (t, z)) μ := by
    intro t _ht
    exact (hgc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hQ
  have hweak : ∀ᵐ z ∂μ, ∀ η : 𝓓(⟨Ioo a c, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a c, deriv η t * g (t, z)) = -(∫ t in Ioo a c, η t * G (t, z)) := by
    apply Eventually.of_forall
    intro z η
    have he := galilean_kernel_probabilityCurve_weak_deriv hac ν hJ h hk hkc z η
    change (∫ t in Ioo a c, deriv η t * R (t, z)) = -(∫ t in Ioo a c, η t * D (t, z)) at he
    change (∫ t in Ioo a c, deriv η t * (R (t, z) / w z)) =
      -(∫ t in Ioo a c, η t * (D (t, z) / w z))
    simp_rw [← mul_div_assoc, integral_div]
    simpa only [neg_div] using congrArg (fun x : ℝ => x / w z) he
  have hcψw : HasCompactSupport (fun z => ψ z * w z) := ψ.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := hcψw.exists_bound_of_continuous (ψ.continuous.mul hw)
  have hlocal := Analysis.spatial_renormalized_integral_eq_sub_of_weak_deriv hac
    hgc.aestronglyMeasurable hgt hGi
    (Eventually.of_forall fun z =>
      (hgc.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hweak hβ hC (ψ.continuous.mul hw).measurable hM
  simp only [Pi.mul_apply] at hlocal
  have htraceZero (t : ℝ) (z : P) (hz : z ∉ Q) : (ψ z * w z) * β (g (t, z)) = 0 := by
    have hz' : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hz', zero_mul, zero_mul]
  have hchainZero (t : ℝ) (z : P) (hz : z ∉ Q) :
      (ψ z * w z) * deriv β (g (t, z)) * G (t, z) = 0 := by
    have hz' : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hz', zero_mul, zero_mul, zero_mul]
  have htraceEq (t : ℝ) :
      (∫ z, (ψ z * w z) * β (g (t, z)) ∂μ) = ∫ z, (ψ z * w z) * β (g (t, z)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (htraceZero t)
  have hchainEq (t : ℝ) :
      (∫ z, (ψ z * w z) * deriv β (g (t, z)) * G (t, z) ∂μ) =
        ∫ z, (ψ z * w z) * deriv β (g (t, z)) * G (t, z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hchainZero t)
  have hchainInt : Integrable
      (fun p : Z => (ψ p.2 * w p.2) * deriv β (g p) * G p)
      ((volume.restrict (Ioo a c)).prod volume) := by
    have hi : IntegrableOn (fun p : Z => (ψ p.2 * w p.2) * deriv β (g p) * G p)
        (univ ×ˢ Q) ((volume.restrict (Ioo a c)).prod volume) := by
      simpa only [IntegrableOn, μ, ← Measure.prod_restrict, Measure.restrict_univ] using hlocal.1
    apply hi.integrable_of_forall_notMem_eq_zero
    intro p hp
    exact hchainZero p.1 p.2 (fun hq => hp ⟨mem_univ _, hq⟩)
  have htraceInt : ∀ t ∈ Icc a c,
      Integrable (fun z => (ψ z * w z) * β (g (t, z))) volume := by
    intro t ht
    have hi : IntegrableOn (fun z => (ψ z * w z) * β (g (t, z))) Q := hlocal.2.1 t ht
    exact hi.integrable_of_forall_notMem_eq_zero (htraceZero t)
  have hAC : AbsolutelyContinuousOnInterval
      (fun t => ∫ z, (ψ z * w z) * β (g (t, z))) a c :=
    hlocal.2.2.1.congr (fun t _ht => htraceEq t)
  refine ⟨hchainInt, htraceInt, hAC, ?_⟩
  intro s hs t ht
  change (∫ z, (ψ z * w z) * β (g (t, z))) -
      (∫ z, (ψ z * w z) * β (g (s, z))) = _
  rw [← htraceEq t, ← htraceEq s, hlocal.2.2.2 s hs t ht]
  apply intervalIntegral.integral_congr
  intro r _hr
  exact hchainEq r

end SpaceTimeHWI.Kinetic

end
