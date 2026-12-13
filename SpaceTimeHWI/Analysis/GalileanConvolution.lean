/-
Phase-space Galilean smoothing without any averaging in time.
-/
module

public import SpaceTimeHWI.Analysis.MeasurePreservingAverage
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Galilean phase-space convolution in L1

The shear `(x,v) ↦ (x+t v,v)` preserves phase-space volume. Its corresponding
translations on time times phase space keep time fixed. Actual parameter
averages are identified with the ordinary convolution by the sheared kernel,
before strong L1 convergence is proved. The measure on time may be a
restricted Lebesgue measure, so no extension or averaging in time is assumed.

These are ordinary approximation providers for Appendix A. They do not prove
the kinetic PDE commutation or the force and score correction estimates.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual Galilean shear of phase space, with its explicit inverse. -/
@[expose] noncomputable def galileanShear (t : ℝ) : P ≃ₜ P where
  toFun z := (z.1 + t • z.2, z.2)
  invFun z := (z.1 - t • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (continuous_fst.add (continuous_snd.const_smul t)).prodMk
    continuous_snd
  continuous_invFun := (continuous_fst.sub (continuous_snd.const_smul t)).prodMk
    continuous_snd

/-- The phase-space shear preserves the genuine product Lebesgue measure. -/
theorem measurePreserving_galileanShear (t : ℝ) :
    MeasurePreserving (galileanShear (d := d) t) volume volume := by
  have hskew : MeasurePreserving (fun z : P => (z.1, z.2 + t • z.1))
      ((volume : Measure V).prod volume) ((volume : Measure V).prod volume) :=
    (MeasurePreserving.id (volume : Measure V)).skew_product
      (measurable_snd.add (measurable_fst.const_smul t))
      (Eventually.of_forall fun x =>
        (measurePreserving_add_right (volume : Measure V) (t • x)).map_eq)
  simpa [Measure.volume_eq_prod, galileanShear, Function.comp_def] using
    (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)).comp
      (hskew.comp (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)))

/-- A Galilean translation moves only phase space and leaves time unchanged. -/
@[expose] noncomputable def galileanTranslation (y : P) (z : Z) : Z :=
  (z.1, (z.2.1 - y.1 - z.1 • y.2, z.2.2 - y.2))

/-- Joint continuity in the translation parameter and time-phase point. -/
theorem continuous_galileanTranslation :
    Continuous (Function.uncurry (galileanTranslation (d := d))) :=
  continuous_snd.fst.prodMk
    (((continuous_snd.snd.fst.sub continuous_fst.fst).sub
      (continuous_snd.fst.smul continuous_fst.snd)).prodMk
      (continuous_snd.snd.snd.sub continuous_fst.snd))

/-- The identity translation is exactly the identity, including at the time
endpoints. -/
theorem galileanTranslation_zero (z : Z) :
    galileanTranslation (0 : P) z = z := by
  simp [galileanTranslation]

/-- At every fixed time, the Galilean phase translation preserves Lebesgue
measure. This includes the endpoints of any time interval. -/
theorem measurePreserving_galilean_phase_translation (t : ℝ) (y : P) :
    MeasurePreserving (fun z : P => (z.1 - y.1 - t • y.2, z.2 - y.2))
      volume volume := by
  simpa [Measure.volume_eq_prod, Prod.map_def, sub_add_eq_sub_sub] using
    (measurePreserving_sub_right (volume : Measure V) (y.1 + t • y.2)).prod
      (measurePreserving_sub_right (volume : Measure V) y.2)

/-- Every Galilean translation preserves time measure times phase-space
Lebesgue measure. No translation of the time coordinate is involved. -/
theorem measurePreserving_galileanTranslation (ν : Measure ℝ) [SFinite ν] (y : P) :
    MeasurePreserving (galileanTranslation y) (ν.prod volume) (ν.prod volume) := by
  exact (MeasurePreserving.id ν).skew_product
    (((measurable_snd.fst.sub measurable_const).sub
      (measurable_fst.smul measurable_const)).prodMk
      (measurable_snd.snd.sub measurable_const))
    (Eventually.of_forall fun t => (measurePreserving_galilean_phase_translation t y).map_eq)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The actual sheared-kernel convolution is exactly the Galilean average.
This is a change of variables by the proved measure-preserving shear. -/
theorem galilean_convolution_eq_average (k : P → ℝ) (f : Z → F) (t : ℝ) (z : P) :
    ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => f (t, w))) z =
      ∫ y, k y • f (galileanTranslation y (t, z)) := by
  rw [convolution_lsmul]
  have hchange := (measurePreserving_galileanShear (d := d) t).integral_comp
    (galileanShear t).toMeasurableEquiv.measurableEmbedding
    (fun y : P => k (y.1 - t • y.2, y.2) • f (t, z - y))
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards with y
  change k (y.1 + t • y.2 - t • y.2, y.2) •
    f (t, (z.1 - (y.1 + t • y.2), z.2 - y.2)) =
    k y • f (t, (z.1 - y.1 - t • y.2, z.2 - y.2))
  simp only [add_sub_cancel_right, Prod.mk.eta, sub_add_eq_sub_sub]

omit [CompleteSpace F] in
/-- At a fixed time, the same change of variables gives equality of the
whole phase functions, for use with the genuine L1 quotient. -/
theorem galilean_phase_convolution_eq_average (k : P → ℝ) (f : P → F) (t : ℝ) :
    ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) =
      fun z : P => ∫ y, k y • f (z.1 - y.1 - t • y.2, z.2 - y.2) := by
  funext z
  exact galilean_convolution_eq_average k (fun z : Z => f z.2) t z

/-- The sheared phase convolution is integrable at each fixed time for
integrable phase data. -/
theorem integrable_galilean_phase_convolution (t : ℝ)
    {k : P → ℝ} {f : P → F} (hk : Integrable k volume) (hf : Integrable f volume) :
    Integrable ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)
      volume := by
  have hA : Continuous (fun z : P × P =>
      (z.2.1 - z.1.1 - t • z.1.2, z.2.2 - z.1.2)) :=
    ((continuous_snd.fst.sub continuous_fst.fst).sub
      (continuous_fst.snd.const_smul t)).prodMk
      (continuous_snd.snd.sub continuous_fst.snd)
  have h := integrable_measurePreserving_average hA.measurable
    (measurePreserving_galilean_phase_translation t) hk hf
  simpa only [galilean_phase_convolution_eq_average] using h

/-- The literal Galilean convolution converges strongly in phase-space L1
at every fixed time, with no restriction to interior time points. -/
theorem tendsto_toL1_galilean_phase_convolution (t : ℝ)
    {ι : Type*} {l : Filter ι} {k : ι → P → ℝ} {f : P → F}
    (hk : ∀ i, Integrable (k i) volume) (hf : Integrable f volume)
    (hkn : ∀ i y, 0 ≤ k i y) (hmass : ∀ i, ∫ y, k i y = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 (0 : P)).smallSets) :
    Tendsto (fun i => (integrable_galilean_phase_convolution t (hk i) hf).toL1
      ((fun y : P => k i (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f))
      l (𝓝 (hf.toL1 f)) := by
  have hA : Continuous (fun z : P × P =>
      (z.2.1 - z.1.1 - t • z.1.2, z.2.2 - z.1.2)) :=
    ((continuous_snd.fst.sub continuous_fst.fst).sub
      (continuous_fst.snd.const_smul t)).prodMk
      (continuous_snd.snd.sub continuous_fst.snd)
  have hidentity : ∀ z : P, (z.1 - (0 : P).1 - t • (0 : P).2, z.2 - (0 : P).2) = z := by
    intro z
    simp
  simpa only [galilean_phase_convolution_eq_average] using
    tendsto_toL1_measurePreserving_average_of_support_tendsto hA
      (measurePreserving_galilean_phase_translation t) hidentity hk hf hkn hmass hsupport

/-- The time-dependent phase convolution is an actual jointly integrable
function whenever the original time-phase function and base kernel are L1. -/
theorem integrable_galilean_convolution {ν : Measure ℝ} [SFinite ν]
    {k : P → ℝ} {f : Z → F} (hk : Integrable k volume)
    (hf : Integrable f (ν.prod volume)) :
    Integrable (fun z : Z =>
      ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => f (z.1, w))) z.2) (ν.prod volume) := by
  have h := integrable_measurePreserving_average continuous_galileanTranslation.measurable
    (measurePreserving_galileanTranslation ν) hk hf
  simpa only [galilean_convolution_eq_average] using h

/-- Shrinking normalized base kernels give strong joint L1 convergence of
the literal Galilean phase convolution, with time left fixed. -/
theorem tendsto_toL1_galilean_convolution {ν : Measure ℝ}
    [SFinite ν] [IsLocallyFiniteMeasure ν]
    {ι : Type*} {l : Filter ι} {k : ι → P → ℝ} {f : Z → F}
    (hk : ∀ i, Integrable (k i) volume) (hf : Integrable f (ν.prod volume))
    (hkn : ∀ i y, 0 ≤ k i y) (hmass : ∀ i, ∫ y, k i y = 1)
    (hsupport : Tendsto (fun i => Function.support (k i)) l (𝓝 (0 : P)).smallSets) :
    Tendsto (fun i => (integrable_galilean_convolution (hk i) hf).toL1
      (fun z : Z =>
        ((fun y : P => k i (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => f (z.1, w))) z.2)) l (𝓝 (hf.toL1 f)) := by
  simpa only [galilean_convolution_eq_average] using
    tendsto_toL1_measurePreserving_average_of_support_tendsto
      continuous_galileanTranslation (measurePreserving_galileanTranslation ν)
      galileanTranslation_zero hk hf hkn hmass hsupport

end SpaceTimeHWI.Analysis

end
