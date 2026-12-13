/-
Actual common-observable errors under stationary time extension.
-/
module

public import SpaceTimeHWI.Kinetic.StationaryExtension
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary errors of the stationary extension

The drift of the actual clamped curve equals the original drift on the open
time interval and zero outside it. Its error against one common bounded
continuous observable splits into the original error and two explicit
stationary endpoint contributions. All vector errors are genuinely integrable
before their real integrals are used.

The endpoint contributions are bounded by their time widths times the same
observable's supremum norm. Buffers of width at most twice the smoothing
scale on each side therefore contribute at most four times that scale times
the observable bound. These are ordinary compact-superposition helpers, not
a superposition theorem or a global integrability assertion for the original
unlocalized kinetic drift.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem ae_time_mem_stationary_piece (σ : ProbabilityMeasure E) (u v : ℝ) :
    ∀ᵐ z ∂(volume.restrict (Ioo u v)).prod (σ : Measure E), z.1 ∈ Ioo u v := by
  rw [← Measure.compProd_const]
  exact Measure.ae_compProd_of_ae_fst (Kernel.const ℝ (σ : Measure E))
    measurableSet_Ioo (ae_restrict_mem measurableSet_Ioo)

private theorem integral_norm_stationary_piece_le
    (σ : ProbabilityMeasure E) {u v : ℝ} (huv : u ≤ v)
    (G : (ℝ × E) →ᵇ E) :
    (∫ z, ‖G z‖ ∂(volume.restrict (Ioo u v)).prod (σ : Measure E)) ≤
      (v - u) * ‖G‖ := by
  let η := (volume.restrict (Ioo u v)).prod (σ : Measure E)
  have hmass : η.real univ = v - u := by
    change ((volume.restrict (Ioo u v)).prod (σ : Measure E)).real univ = v - u
    rw [← univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
      probReal_univ, mul_one, Real.volume_real_Ioo_of_le huv]
  calc
    _ ≤ ∫ _z, ‖G‖ ∂η :=
      integral_mono (G.integrable (μ := η)).norm (integrable_const _)
        (fun z => G.norm_coe_le_norm z)
    _ = (v - u) * ‖G‖ := by
      rw [integral_const, smul_eq_mul, hmass]

/-- The actual zero-exterior drift has an integrable error against a common
bounded observable. Its exact error is the original error plus the two
stationary endpoint contributions. Coincident original endpoints are allowed. -/
theorem integral_norm_sub_stationary_extension
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure E)) {B : ℝ × E → E}
    (hB : Integrable B (occupationMeasure hab ν)) (G : (ℝ × E) →ᵇ E) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    let B' := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
    Integrable (fun z => B' z - G z) (occupationMeasure hcd ν') ∧
      (∫ z, ‖B' z - G z‖ ∂occupationMeasure hcd ν') =
        (∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) +
          (∫ z, ‖G z‖ ∂(volume.restrict (Ioo c a)).prod
            (ν ⟨a, le_rfl, hab⟩ : Measure E)) +
          (∫ z, ‖G z‖ ∂(volume.restrict (Ioo b d)).prod
            (ν ⟨b, hab, le_rfl⟩ : Measure E)) := by
  intro hcd ν' B'
  let ηL := (volume.restrict (Ioo c a)).prod (ν ⟨a, le_rfl, hab⟩ : Measure E)
  let η₀ := occupationMeasure hab ν
  let ηR := (volume.restrict (Ioo b d)).prod (ν ⟨b, hab, le_rfl⟩ : Measure E)
  let f := fun z => B' z - G z
  have hleft : f =ᵐ[ηL] fun z => -G z := by
    filter_upwards [ae_time_mem_stationary_piece (ν ⟨a, le_rfl, hab⟩) c a] with z hz
    change ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B z - G z = -G z
    rw [indicator_of_notMem (show z ∉ {z : ℝ × E | z.1 ∈ Ioo a b} from
      fun h => lt_asymm hz.2 h.1)]
    exact zero_sub _
  have hmiddle : f =ᵐ[η₀] fun z => B z - G z := by
    filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
    change ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B z - G z = B z - G z
    rw [indicator_of_mem (show z ∈ {z : ℝ × E | z.1 ∈ Ioo a b} from hz)]
  have hright : f =ᵐ[ηR] fun z => -G z := by
    filter_upwards [ae_time_mem_stationary_piece (ν ⟨b, hab, le_rfl⟩) b d] with z hz
    change ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B z - G z = -G z
    rw [indicator_of_notMem (show z ∉ {z : ℝ × E | z.1 ∈ Ioo a b} from
      fun h => lt_asymm hz.1 h.2)]
    exact zero_sub _
  have hiL : Integrable f ηL := (G.integrable (μ := ηL)).neg.congr hleft.symm
  have hi₀ : Integrable f η₀ := (hB.sub (G.integrable (μ := η₀))).congr hmiddle.symm
  have hiR : Integrable f ηR := (G.integrable (μ := ηR)).neg.congr hright.symm
  have hη : occupationMeasure hcd ν' = (ηL + η₀) + ηR :=
    occupationMeasure_stationary_extension hca hab hbd ν
  refine ⟨?_, ?_⟩
  · rw [hη]
    exact (hiL.add_measure hi₀).add_measure hiR
  · have hnL : (fun z => ‖f z‖) =ᵐ[ηL] fun z => ‖G z‖ := by
      filter_upwards [hleft] with z hz
      rw [hz, norm_neg]
    have hn₀ : (fun z => ‖f z‖) =ᵐ[η₀] fun z => ‖B z - G z‖ := by
      filter_upwards [hmiddle] with z hz
      rw [hz]
    have hnR : (fun z => ‖f z‖) =ᵐ[ηR] fun z => ‖G z‖ := by
      filter_upwards [hright] with z hz
      rw [hz, norm_neg]
    change (∫ z, ‖f z‖ ∂occupationMeasure hcd ν') = _
    rw [hη, integral_add_measure (hiL.norm.add_measure hi₀.norm) hiR.norm,
      integral_add_measure hiL.norm hi₀.norm, integral_congr_ae hnL,
      integral_congr_ae hn₀, integral_congr_ae hnR]
    rw [add_comm (∫ z, ‖G z‖ ∂ηL) (∫ z, ‖B z - G z‖ ∂η₀)]

/-- The two stationary endpoint errors are bounded by their actual time
widths times the supremum norm of the same observable. -/
theorem integral_norm_sub_stationary_extension_le
    {c a b d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (ν : C(Icc a b, ProbabilityMeasure E)) {B : ℝ × E → E}
    (hB : Integrable B (occupationMeasure hab ν)) (G : (ℝ × E) →ᵇ E) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    let B' := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
    Integrable (fun z => B' z - G z) (occupationMeasure hcd ν') ∧
      (∫ z, ‖B' z - G z‖ ∂occupationMeasure hcd ν') ≤
        (∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) +
          ((a - c) + (d - b)) * ‖G‖ := by
  intro hcd ν' B'
  obtain ⟨hi, heq⟩ := integral_norm_sub_stationary_extension hca hab hbd ν hB G
  refine ⟨hi, ?_⟩
  rw [heq]
  have hleft := integral_norm_stationary_piece_le (ν ⟨a, le_rfl, hab⟩) hca G
  have hright := integral_norm_stationary_piece_le (ν ⟨b, hab, le_rfl⟩) hbd G
  calc
    _ ≤ (∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) +
        (a - c) * ‖G‖ + (d - b) * ‖G‖ :=
      add_le_add (add_le_add le_rfl hleft) hright
    _ = _ := by ring

/-- Buffers of width at most `2 * ε` on each side add at most `4 * ε * C`
to the actual common-observable error whenever the observable norm is at most
`C`. This includes zero width and a zero-length original time interval. -/
theorem integral_norm_sub_stationary_extension_le_four_mul
    {c a b d ε C : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hε : 0 ≤ ε) (hleft : a - c ≤ 2 * ε) (hright : d - b ≤ 2 * ε)
    (ν : C(Icc a b, ProbabilityMeasure E)) {B : ℝ × E → E}
    (hB : Integrable B (occupationMeasure hab ν))
    (G : (ℝ × E) →ᵇ E) (hG : ‖G‖ ≤ C) :
    let hcd : c ≤ d := hca.trans (hab.trans hbd)
    let ν' : C(Icc c d, ProbabilityMeasure E) :=
      ⟨fun t => ν (projIcc a b hab (t : ℝ)),
        ν.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
    let B' := ({z : ℝ × E | z.1 ∈ Ioo a b}).indicator B
    Integrable (fun z => B' z - G z) (occupationMeasure hcd ν') ∧
      (∫ z, ‖B' z - G z‖ ∂occupationMeasure hcd ν') ≤
        (∫ z, ‖B z - G z‖ ∂occupationMeasure hab ν) + 4 * ε * C := by
  intro hcd ν' B'
  obtain ⟨hi, hle⟩ := integral_norm_sub_stationary_extension_le hca hab hbd ν hB G
  refine ⟨hi, hle.trans (add_le_add le_rfl ?_)⟩
  have hwidth : (a - c) + (d - b) ≤ 4 * ε := by
    linarith only [hleft, hright]
  exact (mul_le_mul_of_nonneg_right hwidth (norm_nonneg G)).trans
    (mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num) hε))

end SpaceTimeHWI.Kinetic

end
