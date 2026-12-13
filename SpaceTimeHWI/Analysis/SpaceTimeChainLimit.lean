module

public import SpaceTimeHWI.Analysis.VectorPrimitive
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Tactic.Ring

/-!
# Limits of endpoint chains under spacetime L1 convergence

Fiber integration and the interval norm bound pass genuine spacetime L1
rate convergence to every primitive endpoint. Convergence of each actual
trace then yields the full limiting endpoint identity and absolute
continuity. Only eventual integrability of the approximating rates is
needed. This general analytic theorem explicitly takes the approximate
identities as inputs; a kinetic source assembly must prove them first.
-/

public section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace SpaceTimeHWI.Analysis

private theorem tendsto_primitive_of_eventual_l1
    {T : ℝ} (hT : 0 ≤ T) {ι : Type*} {l : Filter ι}
    {R : ℝ → ℝ} {Ri : ι → ℝ → ℝ}
    (hRi : ∀ᶠ i in l, IntervalIntegrable (Ri i) volume 0 T)
    (hR : IntervalIntegrable R volume 0 T)
    (hlim : Tendsto (fun i => ∫ t in Ioo 0 T, ‖Ri i t - R t‖) l (𝓝 0))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun i => ∫ u in 0..t, Ri i u) l (𝓝 (∫ u in 0..t, R u)) := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht)
  have hRt := hR.mono_set hsub
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hRi] with i hi
  have hRit := hi.mono_set hsub
  rw [← intervalIntegral.integral_sub hRit hRt]
  calc
    ‖∫ u in 0..t, Ri i u - R u‖ ≤ ∫ u in 0..t, ‖Ri i u - R u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ = ∫ u in Ioo 0 t, ‖Ri i u - R u‖ := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ u in Ioo 0 T, ‖Ri i u - R u‖ :=
      integral_mono_measure
        (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right ht.2))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp (hi.sub hR)).norm

/-- Genuine spacetime L1 convergence of rates and convergence of every
fixed-time trace preserve the complete endpoint chain and absolute
continuity. Approximate rate integrability need only hold eventually.
All endpoint identities of the approximations are actual supplied equations
in this general analytic theorem, not a claim about a kinetic source. -/
theorem absoluteContinuous_endpoint_chain_of_spacetime_l1
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {l : Filter ι} [NeBot l] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ × X → ℝ} {Fi : ι → ℝ × X → ℝ}
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod μ))
    (hFi : ∀ᶠ i in l, Integrable (Fi i) ((volume.restrict (Ioo 0 T)).prod μ))
    (hlim : Tendsto (fun i => ∫ p, ‖Fi i p - F p‖
      ∂(volume.restrict (Ioo 0 T)).prod μ) l (𝓝 0))
    {H : ℝ → ℝ} {Hi : ι → ℝ → ℝ}
    (htrace : ∀ t ∈ Icc 0 T, Tendsto (fun i => Hi i t) l (𝓝 (H t)))
    (hchain : ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      Hi i t - Hi i 0 = ∫ u in 0..t, ∫ x, Fi i (u, x) ∂μ) :
    IntervalIntegrable (fun u => ∫ x, F (u, x) ∂μ) volume 0 T ∧
      AbsolutelyContinuousOnInterval H 0 T ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        H t - H s = ∫ u in s..t, ∫ x, F (u, x) ∂μ := by
  have hR : IntervalIntegrable (fun u => ∫ x, F (u, x) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hF.integral_prod_left
  have hRi : ∀ᶠ i in l, IntervalIntegrable (fun u => ∫ x, Fi i (u, x) ∂μ) volume 0 T :=
    hFi.mono fun _ hi => (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hi.integral_prod_left
  have hfiber : Tendsto (fun i => ∫ t in Ioo 0 T,
      ‖(∫ x, Fi i (t, x) ∂μ) - ∫ x, F (t, x) ∂μ‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _ hlim
    filter_upwards [hFi] with i hi
    rw [← integral_fn_integral_sub norm hi hF]
    rw [integral_prod (f := fun p => ‖Fi i p - F p‖) (hi.sub hF).norm]
    exact integral_mono (hi.sub hF).integral_prod_left.norm (hi.sub hF).norm.integral_prod_left
      (fun t => norm_integral_le_integral_norm _)
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) :
      H t - H 0 = ∫ u in 0..t, ∫ x, F (u, x) ∂μ := by
    have hL := (htrace t ht).sub (htrace 0 ⟨le_rfl, hT⟩)
    have hRlim := tendsto_primitive_of_eventual_l1 hT hRi hR hfiber t ht
    apply tendsto_nhds_unique hL
    apply hRlim.congr'
    exact hchain.mono fun i hi => (hi t ht).symm
  refine ⟨hR, (ac_ae_hasDerivAt_of_intervalIntegral_eq hT hR hbase).1, ?_⟩
  intro s hs t ht
  have hRt := hR.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht))
  have hRs := hR.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using hs))
  calc
    H t - H s = (∫ u in 0..t, ∫ x, F (u, x) ∂μ) -
        ∫ u in 0..s, ∫ x, F (u, x) ∂μ := by
      rw [← hbase t ht, ← hbase s hs]
      ring
    _ = _ := intervalIntegral.integral_interval_sub_left hRt hRs


end SpaceTimeHWI.Analysis

end
