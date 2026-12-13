/-
Genuine L1 product limits from extended L2 convergence.
-/
module

public import SpaceTimeHWI.Analysis.BoundedCoefficient
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Products of strongly converging L2 fields

The actual Hölder map on genuine Lp classes gives L1 convergence of a
continuous bilinear product. The raw-function version identifies its L1
norm with the literal norm integral.

Extended L2 convergence to finite-energy limits itself supplies eventual
L2 membership. The final providers therefore do not assume finite energy
of an initial part of the family. Their conclusions include actual
eventual product integrability. Bounded continuous coefficients may then
converge only in measure, as needed for the local entropy mixed term.

The Hölder representative argument follows the same actual carrier bridge
used in the earlier project weak-square proof; no source convergence or
renormalization identity is postulated by these ordinary providers.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SpaceTimeHWI.Analysis

variable {X E F H ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter ι}

private theorem holder_toLp_eq_bilin
    (B : E →L[ℝ] F →L[ℝ] H) {f : X → E} {g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    B.holderL μ 2 2 1 (hf.toLp f) (hg.toLp g) =
      (B.memLp_of_bilin 1 hf hg).toLp (fun x => B (f x) (g x)) := by
  change B.holder 1 (hf.toLp f) (hg.toLp g) = _
  apply Lp.ext
  filter_upwards [B.coeFn_holder (r := 1) (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp, (B.memLp_of_bilin 1 hf hg).coeFn_toLp]
    with x hB hx hy ht
  rw [hB, hx, hy, ht]

/-- The genuine Hölder map sends two strong L2 limits to a strong L1
limit for any continuous bilinear product. -/
theorem tendsto_toLp_one_bilin_of_toLp_two
    (B : E →L[ℝ] F →L[ℝ] H)
    {f : X → E} {g : X → F} {fn : ι → X → E} {gn : ι → X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ i, MemLp (fn i) 2 μ) (hgn : ∀ i, MemLp (gn i) 2 μ)
    (hf_lim : Tendsto (fun i => (hfn i).toLp (fn i)) l (𝓝 (hf.toLp f)))
    (hg_lim : Tendsto (fun i => (hgn i).toLp (gn i)) l (𝓝 (hg.toLp g))) :
    Tendsto (fun i => (B.memLp_of_bilin 1 (hfn i) (hgn i)).toLp
      (fun x => B (fn i x) (gn i x))) l
      (𝓝 ((B.memLp_of_bilin 1 hf hg).toLp (fun x => B (f x) (g x)))) := by
  have hcont := (B.holderL μ 2 2 1).continuous₂.tendsto (hf.toLp f, hg.toLp g)
  have hlim := hcont.comp (hf_lim.prodMk_nhds hg_lim)
  change Tendsto (fun i => B.holderL μ 2 2 1 ((hfn i).toLp (fn i))
    ((hgn i).toLp (gn i))) l (𝓝 (B.holderL μ 2 2 1 (hf.toLp f) (hg.toLp g))) at hlim
  simpa only [holder_toLp_eq_bilin] using hlim

/-- The product limit is the actual integral of the raw norm difference,
with integrability supplied by the genuine L2 memberships. -/
theorem integral_norm_bilin_sub_tendsto_of_eLpNorm_two
    (B : E →L[ℝ] F →L[ℝ] H)
    {f : X → E} {g : X → F} {fn : ι → X → E} {gn : ι → X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ i, MemLp (fn i) 2 μ) (hgn : ∀ i, MemLp (gn i) 2 μ)
    (hf_lim : Tendsto (fun i => eLpNorm (fn i - f) 2 μ) l (𝓝 0))
    (hg_lim : Tendsto (fun i => eLpNorm (gn i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖B (fn i x) (gn i x) - B (f x) (g x)‖ ∂μ)
      l (𝓝 0) := by
  have hlim := tendsto_toLp_one_bilin_of_toLp_two B hf hg hfn hgn
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hfn f hf).mpr hf_lim)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gn hgn g hg).mpr hg_lim)
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  apply hn.congr
  intro i
  rw [← MemLp.toLp_sub (B.memLp_of_bilin 1 (hfn i) (hgn i)) (B.memLp_of_bilin 1 hf hg)]
  have hi : Integrable (fun x => B (fn i x) (gn i x) - B (f x) (g x)) μ :=
    (memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (hfn i) (hgn i))).sub
      (memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hf hg))
  change ‖hi.toL1 (fun x => B (fn i x) (gn i x) - B (f x) (g x))‖ = _
  exact L1.norm_of_fun_eq_integral_norm hi

/-- Extended L2 convergence to actual L2 limits supplies the integrable
tail itself. No finite-energy or measurability premise for an initial
part of the approximating family is imposed. -/
theorem eventually_integrable_and_integral_norm_bilin_sub_tendsto
    (B : E →L[ℝ] F →L[ℝ] H)
    {f : X → E} {g : X → F} {fn : ι → X → E} {gn : ι → X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_lim : Tendsto (fun i => eLpNorm (fn i - f) 2 μ) l (𝓝 0))
    (hg_lim : Tendsto (fun i => eLpNorm (gn i - g) 2 μ) l (𝓝 0)) :
    (∀ᶠ i in l, MemLp (fn i) 2 μ ∧ MemLp (gn i) 2 μ ∧
      Integrable (fun x => B (fn i x) (gn i x)) μ) ∧
    Tendsto (fun i => ∫ x, ‖B (fn i x) (gn i x) - B (f x) (g x)‖ ∂μ)
      l (𝓝 0) := by
  classical
  have hfe : ∀ᶠ i in l, MemLp (fn i) 2 μ := by
    filter_upwards [hf_lim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with i hi
    have hdiff : MemLp (fn i - f) 2 μ := memLp_iff.mpr hi
    simpa only [sub_add_cancel] using hdiff.add hf
  have hge : ∀ᶠ i in l, MemLp (gn i) 2 μ := by
    filter_upwards [hg_lim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with i hi
    have hdiff : MemLp (gn i - g) 2 μ := memLp_iff.mpr hi
    simpa only [sub_add_cancel] using hdiff.add hg
  let f' : ι → X → E := fun i => if MemLp (fn i) 2 μ then fn i else f
  let g' : ι → X → F := fun i => if MemLp (gn i) 2 μ then gn i else g
  have hf' (i : ι) : MemLp (f' i) 2 μ := by
    by_cases hi : MemLp (fn i) 2 μ
    · simpa only [f', ite_eq_left hi] using hi
    · simpa only [f', ite_eq_right hi] using hf
  have hg' (i : ι) : MemLp (g' i) 2 μ := by
    by_cases hi : MemLp (gn i) 2 μ
    · simpa only [g', ite_eq_left hi] using hi
    · simpa only [g', ite_eq_right hi] using hg
  have hflim : Tendsto (fun i => eLpNorm (f' i - f) 2 μ) l (𝓝 0) := by
    apply hf_lim.congr'
    filter_upwards [hfe] with i hi
    simp only [f', ite_eq_left hi]
  have hglim : Tendsto (fun i => eLpNorm (g' i - g) 2 μ) l (𝓝 0) := by
    apply hg_lim.congr'
    filter_upwards [hge] with i hi
    simp only [g', ite_eq_left hi]
  constructor
  · filter_upwards [hfe, hge] with i hfi hgi
    exact ⟨hfi, hgi, memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hfi hgi)⟩
  · have hout := integral_norm_bilin_sub_tendsto_of_eLpNorm_two B hf hg hf' hg' hflim hglim
    apply hout.congr'
    filter_upwards [hfe, hge] with i hfi hgi
    simp only [f', g', ite_eq_left hfi, ite_eq_left hgi]

/-- A bounded continuous coefficient converging in measure can multiply
the genuine L1 bilinear limit. This is the mixed-field limit mechanism;
its integrable tail is an explicit conclusion. -/
theorem integral_norm_bounded_comp_bilin_sub_tendsto [l.IsCountablyGenerated]
    (B : E →L[ℝ] F →L[ℝ] H)
    {r : ι → X → ℝ} {r₀ : X → ℝ}
    (hr : ∀ i, AEStronglyMeasurable (r i) μ)
    (hr₀ : AEStronglyMeasurable r₀ μ)
    (hmeasure : TendstoInMeasure μ r l r₀)
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ≥0}
    (hC : ∀ s, ‖a s‖ ≤ C)
    {f : X → E} {g : X → F} {fn : ι → X → E} {gn : ι → X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_lim : Tendsto (fun i => eLpNorm (fn i - f) 2 μ) l (𝓝 0))
    (hg_lim : Tendsto (fun i => eLpNorm (gn i - g) 2 μ) l (𝓝 0)) :
    (∀ᶠ i in l, Integrable (fun x => a (r i x) • B (fn i x) (gn i x)) μ) ∧
    Tendsto (fun i => ∫ x,
      ‖a (r i x) • B (fn i x) (gn i x) - a (r₀ x) • B (f x) (g x)‖ ∂μ)
      l (𝓝 0) := by
  have hp := eventually_integrable_and_integral_norm_bilin_sub_tendsto B hf hg hf_lim hg_lim
  exact integral_norm_bounded_comp_smul_sub_tendsto_of_eventually_integrable
    hr hr₀ hmeasure ha hC (hp.1.mono fun _ hi => hi.2.2)
    (memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hf hg)) hp.2

end SpaceTimeHWI.Analysis

end
