/-
Galilean translation and averaging of the actual weak kinetic current.
-/
module

public import SpaceTimeHWI.Kinetic.ContinuityEquationLift
public import SpaceTimeHWI.Analysis.GalileanConvolution
import SpaceTimeHWI.Analysis.WeakDivergenceAverage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel

public section

open MeasureTheory Filter TopologicalSpace
open SpaceTimeHWI.Analysis
open scoped Distributions ContDiff Topology Convolution

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private instance phaseVolume_isAddHaarMeasure : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance phaseVolume_isNegInvariant : (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The actual negative-parameter Galilean translation is the inverse. -/
theorem galileanTranslation_neg (y : P) (z : Z) :
    galileanTranslation y (galileanTranslation (-y) z) = z := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (z.2.1 - (-y.1) - z.1 • (-y.2)) - y.1 - z.1 • y.2 = z.2.1
      simp only [smul_neg, sub_neg_eq_add]
      abel
    · change z.2.2 - (-y.2) - y.2 = z.2.2
      simp

/-- The fixed-parameter spacetime translation is a smooth affine map. -/
theorem contDiff_galileanTranslation (y : P) :
    ContDiff ℝ ∞ (galileanTranslation y) :=
  contDiff_fst.prodMk
    (((contDiff_snd.fst.sub contDiff_const).sub
      (contDiff_fst.smul contDiff_const)).prodMk
      (contDiff_snd.snd.sub contDiff_const))

/-- The derivative has the time-to-space shear term and leaves the
velocity direction unchanged. -/
theorem fderiv_galileanTranslation_apply (y : P) (z w : Z) :
    fderiv ℝ (galileanTranslation y) z w =
      (w.1, (w.2.1 - w.1 • y.2, w.2.2)) := by
  let Lt := ContinuousLinearMap.fst ℝ ℝ P
  let Lx := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ P)
  let Lv := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ P)
  have ht : HasFDerivAt (fun a : Z => a.1) Lt z := hasFDerivAt_fst
  have hx : HasFDerivAt (fun a : Z => a.2.1) Lx z :=
    hasFDerivAt_fst.comp z hasFDerivAt_snd
  have hv : HasFDerivAt (fun a : Z => a.2.2) Lv z :=
    hasFDerivAt_snd.comp z hasFDerivAt_snd
  have hd : HasFDerivAt (galileanTranslation y)
      (Lt.prod ((Lx - Lt.smulRight y.2).prod Lv)) z :=
    ht.prodMk (((hx.sub_const y.1).sub (ht.smul_const y.2)).prodMk (hv.sub_const y.2))
  rw [hd.fderiv]
  rfl

/-- A fixed Galilean translation preserves the actual kinetic current
equation. Local integrability of the new current follows from the proved
smooth closed-embedding transport theorem. The density and current need
not be smooth. -/
theorem hasWeakDivergenceZero_galilean_translate
    {a b : ℝ} {r : Z → ℝ} {B : Z → V}
    (h : HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (r z, (r z • z.2.2, B z)))) (y : P) :
    HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (r (galileanTranslation y z),
        (r (galileanTranslation y z) • z.2.2, B (galileanTranslation y z)))) := by
  let e : Z ≃ₜ Z :=
    { toFun := galileanTranslation (-y)
      invFun := galileanTranslation y
      left_inv := galileanTranslation_neg y
      right_inv := fun z => by simpa only [neg_neg] using galileanTranslation_neg (-y) z
      continuous_toFun := (contDiff_galileanTranslation (-y)).continuous
      continuous_invFun := (contDiff_galileanTranslation y).continuous }
  have hmp : MeasurePreserving (galileanTranslation (-y)) (volume : Measure Z) volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_galileanTranslation (volume : Measure ℝ) (-y)
  have hpush : ∀ z ∈ (Set.Ioo a b ×ˢ (Set.univ : Set P)),
      (r (galileanTranslation y (galileanTranslation (-y) z)),
        (r (galileanTranslation y (galileanTranslation (-y) z)) •
          (galileanTranslation (-y) z).2.2,
          B (galileanTranslation y (galileanTranslation (-y) z)))) =
      fderiv ℝ (galileanTranslation (-y)) z (r z, (r z • z.2.2, B z)) := by
    intro z _hz
    rw [galileanTranslation_neg, fderiv_galileanTranslation_apply]
    change (r z, (r z • (z.2.2 - (-y.2)), B z)) =
      (r z, (r z • z.2.2 - r z • (-y.2), B z))
    simp only [sub_neg_eq_add, smul_add, smul_neg]
  have hp := hasWeakDivergenceZero_map_current
    (Ω' := ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩)
    (J' := fun z => (r (galileanTranslation y z),
      (r (galileanTranslation y z) • z.2.2, B (galileanTranslation y z))))
    (contDiff_galileanTranslation (-y)) e.isClosedEmbedding rfl h hpush
  simpa only [hmp.map_eq] using hp

/-- The actual translated kinetic current is product-integrable over a
compact parameter support and compact observation region. In particular,
the force current is needed only locally on the time strip. -/
private theorem integrable_weighted_galilean_current_on_compact
    {a b : ℝ} {r : Z → ℝ} {B : Z → V}
    (hr : LocallyIntegrableOn r (Set.Ioo a b ×ˢ (Set.univ : Set P)) volume)
    (hB : LocallyIntegrableOn B (Set.Ioo a b ×ˢ (Set.univ : Set P)) volume)
    {k : P → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    {K : Set Z} (hKΩ : K ⊆ Set.Ioo a b ×ˢ (Set.univ : Set P)) (hK : IsCompact K) :
    Integrable (fun q : P × Z => k q.1 •
      (r (galileanTranslation q.1 q.2),
        (r (galileanTranslation q.1 q.2) • q.2.2.2, B (galileanTranslation q.1 q.2))))
      ((volume : Measure P).prod ((volume : Measure Z).restrict K)) := by
  let Ω : Opens Z := ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
  have hmaps (y : P) : Set.MapsTo (galileanTranslation y) Ω Ω := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hmp (y : P) : MeasurePreserving (galileanTranslation y) (volume : Measure Z) volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_galileanTranslation (volume : Measure ℝ) y
  have hki : Integrable k volume := hk.integrable_of_hasCompactSupport hc
  have hir := integrable_local_measurePreserving_integrand
    continuous_galileanTranslation hmp hmaps hki hc hr hKΩ hK
  have hiB := integrable_local_measurePreserving_integrand
    continuous_galileanTranslation hmp hmaps hki hc hB hKΩ hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun z : Z => z.2.2) from continuous_snd.snd).continuousOn
  have hbound : ∀ᵐ q : P × Z ∂(volume : Measure P).prod ((volume : Measure Z).restrict K),
      ‖q.2.2.2‖ ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)]
      with q hq
    exact hC q.2 hq
  have hiV :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).integrable_of_bilin_of_bdd_right C hir
      (show Continuous (fun q : P × Z => q.2.2.2) from
        continuous_snd.snd.snd).aestronglyMeasurable hbound
  refine (hir.prodMk (hiV.prodMk hiB)).congr (Eventually.of_forall fun q => ?_)
  change (k q.1 * r (galileanTranslation q.1 q.2),
      ((k q.1 * r (galileanTranslation q.1 q.2)) • q.2.2.2,
        k q.1 • B (galileanTranslation q.1 q.2))) =
    (k q.1 * r (galileanTranslation q.1 q.2),
      (k q.1 • (r (galileanTranslation q.1 q.2) • q.2.2.2),
        k q.1 • B (galileanTranslation q.1 q.2)))
  rw [smul_smul]

/-- Compactly supported Galilean averaging preserves the genuine kinetic
weak equation, with all product integrability established from the original
local current integrability. No normalization or positivity of the kernel
is needed for this linear equation. -/
theorem hasWeakDivergenceZero_galilean_average
    {a b : ℝ} {r : Z → ℝ} {B : Z → V}
    (h : HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (r z, (r z • z.2.2, B z))))
    {k : P → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => ∫ y, k y • (r (galileanTranslation y z),
        (r (galileanTranslation y z) • z.2.2, B (galileanTranslation y z)))) := by
  have hr : LocallyIntegrableOn r (Set.Ioo a b ×ˢ (Set.univ : Set P)) volume :=
    (ContinuousLinearMap.fst ℝ ℝ P).locallyIntegrableOn_comp h.1
  have hB : LocallyIntegrableOn B (Set.Ioo a b ×ˢ (Set.univ : Set P)) volume :=
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ P)).locallyIntegrableOn_comp h.1
  apply hasWeakDivergenceZero_parameter_average
    (Eventually.of_forall fun y => hasWeakDivergenceZero_galilean_translate h y)
  intro K hKΩ hK
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
    (integrable_weighted_galilean_current_on_compact hr hB hk hc hKΩ hK).swap

private theorem integrable_galilean_average_of_convolutionExistsAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : P → ℝ} {f : Z → E} {t : ℝ} {z : P}
    (hi : ConvolutionExistsAt (fun y : P => k (y.1 - t • y.2, y.2))
      (fun w => f (t, w)) z (ContinuousLinearMap.lsmul ℝ ℝ) volume) :
    Integrable (fun y : P => k y • f (galileanTranslation y (t, z))) volume := by
  have hchange := (measurePreserving_galileanShear (d := d) t).integrable_comp_of_integrable hi
  refine hchange.congr (Eventually.of_forall fun y => ?_)
  change k (y.1 + t • y.2 - t • y.2, y.2) •
      f (t, (z.1 - (y.1 + t • y.2), z.2 - y.2)) =
    k y • f (t, (z.1 - y.1 - t • y.2, z.2 - y.2))
  simp only [add_sub_cancel_right, Prod.mk.eta, sub_add_eq_sub_sub]

/-- At an actually locally integrable time slice, the vector-valued
Galilean current average is exactly the literal sheared convolution in
each component. All component integral splits use genuine integrability. -/
theorem galilean_current_average_eq_convolution
    {k : P → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    {r : Z → ℝ} {B : Z → V} (t : ℝ)
    (hr : LocallyIntegrable (fun w => r (t, w)) volume)
    (hB : LocallyIntegrable (fun w => B (t, w)) volume) (z : P) :
    (∫ y : P, k y • (r (galileanTranslation y (t, z)),
      (r (galileanTranslation y (t, z)) • z.2, B (galileanTranslation y (t, z))))) =
      (((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) z,
      ((((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) z) • z.2,
        ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => B (t, w))) z)) := by
  let kt (y : P) := k (y.1 - t • y.2, y.2)
  have hkt : Continuous kt := hk.comp
    ((continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd)
  have hct : HasCompactSupport kt := hc.comp_homeomorph (galileanShear t).symm
  have hir := integrable_galilean_average_of_convolutionExistsAt
    (hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt hr z)
  simp only [smul_eq_mul] at hir
  have hiB := integrable_galilean_average_of_convolutionExistsAt
    (hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt hB z)
  calc
    _ = ∫ y : P, (k y * r (galileanTranslation y (t, z)),
        ((k y * r (galileanTranslation y (t, z))) • z.2,
          k y • B (galileanTranslation y (t, z)))) := by
      apply integral_congr_ae
      filter_upwards with y
      change (k y * r (galileanTranslation y (t, z)),
          (k y • (r (galileanTranslation y (t, z)) • z.2),
            k y • B (galileanTranslation y (t, z)))) = _
      rw [smul_smul]
    _ = (∫ y : P, k y * r (galileanTranslation y (t, z)),
        ((∫ y : P, k y * r (galileanTranslation y (t, z))) • z.2,
          ∫ y : P, k y • B (galileanTranslation y (t, z)))) := by
      rw [integral_pair hir ((hir.smul_const z.2).prodMk hiB),
        integral_pair (hir.smul_const z.2) hiB, integral_smul_const]
    _ = _ := by simp only [galilean_convolution_eq_average, smul_eq_mul]

/-- The literal phase convolutions and force correction preserve the actual
kinetic weak equation on the same open time strip. Density and current L1
integrability supply a.e. phase slices; the force is only continuous and is
never assumed bounded or globally integrable against the density. -/
theorem hasWeakDivergenceZero_galilean_force_convolution
    {a b : ℝ} {G : V → V} (hG : Continuous G)
    {r : Z → ℝ} {F : Z → V}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo a b)).prod volume))
    (hF : Integrable F (((volume : Measure ℝ).restrict (Set.Ioo a b)).prod volume))
    (h : HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (r z, (r z • z.2.2, F z - r z • G z.2.1))))
    {k : P → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    let R (z : Z) :=
      ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (z.1, w))) z.2
    let Fk (z : Z) :=
      ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => F (z.1, w))) z.2 + R z • G z.2.1 -
      ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (z.1, w) • G w.1)) z.2
    HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (R z, (R z • z.2.2, Fk z - R z • G z.2.1))) := by
  dsimp only
  let B (z : Z) := F z - r z • G z.2.1
  have hB : HasWeakDivergenceZero
      ⟨Set.Ioo a b ×ˢ (Set.univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun z => (r z, (r z • z.2.2, B z))) := h
  apply (hasWeakDivergenceZero_galilean_average hB hk hc).congr_ae
  have hmeasure : ((volume : Measure ℝ).restrict (Set.Ioo a b)).prod (volume : Measure P) =
      (volume : Measure Z).restrict (Set.Ioo a b ×ˢ Set.univ) := by
    simpa only [← Measure.volume_eq_prod] using
      (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
        (ν := (volume : Measure P)) (Set.Ioo a b))
  have hrslice : ∀ᵐ z : Z ∂(volume : Measure Z).restrict (Set.Ioo a b ×ˢ Set.univ),
      Integrable (fun w => r (z.1, w)) volume := by
    rw [← hmeasure]
    exact Measure.quasiMeasurePreserving_fst.ae hr.prod_right_ae
  have hFslice : ∀ᵐ z : Z ∂(volume : Measure Z).restrict (Set.Ioo a b ×ˢ Set.univ),
      Integrable (fun w => F (z.1, w)) volume := by
    rw [← hmeasure]
    exact Measure.quasiMeasurePreserving_fst.ae hF.prod_right_ae
  filter_upwards [hrslice, hFslice] with z hzr hzF
  have hrG : LocallyIntegrable (fun w : P => r (z.1, w) • G w.1) volume :=
    LocallyIntegrable.smul_continuous (hG.comp continuous_fst) hzr.locallyIntegrable
  have hBslice : LocallyIntegrable (fun w => B (z.1, w)) volume :=
    hzF.locallyIntegrable.sub hrG
  have hpoint := galilean_current_average_eq_convolution hk hc z.1
    hzr.locallyIntegrable hBslice z.2
  simp only [Prod.mk.eta] at hpoint
  rw [hpoint]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · let kt (y : P) := k (y.1 - z.1 • y.2, y.2)
      have hkt : Continuous kt := hk.comp
        ((continuous_fst.sub (continuous_snd.const_smul z.1)).prodMk continuous_snd)
      have hct : HasCompactSupport kt := hc.comp_homeomorph (galileanShear z.1).symm
      have hiF := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        hkt hzF.locallyIntegrable z.2
      have hiG := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt hrG z.2
      have hsplit : (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2 =
          (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => F (z.1, w))) z.2 -
            (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w) • G w.1)) z.2 := by
        simp only [convolution_lsmul, B, smul_sub]
        exact integral_sub hiF hiG
      change (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2 =
        ((kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => F (z.1, w))) z.2 +
          ((kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • G z.2.1 -
          (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w) • G w.1)) z.2) -
          ((kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • G z.2.1
      rw [hsplit]
      abel

end SpaceTimeHWI.Kinetic

end
