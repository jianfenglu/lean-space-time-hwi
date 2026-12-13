module
public import SpaceTimeHWI.Kinetic.EntropyChainAssembly
public import SpaceTimeHWI.Analysis.GibbsNormalizedPairing

/-!
# The literal entropy chain for the original density representatives

The complete original-data normalized chain is transferred to the Gibbs
reference and the literal current/weak-gradient quotient. The constructed
gradient is globally measurable and is a genuine weak velocity derivative
of each original density for almost every time. Its pairing has integrable
fibers almost everywhere and a genuinely integrable absolute fiber integral.
No joint measurability of arbitrary original density representatives is
assumed. Finite entropy, absolute continuity and all endpoints are retained.
-/

public section
set_option autoImplicit false
open MeasureTheory InformationTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal Topology ContDiff RealInnerProductSpace Distributions

namespace SpaceTimeHWI.Kinetic
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The original weak kinetic data give the literal current/weak-gradient
entropy chain for the original per-time density representatives. Only the
initial entropy is assumed finite. The actual weak gradient is constructed,
and every closed endpoint is retained. -/
theorem gibbs_source_entropy_chain
    {T : ℝ} (hT : 0 ≤ T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ t, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g t z)
    (hmass : ∀ t, (∫ z, g t z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hlaw : ∀ t, (ν t : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g t z)))
    (hinit : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let B : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    ∃ G : Z → V, StronglyMeasurable G ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasWeakGradientAlong (⊤ : Opens P)
        (ContinuousLinearMap.inr ℝ V V) (g (projIcc 0 T hT t)) (fun z => G (t, z))) ∧
      let R : ℝ → ℝ := fun t => ∫ z,
        ⟪W (t, z), G (t, z)⟫ / g (projIcc 0 T hT t) z ∂μ
      let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable
        (fun z => ⟪W (t, z), G (t, z)⟫ / g (projIcc 0 T hT t) z) μ) ∧
        IntegrableOn (fun t => ∫ z,
          ‖⟪W (t, z), G (t, z)⟫ / g (projIcc 0 T hT t) z‖ ∂μ) (Ioo 0 T) ∧
        IntervalIntegrable R volume 0 T ∧
        (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT t) : Measure P) μ < ⊤ ∧
          Integrable (fun z => g (projIcc 0 T hT t) z * Real.log (g (projIcc 0 T hT t) z)) μ) ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, H t - H s = ∫ u in s..t, R u := by
  intro μ κ f w ρ B Ω hPDE
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨S, hS, _, _, hweak, hJ, hR, hfinite, hAC, hchain⟩ :=
    gibbs_source_normalized_entropy_chain hT U hU hZ hK ν g hg0 hmass hlaw
      hinit W hW hcontrol hFisher hPDE
  let J : Z → ℝ := fun p =>
    ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫
  let G : Z → V := fun p => (w p.2)⁻¹ • S p
  have hw : Measurable w := (contDiff_gibbs_phase_density U hU).continuous.measurable
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hG : StronglyMeasurable G :=
    ((hw.comp measurable_snd).inv).stronglyMeasurable.smul hS
  have hd := narrow_curve_joint_density hT ν μ g hg0 hmass hlaw
  have hμ : μ = (volume : Measure P).withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hprod : τ.prod μ = (τ.prod (volume : Measure P)).withDensity
      (fun p : Z => ENNReal.ofReal (w p.2)) := by
    rw [hμ]
    exact prod_withDensity_right hw.ennreal_ofReal
  have hJg : Integrable (fun p : Z => (w p.2)⁻¹ * J p) (τ.prod μ) := by
    rw [hprod]
    apply (integrable_withDensity_iff_integrable_smul'
      (hw.comp measurable_snd).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hw0 _).le, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hw0 _).ne', one_mul] using hJ
  have hGibbs (u : ℝ) : (∫ z, (w z)⁻¹ * J (u, z) ∂μ) = ∫ z, J (u, z) := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _).le, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hw0 _).ne', one_mul]
  refine ⟨G, hG, hweak, ?_⟩
  intro R H
  have hpair (u : ℝ) (hucc : u ∈ Icc 0 T) :
      (fun z => (w z)⁻¹ * J (u, z)) =ᵐ[μ]
        fun z => ⟪W (u, z), G (u, z)⟫ / g (projIcc 0 T hT u) z := by
    filter_upwards [hd.2.2.2 ⟨u, hucc⟩] with z hz
    change (w z)⁻¹ * J (u, z) =
      ⟪W (u, z), (w z)⁻¹ • S (u, z)⟫ / g (projIcc 0 T hT u) z
    rw [projIcc_of_mem hT hucc, ← hz]
    exact normalized_gibbs_mixed_eq_pairing_div_density (w z) (f (u, z))
      (hw0 z) (hd.2.1 (u, z)) (W (u, z)) (S (u, z))
  have hrate : (fun u => ∫ z, J (u, z)) =ᵐ[τ] R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hucc : u ∈ Icc 0 T := Ioo_subset_Icc_self hu
    rw [← hGibbs u]
    exact integral_congr_ae (hpair u hucc)
  have hfiber : ∀ᵐ t ∂τ, Integrable
      (fun z => ⟪W (t, z), G (t, z)⟫ / g (projIcc 0 T hT t) z) μ := by
    filter_upwards [(integrable_prod_iff hJg.aestronglyMeasurable).mp hJg |>.1,
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact ht.congr (hpair t (Ioo_subset_Icc_self htm))
  have habs : IntegrableOn (fun t => ∫ z,
      ‖⟪W (t, z), G (t, z)⟫ / g (projIcc 0 T hT t) z‖ ∂μ) (Ioo 0 T) := by
    apply hJg.norm.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards [hpair t (Ioo_subset_Icc_self ht)] with z hz
    exact congrArg norm hz
  have hRoriginal : IntervalIntegrable R volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp hR).congr hrate)
  refine ⟨hfiber, habs, hRoriginal, hfinite, hAC, ?_⟩
  intro s hs t ht
  rw [hchain s hs t ht]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2)) hrate


end SpaceTimeHWI.Kinetic

end
