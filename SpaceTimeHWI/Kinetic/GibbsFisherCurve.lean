/-
Actual narrow Gibbs curves supply measurable full Fisher energy and joint gradients.
-/
module

public import SpaceTimeHWI.Probability.VelocityFisher
public import SpaceTimeHWI.Analysis.WeakGradientEnergyJoint
public import SpaceTimeHWI.Kinetic.CurveDensity

/-!
# Narrow curves and the actual velocity Fisher information

A narrowly continuous probability curve, together with a nonnegative normalized
Gibbs density at every time, supplies measurability of the full extended weak
velocity-gradient energy. Finite integrated energy then supplies a genuinely
jointly measurable product-L2 weak gradient with an exact energy identity.

The original density representatives have no joint measurability assumption.
The proofs construct the canonical joint Radon--Nikodym density from the curve,
then transfer every spatial slice through the strictly positive Gibbs weight.
No existence or measurable selection of weak gradients is an input. Infinite
energy is retained in the measurability statements. These ordinary source-input
bridges support the approximation arguments of Appendix A; they do not assert
any of its numbered lemmas.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-- The actual narrow Gibbs curve determines a measurable full extended
energy for every originally supplied density, with no joint measurability
hypothesis on that family and no derivative or finite-energy premise. -/
theorem narrow_gibbs_original_density_energy_aemeasurable
    {d m : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))
    let hμ : μ ≪ (volume : Measure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) := by
      dsimp only [μ]
      rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
      exact withDensity_absolutelyContinuous _ _
    (∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z) →
      (∀ s, (∫ z, g s z ∂μ) = 1) →
      (∀ s, (ν s : Measure _) = μ.withDensity (fun z => ENNReal.ofReal (g s z))) →
      AEMeasurable (fun t => (4 : ℝ≥0∞) * weakGradientEnergy μ hμ
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
        (fun z => Real.sqrt (g (projIcc a b hab t) z))) τ := by
  intro μ hμ hg0 hmass hν
  let κ := probabilityCurveKernel hab ν
  let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  have hrn := narrow_curve_joint_density hab ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc a b, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc a b hab t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc a b hab t))).aemeasurable
      (hg0 (projIcc a b hab t))
    exact hν (projIcc a b hab t)
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hmem (t : ℝ) : MemLp (fun z => Real.sqrt (f (t, z))) 2 μ := by
    have ht := (hrn.2.2.1 t).1
    apply (memLp_two_iff_integrable_sq ht.aemeasurable.sqrt.aestronglyMeasurable).mpr
    exact ht.congr (Eventually.of_forall fun z => (Real.sq_sqrt (hrn.2.1 (t, z))).symm)
  have hf' : AEStronglyMeasurable (fun p => Real.sqrt (f p))
      (τ.prod (volume.withDensity (fun z => ENNReal.ofReal (w z)))) := by
    rw [← hμeq]
    exact hrn.1.sqrt.aestronglyMeasurable
  have hmem' (t : ℝ) : MemLp (fun z => Real.sqrt (f (t, z))) 2
      (volume.withDensity (fun z => ENNReal.ofReal (w z))) := by
    rw [← hμeq]
    exact hmem t
  have he := aemeasurable_weakGradientEnergy_sections τ hw hw0
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    hf' hmem'
  change AEMeasurable (fun t => weakGradientEnergy
    (volume.withDensity (fun z => ENNReal.ofReal (w z)))
    (withDensity_absolutelyContinuous volume _)
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
    (fun z => Real.sqrt (f (t, z)))) τ at he
  have he' : AEMeasurable (fun t => weakGradientEnergy μ hμ
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
      (fun z => Real.sqrt (f (t, z)))) τ := by
    simpa only [← hμeq] using he
  apply (he'.const_mul 4).congr
  filter_upwards with t
  congr 1
  apply weakGradientEnergy_congr_ae
  have hvol : (fun z => f (t, z)) =ᵐ[volume] g (projIcc a b hab t) :=
    hback.ae_le (hagree t)
  filter_upwards [hvol] with z hz
  exact congrArg Real.sqrt hz


/-- A narrowly continuous actual Gibbs curve and finite integrated extended
energy supply the genuine jointly measurable product-L2 velocity gradient.
Original densities have no joint measurability assumption, and no gradient
existence or selected-gradient measurability is an input. -/
theorem narrow_gibbs_curve_finite_energy_joint_gradient
    {d m : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))
    let hμ : μ ≪ (volume : Measure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) := by
      dsimp only [μ]
      rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
      exact withDensity_absolutelyContinuous _ _
    (∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z) →
      (∀ s, (∫ z, g s z ∂μ) = 1) →
      (∀ s, (ν s : Measure _) = μ.withDensity (fun z => ENNReal.ofReal (g s z))) →
      (∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ hμ
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
        (fun z => Real.sqrt (g (projIcc a b hab t) z)) ∂τ) < (⊤ : ℝ≥0∞) →
      ∃ H : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin m),
        StronglyMeasurable H ∧ MemLp H 2 (τ.prod μ) ∧
        (∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
          (fun z => Real.sqrt (g (projIcc a b hab t) z)) (fun z => H (t, z))) ∧
        (4 : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ) =
          ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ hμ
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))
            (fun z => Real.sqrt (g (projIcc a b hab t) z)) ∂τ := by
  intro μ hμ hg0 hmass hν hfinite
  let L := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let κ := probabilityCurveKernel hab ν
  let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  have hrn := narrow_curve_joint_density hab ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc a b, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc a b hab t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc a b hab t))).aemeasurable
      (hg0 (projIcc a b hab t))
    exact hν (projIcc a b hab t)
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hroot_eq (t : ℝ) : (fun z => Real.sqrt (f (t, z))) =ᵐ[volume]
      fun z => Real.sqrt (g (projIcc a b hab t) z) := by
    have hvol : (fun z => f (t, z)) =ᵐ[volume] g (projIcc a b hab t) :=
      hback.ae_le (hagree t)
    filter_upwards [hvol] with z hz
    exact congrArg Real.sqrt hz
  have hequiv (t : ℝ) : weakGradientEnergy μ hμ L (fun z => Real.sqrt (f (t, z))) =
      weakGradientEnergy μ hμ L (fun z => Real.sqrt (g (projIcc a b hab t) z)) :=
    weakGradientEnergy_congr_ae μ hμ L (hroot_eq t)
  have hmem (t : ℝ) : MemLp (fun z => Real.sqrt (f (t, z))) 2 μ := by
    have ht := (hrn.2.2.1 t).1
    apply (memLp_two_iff_integrable_sq ht.aemeasurable.sqrt.aestronglyMeasurable).mpr
    exact ht.congr (Eventually.of_forall fun z => (Real.sq_sqrt (hrn.2.1 (t, z))).symm)
  have hf' : AEStronglyMeasurable (fun p => Real.sqrt (f p))
      (τ.prod (volume.withDensity (fun z => ENNReal.ofReal (w z)))) := by
    rw [← hμeq]
    exact hrn.1.sqrt.aestronglyMeasurable
  have hmem' (t : ℝ) : MemLp (fun z => Real.sqrt (f (t, z))) 2
      (volume.withDensity (fun z => ENNReal.ofReal (w z))) := by
    rw [← hμeq]
    exact hmem t
  have hfE : (∫⁻ t, weakGradientEnergy μ hμ L
      (fun z => Real.sqrt (f (t, z))) ∂τ) < (⊤ : ℝ≥0∞) := by
    apply lt_of_le_of_lt (lintegral_mono fun t => ?_) hfinite
    rw [hequiv t]
    exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  have hfE' : (∫⁻ t, weakGradientEnergy
      (volume.withDensity (fun z => ENNReal.ofReal (w z)))
      (withDensity_absolutelyContinuous volume _) L
      (fun z => Real.sqrt (f (t, z))) ∂τ) < (⊤ : ℝ≥0∞) := by
    simpa only [← hμeq] using hfE
  obtain ⟨H, hH, hweak, hH2, hHeq⟩ :=
    exists_joint_memLp_weakGradient_of_finite_energy hw hw0 L hf' hmem' hfE'
  simp only [← hμeq] at hH2 hHeq
  refine ⟨H, hH, hH2, ?_, ?_⟩
  · filter_upwards [hweak] with t ht
    exact ht.congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hroot_eq t)
      EventuallyEq.rfl
  · rw [hHeq, ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)]
    apply lintegral_congr_ae
    filter_upwards with t
    rw [hequiv t]


/-- Source time measurability follows from the actual narrow curve. Its
original density representatives need not be jointly measurable. -/
theorem narrow_curve_fisher_aemeasurable
    {d : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z))) :
    AEMeasurable (fun t => velocityFisherInformation U hZ (g (projIcc a b hab t))
      (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t))) τ := by
  simpa only [velocityFisherInformation] using
    narrow_gibbs_original_density_energy_aemeasurable
      hab τ U hU hZ ν g hg0 hmass hν

/-- Finite integrated source Fisher supplies a genuine joint product-L2
velocity gradient, preserving the actual original density on a.e. slice. -/
theorem narrow_curve_fisher_joint_gradient
    {d : ℕ} {a b : ℝ} (hab : a ≤ b) (τ : Measure ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc a b, ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc a b → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (hfinite : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc a b hab t))
      (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) ∂τ) < (⊤ : ℝ≥0∞)) :
    ∃ H : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d), StronglyMeasurable H ∧
      MemLp H 2 (τ.prod ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => Real.sqrt (g (projIcc a b hab t) z)) (fun z => H (t, z))) ∧
      (4 : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2)
        ∂τ.prod ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc a b hab t))
          (hg0 (projIcc a b hab t)) (hmass (projIcc a b hab t)) ∂τ := by
  simpa only [velocityFisherInformation] using
    narrow_gibbs_curve_finite_energy_joint_gradient
      hab τ U hU hZ ν g hg0 hmass hν hfinite

end SpaceTimeHWI.Kinetic

end
