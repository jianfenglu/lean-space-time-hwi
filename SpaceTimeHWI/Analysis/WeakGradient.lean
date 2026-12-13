/-
Weak directional gradients with actual compact-test integrals.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak gradients along a linear family of directions

`HasWeakGradientAlong Ω L u G` is the actual distributional derivative
relation: both representatives are locally integrable, and compact smooth
tests satisfy integration by parts in every direction `L v`. Taking `L`
to be the velocity-coordinate inclusion gives the weak velocity derivative
used for the square-root density in Li--Lu, arXiv:2611.04831v2. No spatial
derivative is imposed by that choice of directions.

The relation is invariant under a.e. changes of representatives and its
gradient is unique a.e. No chosen derivative with a default value is defined.
These ordinary foundations do not assert a weak square/chain rule, a Gaussian
log-Sobolev inequality, or the source score-mean identity.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Distributions RealInnerProductSpace Topology ContDiff

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The genuine weak gradient along the directions selected by `L`, relative
to the domain's volume measure. The source uses Euclidean Lebesgue volume. -/
@[expose] def HasWeakGradientAlong [Measure.IsAddHaarMeasure (volume : Measure X)]
    (Ω : Opens X) (L : V →L[ℝ] X)
    (u : X → ℝ) (G : X → V) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn G Ω volume ∧
    ∀ (φ : 𝓓(Ω, ℝ)) (v : V),
      (∫ x in Ω, u x * fderiv ℝ φ x (L v)) =
        -(∫ x in Ω, φ x * ⟪G x, v⟫)

variable [Measure.IsAddHaarMeasure (volume : Measure X)]
  {Ω : Opens X} {L : V →L[ℝ] X} {u u' : X → ℝ} {G G' : X → V}

/-- Both compact-test pairings in the weak derivative relation are genuinely
integrable. This excludes use of a nonintegrable Bochner default value. -/
theorem HasWeakGradientAlong.test_integrable (h : HasWeakGradientAlong Ω L u G)
    (φ : 𝓓(Ω, ℝ)) (v : V) :
    IntegrableOn (fun x => u x * fderiv ℝ φ x (L v)) Ω volume ∧
      IntegrableOn (fun x => φ x * ⟪G x, v⟫) Ω volume := by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hleft : Integrable (fun x => u x * fderiv ℝ φ x (L v)) volume := by
    refine (ψ.integrable_smul h.1).congr (Eventually.of_forall fun x => ?_)
    change ψ x * u x = u x * fderiv ℝ φ x (L v)
    rw [hψ, mul_comm]
  have hright : Integrable (fun x => φ x * ⟪G x, v⟫) volume := by
    refine ((φ.integrable_smul h.2.1).inner_const v).congr
      (Eventually.of_forall fun x => ?_)
    change ⟪φ x • G x, v⟫ = φ x * ⟪G x, v⟫
    simp only [inner_smul_left, conj_trivial]
  exact ⟨hleft.integrableOn, hright.integrableOn⟩

omit [BorelSpace X] in
/-- The weak derivative relation depends only on a.e. representatives on the
declared open domain. -/
theorem HasWeakGradientAlong.congr_ae (h : HasWeakGradientAlong Ω L u G)
    (hu : u =ᵐ[volume.restrict Ω] u') (hG : G =ᵐ[volume.restrict Ω] G') :
    HasWeakGradientAlong Ω L u' G' := by
  refine ⟨h.1.congr hu, h.2.1.congr hG, ?_⟩
  intro φ v
  have hl : (∫ x in Ω, u' x * fderiv ℝ φ x (L v)) =
      ∫ x in Ω, u x * fderiv ℝ φ x (L v) := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  have hr : (∫ x in Ω, φ x * ⟪G' x, v⟫) = ∫ x in Ω, φ x * ⟪G x, v⟫ := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx]
  rw [hl, hr]
  exact h.2.2 φ v

/-- Weak gradients are a.e. unique. The proof identifies actual locally
integrable regular distributions, without assuming a representative equality. -/
theorem HasWeakGradientAlong.unique [FiniteDimensional ℝ X] [CompleteSpace V]
    (h : HasWeakGradientAlong Ω L u G) (h' : HasWeakGradientAlong Ω L u G') :
    G =ᵐ[volume.restrict Ω] G' := by
  have hpair (φ : 𝓓(Ω, ℝ)) :
      (∫ x in Ω, φ x • G x) = ∫ x in Ω, φ x • G' x := by
    apply ext_inner_left ℝ
    intro v
    rw [← integral_inner (φ.integrable_smul h.2.1).integrableOn v,
      ← integral_inner (φ.integrable_smul h'.2.1).integrableOn v]
    simp_rw [inner_smul_right]
    simpa only [real_inner_comm] using
      neg_inj.mp ((h.2.2 φ v).symm.trans (h'.2.2 φ v))
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → G x - G' x = 0 := by
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.sub h'.2.1)
    intro φ hφ hc hs
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hc, hs⟩
    have hout : ∀ x, x ∉ Ω → φ x • (G x - G' x) = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_smul]
    change (∫ x, φ x • (G x - G' x)) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hout]
    simp_rw [smul_sub]
    change (∫ x in Ω, ψ x • G x - ψ x • G' x) = 0
    rw [integral_sub (ψ.integrable_smul h.2.1).integrableOn
      (ψ.integrable_smul h'.2.1).integrableOn, sub_eq_zero]
    exact hpair ψ
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mpr hz] with x hx
  exact sub_eq_zero.mp hx

/-- The extended squared-gradient energy is independent of the chosen weak
representative under every measure absolutely continuous with respect to volume. -/
theorem HasWeakGradientAlong.lintegral_norm_sq_eq [FiniteDimensional ℝ X] [CompleteSpace V]
    (h : HasWeakGradientAlong Ω L u G) (h' : HasWeakGradientAlong Ω L u G')
    {μ : Measure X} (hμ : μ ≪ volume.restrict Ω) :
    (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) = ∫⁻ x, ENNReal.ofReal (‖G' x‖ ^ 2) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hμ.ae_le (h.unique h')] with x hx
  rw [hx]

/-- Multiplying a compact test by a genuine smooth weight gives the weighted
integration-by-parts identity. All three weighted terms are proved integrable. -/
theorem HasWeakGradientAlong.weighted_test
    (h : HasWeakGradientAlong Ω L u G) {w : X → ℝ} (hw : ContDiff ℝ ∞ w)
    (φ : 𝓓(Ω, ℝ)) (v : V) :
    IntegrableOn (fun x => w x * φ x * ⟪G x, v⟫) Ω volume ∧
      IntegrableOn (fun x => w x * u x * fderiv ℝ φ x (L v)) Ω volume ∧
      IntegrableOn (fun x => u x * φ x * fderiv ℝ w x (L v)) Ω volume ∧
      (∫ x in Ω, w x * φ x * ⟪G x, v⟫) =
        -(∫ x in Ω, w x * u x * fderiv ℝ φ x (L v)) -
          ∫ x in Ω, u x * φ x * fderiv ℝ w x (L v) := by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hw φ
  have hψ : (ψ : X → ℝ) = fun x => φ x * w x :=
    TestFunction.bilinLeftCLM_apply _ hw φ
  let η : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hη (x : X) : η x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  let ξ : 𝓓(Ω, ℝ) := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hw η
  have hξ (x : X) : ξ x = fderiv ℝ φ x (L v) * w x := by
    change η x * w x = _
    rw [hη]
  have hDw : ContDiff ℝ ∞ (fun x => fderiv ℝ w x (L v)) :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  let θ : 𝓓(Ω, ℝ) := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hDw φ
  have hθ (x : X) : θ x = φ x * fderiv ℝ w x (L v) := rfl
  have hi₀ : IntegrableOn (fun x => w x * φ x * ⟪G x, v⟫) Ω volume := by
    refine ((ψ.integrable_smul h.2.1).inner_const v).integrableOn.congr
      (Eventually.of_forall fun x => ?_)
    change ⟪ψ x • G x, v⟫ = w x * φ x * ⟪G x, v⟫
    rw [inner_smul_left, conj_trivial, congrFun hψ]
    ring
  have hi₁ : IntegrableOn (fun x => w x * u x * fderiv ℝ φ x (L v)) Ω volume := by
    refine (ξ.integrable_smul h.1).integrableOn.congr (Eventually.of_forall fun x => ?_)
    change ξ x * u x = w x * u x * fderiv ℝ φ x (L v)
    rw [hξ]
    ring
  have hi₂ : IntegrableOn (fun x => u x * φ x * fderiv ℝ w x (L v)) Ω volume := by
    refine (θ.integrable_smul h.1).integrableOn.congr (Eventually.of_forall fun x => ?_)
    change θ x * u x = u x * φ x * fderiv ℝ w x (L v)
    rw [hθ]
    ring
  refine ⟨hi₀, hi₁, hi₂, ?_⟩
  have hD (x : X) : fderiv ℝ ψ x (L v) =
      w x * fderiv ℝ φ x (L v) + φ x * fderiv ℝ w x (L v) := by
    rw [hψ]
    have hd := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt).mul
      (hw.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ ((φ : X → ℝ) * w) x (L v) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hl : (∫ x in Ω, u x * fderiv ℝ ψ x (L v)) =
      (∫ x in Ω, w x * u x * fderiv ℝ φ x (L v)) +
        ∫ x in Ω, u x * φ x * fderiv ℝ w x (L v) := by
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards with x
    rw [hD]
    ring
  have hr : (∫ x in Ω, ψ x * ⟪G x, v⟫) = ∫ x in Ω, w x * φ x * ⟪G x, v⟫ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [congrFun hψ]
    ring
  have hweak := h.2.2 ψ v
  rw [hl, hr] at hweak
  linarith only [hweak]

/-- Classical directional derivatives give the genuine weak relation by
Lebesgue integration by parts. This is a compatibility theorem for smooth
functions, not an extra smoothness premise on a weak source theorem. -/
theorem hasWeakGradientAlong_of_contDiff [FiniteDimensional ℝ X]
    (hu : ContDiff ℝ 1 u) (hG : Continuous G)
    (hderiv : ∀ x v, fderiv ℝ u x (L v) = ⟪G x, v⟫) :
    HasWeakGradientAlong Ω L u G := by
  have hui : LocallyIntegrableOn u Ω volume := hu.continuous.locallyIntegrable.locallyIntegrableOn Ω
  have hGi : LocallyIntegrableOn G Ω volume := hG.locallyIntegrable.locallyIntegrableOn Ω
  refine ⟨hui, hGi, ?_⟩
  intro φ v
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hfg : Integrable (fun x => u x * φ x) volume := by
    simpa only [smul_eq_mul, mul_comm] using φ.integrable_smul hui
  have hfg' : Integrable (fun x => u x * fderiv ℝ φ x (L v)) volume := by
    refine (ψ.integrable_smul hui).congr (Eventually.of_forall fun x => ?_)
    change ψ x * u x = u x * fderiv ℝ φ x (L v)
    rw [hψ, mul_comm]
  have hf'g : Integrable (fun x => fderiv ℝ u x (L v) * φ x) volume := by
    refine ((φ.integrable_smul hGi).inner_const v).congr
      (Eventually.of_forall fun x => ?_)
    change ⟪φ x • G x, v⟫ = fderiv ℝ u x (L v) * φ x
    rw [hderiv, inner_smul_left, conj_trivial, mul_comm]
  have hleftzero : ∀ x, x ∉ Ω → u x * fderiv ℝ φ x (L v) = 0 := by
    intro x hx
    rw [← hψ, ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  have hrightzero : ∀ x, x ∉ Ω → φ x * ⟪G x, v⟫ = 0 := by
    intro x hx
    rw [φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleftzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hrightzero]
  calc
    (∫ x, u x * fderiv ℝ φ x (L v)) =
        -(∫ x, fderiv ℝ u x (L v) * φ x) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
        (fun x _ => hu.differentiable (by decide) x)
        (fun x _ => φ.contDiff.differentiable (by simp) x)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [hderiv, mul_comm]

end SpaceTimeHWI.Analysis

end
