/-
Actual compact-test integration for separated Hamiltonian drifts.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact tests against separated phase drifts

The phase current `(v, A x)` is divergence-free for every continuous force
`A`. This is proved by genuine directional Lebesgue integration by parts on
the two coordinate slices and actual Fubini integrability. No divergence
identity or global force bound is assumed.

This ordinary provider supports the Hamiltonian part of local entropy
renormalization. It makes no regularity assumption on an original weak
density and does not assert the source renormalization theorem.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private theorem integral_fderiv_compact_eq_zero {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : V) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hDi : Integrable (fun x => fderiv ℝ f x v) volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hzero : Integrable (fun x : V => fderiv ℝ (fun _ : V => (1 : ℝ)) x v * f x) := by
    simp only [fderiv_const_apply, zero_apply, zero_mul]
    exact integrable_zero _ _ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hzero
    (by simpa only [one_mul] using hDi)
    (by simpa only [one_mul] using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa only [fderiv_const_apply, zero_apply, zero_mul, one_mul,
    integral_zero, neg_zero] using h

private theorem integrable_compact_fderiv_apply {f : P → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {B : P → P} (hB : Continuous B) :
    Integrable (fun z => fderiv ℝ f z (B z)) volume := by
  apply ((hf.continuous_fderiv one_ne_zero).clm_apply hB).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro z hz
  by_contra hnot
  have hd : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hnot
  exact hz (by
    change fderiv ℝ f z (B z) = 0
    rw [hd, zero_apply])

/-- The actual separated phase drift `(v,A(x))` has zero integral against
the derivative of every compact C1 scalar test. Genuine integrability and
the identity are both conclusions; only continuity of the force is needed. -/
theorem integrable_and_integral_fderiv_separated_drift_eq_zero
    {A : V → V} (hA : Continuous A) {f : P → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun z => fderiv ℝ f z (z.2, A z.1)) volume ∧
      (∫ z, fderiv ℝ f z (z.2, A z.1)) = 0 := by
  let F : P → ℝ := fun z => fderiv ℝ f z (z.2, 0)
  let G : P → ℝ := fun z => fderiv ℝ f z (0, A z.1)
  have hFi : Integrable F volume :=
    integrable_compact_fderiv_apply hf hc (continuous_snd.prodMk continuous_const)
  have hGi : Integrable G volume :=
    integrable_compact_fderiv_apply hf hc
      (continuous_const.prodMk (hA.comp continuous_fst))
  have hsplit (z : P) : fderiv ℝ f z (z.2, A z.1) = F z + G z := by
    rw [show (z.2, A z.1) = (z.2, (0 : V)) + (0, A z.1) by simp]
    exact map_add _ _ _
  have hFzero : (∫ z, F z) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm F
      (by simpa only [Measure.volume_eq_prod] using hFi)]
    have hslice (v : V) : (∫ x, F (x, v)) = 0 := by
      let s : V → P := fun x => (x, v)
      have hs : ContDiff ℝ 1 s := contDiff_id.prodMk contDiff_const
      have hemb : IsClosedEmbedding s :=
        (show Function.LeftInverse Prod.fst s from fun _ => rfl).isClosedEmbedding
          continuous_fst hs.continuous
      have hfc : HasCompactSupport (f ∘ s) := hc.comp_isClosedEmbedding hemb
      have hfd (x : V) : fderiv ℝ (f ∘ s) x v = F (x, v) := by
        have hd := ((hf.differentiable one_ne_zero (s x)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
        rw [hd.fderiv]
        rfl
      simpa only [hfd] using integral_fderiv_compact_eq_zero (hf.comp hs) hfc v
    simp_rw [hslice, integral_zero]
  have hGzero : (∫ z, G z) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod G
      (by simpa only [Measure.volume_eq_prod] using hGi)]
    have hslice (x : V) : (∫ v, G (x, v)) = 0 := by
      let s : V → P := fun v => (x, v)
      have hs : ContDiff ℝ 1 s := contDiff_const.prodMk contDiff_id
      have hemb : IsClosedEmbedding s :=
        (show Function.LeftInverse Prod.snd s from fun _ => rfl).isClosedEmbedding
          continuous_snd hs.continuous
      have hfc : HasCompactSupport (f ∘ s) := hc.comp_isClosedEmbedding hemb
      have hfd (v : V) : fderiv ℝ (f ∘ s) v (A x) = G (x, v) := by
        have hd := ((hf.differentiable one_ne_zero (s v)).hasFDerivAt).comp v
          ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
        rw [hd.fderiv]
        rfl
      simpa only [hfd] using integral_fderiv_compact_eq_zero (hf.comp hs) hfc (A x)
    simp_rw [hslice, integral_zero]
  constructor
  · exact (hFi.add hGi).congr (Eventually.of_forall fun z => (hsplit z).symm)
  · simp_rw [hsplit]
    rw [integral_add hFi hGi, hFzero, hGzero, add_zero]

end SpaceTimeHWI.Analysis

end
