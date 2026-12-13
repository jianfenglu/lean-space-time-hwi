/-
Extended energy of an actual weak directional gradient.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Extended weak-gradient energy

The carrier is the infimum of the actual squared energies of genuine weak
representatives. Absolute continuity of the weighting measure is part of
its declared domain, and weak-gradient uniqueness makes every nonempty
energy set a singleton, including the singleton containing infinity.

The access theorems preserve both infinity cases and derive existence of a
genuine weighted L2 gradient from finiteness. No default gradient is chosen.
This ordinary scalar carrier does not define density-domain Fisher
information, establish time measurability, or assert a paper theorem.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The extended squared energy of the actual weak directional gradient.
The measure domain is restricted to `μ ≪ volume`, where a.e. uniqueness of
weak gradients also makes their weighted energies unique. The proof of this
domain condition carries no numerical information. The infimum over an
empty weak-gradient domain is infinity; no default gradient is chosen. -/
@[expose] noncomputable def weakGradientEnergy (μ : Measure X) (_hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (u : X → ℝ) : ℝ≥0∞ :=
  ⨅ (G : X → V) (_ : HasWeakGradientAlong (⊤ : Opens X) L u G),
    ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ

variable [FiniteDimensional ℝ X] [CompleteSpace V]

/-- Every genuine weak representative computes the carrier exactly,
including when its extended squared energy is infinite. -/
theorem weakGradientEnergy_eq_lintegral (μ : Measure X) (hμ : μ ≪ volume)
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G) :
    weakGradientEnergy μ hμ L u = ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ := by
  unfold weakGradientEnergy
  refine le_antisymm (iInf_le_of_le G (iInf_le_of_le h le_rfl)) ?_
  refine le_iInf fun G' => le_iInf fun h' => ?_
  exact le_of_eq (h.lintegral_norm_sq_eq h'
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hμ))

omit [FiniteDimensional ℝ X] [CompleteSpace V] [BorelSpace X] in
/-- Failure of the genuine weak derivative gives infinity, not a totalized
zero-gradient value. -/
theorem weakGradientEnergy_eq_top_of_not_exists (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (u : X → ℝ)
    (h : ¬ ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G) :
    weakGradientEnergy μ hμ L u = ∞ := by
  apply top_unique
  exact le_iInf fun G => le_iInf fun hG => (h ⟨G, hG⟩).elim

/-- Finiteness itself supplies an actual weak representative and finite
energy; existence is not an additional premise on this equivalence. -/
theorem weakGradientEnergy_lt_top_iff (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (u : X → ℝ) :
    weakGradientEnergy μ hμ L u < ∞ ↔
      ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G ∧
        (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) < ∞ := by
  constructor
  · intro hf
    have hex : ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G := by
      by_contra hn
      exact hf.ne (weakGradientEnergy_eq_top_of_not_exists μ hμ L u hn)
    obtain ⟨G, hG⟩ := hex
    exact ⟨G, hG, (weakGradientEnergy_eq_lintegral μ hμ hG) ▸ hf⟩
  · rintro ⟨G, hG, hf⟩
    rwa [weakGradientEnergy_eq_lintegral μ hμ hG]

/-- The finite carrier is equivalent to a genuine weak derivative belonging
to the actual weighted L2 space. Measurability is derived from the weak
relation and absolute continuity of the weighting measure. -/
theorem weakGradientEnergy_lt_top_iff_exists_memLp (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (u : X → ℝ) :
    weakGradientEnergy μ hμ L u < ∞ ↔
      ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G ∧ MemLp G 2 μ := by
  rw [weakGradientEnergy_lt_top_iff]
  constructor
  · rintro ⟨G, hG, hf⟩
    have hGm : AEStronglyMeasurable G μ :=
      (locallyIntegrableOn_univ.mp hG.2.1).aestronglyMeasurable.mono_ac hμ
    refine ⟨G, hG, (memLp_two_iff_integrable_sq_norm hGm).mpr ?_⟩
    exact (lintegral_ofReal_ne_top_iff_integrable (hGm.norm.pow 2)
      (Eventually.of_forall fun x => sq_nonneg ‖G x‖)).mp hf.ne
  · rintro ⟨G, hG, hG2⟩
    refine ⟨G, hG, lt_top_iff_ne_top.mpr ?_⟩
    exact (lintegral_ofReal_ne_top_iff_integrable (hG2.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun x => sq_nonneg ‖G x‖)).mpr
      ((memLp_two_iff_integrable_sq_norm hG2.aestronglyMeasurable).mp hG2)

omit [FiniteDimensional ℝ X] [CompleteSpace V] [BorelSpace X] in
/-- Changing the scalar representative volume-a.e. leaves the full genuine
weak-gradient domain and hence the extended carrier unchanged. -/
theorem weakGradientEnergy_congr_ae (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) {u u' : X → ℝ} (hu : u =ᵐ[volume] u') :
    weakGradientEnergy μ hμ L u = weakGradientEnergy μ hμ L u' := by
  have hu' : u =ᵐ[volume.restrict (⊤ : Opens X)] u' := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu
  unfold weakGradientEnergy
  apply le_antisymm
  · refine le_iInf fun G => le_iInf fun hG => ?_
    exact iInf_le_of_le G
      (iInf_le_of_le (hG.congr_ae hu'.symm EventuallyEq.rfl) le_rfl)
  · refine le_iInf fun G => le_iInf fun hG => ?_
    exact iInf_le_of_le G
      (iInf_le_of_le (hG.congr_ae hu' EventuallyEq.rfl) le_rfl)

/-- The top value covers both absence of a weak derivative and existence
only with infinite squared energy. -/
theorem weakGradientEnergy_eq_top_iff (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (u : X → ℝ) :
    weakGradientEnergy μ hμ L u = ∞ ↔
      (¬ ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G) ∨
        ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G ∧
          (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) = ∞ := by
  constructor
  · intro htop
    by_cases hex : ∃ G, HasWeakGradientAlong (⊤ : Opens X) L u G
    · obtain ⟨G, hG⟩ := hex
      exact Or.inr ⟨G, hG, (weakGradientEnergy_eq_lintegral μ hμ hG).symm.trans htop⟩
    · exact Or.inl hex
  · rintro (hn | ⟨G, hG, htop⟩)
    · exact weakGradientEnergy_eq_top_of_not_exists μ hμ L u hn
    · exact (weakGradientEnergy_eq_lintegral μ hμ hG).trans htop

/-- Constants have their actual zero weak gradient and zero energy, even
when the constant itself is not globally L2. -/
theorem weakGradientEnergy_const (μ : Measure X) (hμ : μ ≪ volume)
    (L : V →L[ℝ] X) (c : ℝ) : weakGradientEnergy μ hμ L (fun _ => c) = 0 := by
  have h : HasWeakGradientAlong (⊤ : Opens X) L (fun _ => c) (fun _ => (0 : V)) := by
    apply hasWeakGradientAlong_of_contDiff contDiff_const continuous_const
    intro x v
    simp only [fderiv_const_apply, zero_apply, inner_zero_left]
  rw [weakGradientEnergy_eq_lintegral μ hμ h]
  simp

end SpaceTimeHWI.Analysis

end
