/-
The smooth proper graph embedding used by the kinetic superposition argument.
-/
module

public import SpaceTimeHWI.Kinetic.EnergyDynamics
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The energy graph in a genuine Hilbert product

These ordinary providers prove geometric facts about the literal map
`z ↦ (z, sqrt(4 E(z) - norm(z)^2))`. The ambient space carries the L2
product norm, so its squared norm is exactly the sum of coordinate squares.
No superposition theorem, lifted continuity equation or path-space measure
is assumed or asserted here. The source modified energy will supply the
smoothness and positive-radicand hypotheses through its proved coercivity.
-/

public section

open scoped RealInnerProductSpace
open Topology

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- The literal energy graph has squared radius `4 E`. -/
theorem energy_embedding_norm_sq (E : H → ℝ) (z : H)
    (h : 0 ≤ 4 * E z - ‖z‖ ^ 2) :
    ‖WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))‖ ^ 2 = 4 * E z := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖z‖ ^ 2 + ‖Real.sqrt (4 * E z - ‖z‖ ^ 2)‖ ^ 2 = 4 * E z
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt h]
  ring

/-- Smoothness of the literal graph follows from strict positivity of its
radicand, on the whole declared carrier. -/
theorem contDiff_energy_embedding {n : WithTop ℕ∞} {E : H → ℝ}
    (hE : ContDiff ℝ n E) (hpos : ∀ z, 0 < 4 * E z - ‖z‖ ^ 2) :
    ContDiff ℝ n (fun z ↦ WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))) := by
  have hw : ContDiff ℝ n (fun z ↦ Real.sqrt (4 * E z - ‖z‖ ^ 2)) :=
    ((contDiff_const.mul hE).sub (contDiff_norm_sq ℝ)).sqrt (fun z ↦ (hpos z).ne')
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.contDiff.comp
    (contDiff_id.prodMk hw)

omit [InnerProductSpace ℝ H] in
/-- The graph is closed and the first coordinate is a continuous inverse
on its range. Continuity alone suffices for this topological fact. -/
theorem isClosedEmbedding_energy_embedding {E : H → ℝ} (hE : Continuous E) :
    IsClosedEmbedding
      (fun z ↦ WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))) := by
  have hw : Continuous (fun z ↦ Real.sqrt (4 * E z - ‖z‖ ^ 2)) :=
    ((hE.const_mul 4).sub (continuous_norm.pow 2)).sqrt
  have hgraph : IsClosedEmbedding (fun z ↦ (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))) := by
    refine ⟨isEmbedding_graph hw, ?_⟩
    have hrange : Set.range (fun z ↦ (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))) =
        {p : H × ℝ | Real.sqrt (4 * E p.1 - ‖p.1‖ ^ 2) = p.2} := by
      ext p
      constructor
      · rintro ⟨z, rfl⟩
        rfl
      · intro hp
        exact ⟨p.1, Prod.ext rfl hp⟩
    rw [hrange]
    exact isClosed_eq (hw.comp continuous_fst) continuous_snd
  exact (WithLp.homeomorphProd 2 H ℝ).symm.isClosedEmbedding.comp hgraph

omit [InnerProductSpace ℝ H] in
/-- The literal graph map is proper; compact ambient tests pull back to
compact sets in the source. -/
theorem isProperMap_energy_embedding {E : H → ℝ} (hE : Continuous E) :
    IsProperMap (fun z ↦ WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))) :=
  (isClosedEmbedding_energy_embedding hE).isProperMap

omit [InnerProductSpace ℝ H] in
/-- Compact support is preserved when an ambient test is composed with the
literal energy graph. -/
theorem hasCompactSupport_comp_energy_embedding {E : H → ℝ} (hE : Continuous E)
    {φ : WithLp 2 (H × ℝ) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport
      (fun z ↦ φ (WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2)))) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isProperMap_energy_embedding hE).isCompact_preimage hφ)
  intro z hz
  exact subset_tsupport φ hz

/-- Differentiating the actual squared-radius identity gives the radial
component of the pushed-forward drift, with the exact factor two. -/
theorem inner_fderiv_energy_embedding {E : H → ℝ} (hE : ContDiff ℝ 1 E)
    (hpos : ∀ z, 0 < 4 * E z - ‖z‖ ^ 2) (z b : H) :
    ⟪fderiv ℝ (fun y ↦ WithLp.toLp 2 (y, Real.sqrt (4 * E y - ‖y‖ ^ 2))) z b,
      WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))⟫ =
      2 * fderiv ℝ E z b := by
  let ι := fun y ↦ WithLp.toLp 2 (y, Real.sqrt (4 * E y - ‖y‖ ^ 2))
  have hι : DifferentiableAt ℝ ι z :=
    (contDiff_energy_embedding hE hpos).differentiable (by decide) z
  have heq : (fun y ↦ ‖ι y‖ ^ 2) = fun y ↦ 4 * E y := by
    funext y
    exact energy_embedding_norm_sq E y (hpos y).le
  have hleft := hι.hasFDerivAt.norm_sq
  rw [heq] at hleft
  have hright := ((hE.differentiable (by decide) z).hasFDerivAt).const_mul 4
  have hderiv := congrArg (fun L : H →L[ℝ] ℝ ↦ L b) (hleft.unique hright)
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, innerSL_apply_apply, two_smul] at hderiv
  change ⟪fderiv ℝ ι z b, ι z⟫ = 2 * fderiv ℝ E z b
  rw [real_inner_comm]
  linarith only [hderiv]

omit [InnerProductSpace ℝ H] in
/-- The source coercivity inequality supplies a globally positive graph
radicand when phase space has its physical L2 product norm. -/
theorem modified_energy_l2_radicand_lower_bound (U : H → ℝ) (c C₀ : ℝ)
    (z : WithLp 2 (H × H))
    (hE : 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :
    1 + ‖z‖ ^ 2 ≤
      4 * (U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) -
        ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith only [hE, sq_nonneg ‖z.fst‖]

/-- Smoothness of the literal modified energy on the true L2 phase product. -/
theorem contDiff_modified_energy_l2 {n : WithTop ℕ∞} {U : H → ℝ}
    (hU : ContDiff ℝ n U) (c C₀ : ℝ) :
    ContDiff ℝ n (fun z : WithLp 2 (H × H) ↦
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) := by
  have hx : ContDiff ℝ n (WithLp.fstL 2 ℝ H H) := (WithLp.fstL 2 ℝ H H).contDiff
  have hv : ContDiff ℝ n (WithLp.sndL 2 ℝ H H) := (WithLp.sndL 2 ℝ H H).contDiff
  exact (((hU.comp hx).add (contDiff_const.mul (hx.norm_sq ℝ))).add contDiff_const).add
    (contDiff_const.mul (hv.norm_sq ℝ))

variable [CompleteSpace H]

/-- Changing from the ordinary product to the L2 product preserves the actual
controlled-energy derivative, with its force cancellation. -/
theorem fderiv_modified_energy_l2_controlled_drift {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ) (z : WithLp 2 (H × H)) (A : H) :
    fderiv ℝ (fun y : WithLp 2 (H × H) ↦
      U y.fst + c * ‖y.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.snd‖ ^ 2) z
        (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)) =
      2 * c * ⟪z.fst, z.snd⟫ + ⟪z.snd, A⟫ := by
  let F := fun y : H × H ↦
    U y.1 + c * ‖y.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.2‖ ^ 2
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hF : ContDiff ℝ 1 F :=
    (((hU.comp contDiff_fst).add (contDiff_const.mul (contDiff_fst.norm_sq ℝ))).add
      contDiff_const).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
  have hcomp := ((hF.differentiable (by decide) (L z)).hasFDerivAt).comp z
    L.hasFDerivAt
  change fderiv ℝ (F ∘ L) z (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)) = _
  rw [hcomp.fderiv]
  change fderiv ℝ F (z.fst, z.snd) (z.snd, -gradient U z.fst + A) = _
  exact fderiv_modified_energy_controlled_drift
    (hU.differentiable (by decide) z.fst) c C₀ z.snd A

/-- The lifted controlled drift has the actual radial component used in A.5.
The embedding, derivative and inner product all use the genuine L2 norms. -/
theorem modified_energy_embedding_radial_identity {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) (c C₀ : ℝ)
    (hE : ∀ z : WithLp 2 (H × H),
      1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
        U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
    (z : WithLp 2 (H × H)) (A : H) :
    let E := fun y : WithLp 2 (H × H) ↦
      U y.fst + c * ‖y.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.snd‖ ^ 2
    let ι := fun y ↦ WithLp.toLp 2 (y, Real.sqrt (4 * E y - ‖y‖ ^ 2))
    ⟪fderiv ℝ ι z (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)), ι z⟫ =
      4 * c * ⟪z.fst, z.snd⟫ + 2 * ⟪z.snd, A⟫ := by
  let E := fun y : WithLp 2 (H × H) ↦
    U y.fst + c * ‖y.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.snd‖ ^ 2
  have hpos (y : WithLp 2 (H × H)) : 0 < 4 * E y - ‖y‖ ^ 2 := by
    have hbound := modified_energy_l2_radicand_lower_bound U c C₀ y (hE y)
    exact lt_of_lt_of_le (by positivity) hbound
  dsimp only
  rw [inner_fderiv_energy_embedding (contDiff_modified_energy_l2 hU c C₀) hpos,
    fderiv_modified_energy_l2_controlled_drift hU c C₀ z A]
  ring

/-- The actual lifted drift satisfies the radial estimate with the ambient
Hilbert norm. This is the geometric integrand in the A.5 superposition input. -/
theorem modified_energy_embedding_radial_growth_le {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : WithLp 2 (H × H),
      1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
        U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
    (z : WithLp 2 (H × H)) (A : H) :
    let E := fun y : WithLp 2 (H × H) ↦
      U y.fst + c * ‖y.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.snd‖ ^ 2
    let ι := fun y ↦ WithLp.toLp 2 (y, Real.sqrt (4 * E y - ‖y‖ ^ 2))
    |⟪fderiv ℝ ι z (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)), ι z⟫| /
      (1 + ‖ι z‖) ^ 2 ≤ c + ‖A‖ := by
  let E := fun y : WithLp 2 (H × H) ↦
    U y.fst + c * ‖y.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖y.snd‖ ^ 2
  let ι := fun y ↦ WithLp.toLp 2 (y, Real.sqrt (4 * E y - ‖y‖ ^ 2))
  have hpos : 0 ≤ 4 * E z - ‖z‖ ^ 2 := by
    have hbound := modified_energy_l2_radicand_lower_bound U c C₀ z (hE z)
    exact (by positivity : 0 ≤ 1 + ‖z‖ ^ 2).trans hbound
  have hnorm : ‖ι z‖ = Real.sqrt (4 * E z) := by
    have hsq : ‖ι z‖ ^ 2 = 4 * E z := energy_embedding_norm_sq E z hpos
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  change |⟪fderiv ℝ ι z (WithLp.toLp 2 (z.snd, -gradient U z.fst + A)), ι z⟫| /
    (1 + ‖ι z‖) ^ 2 ≤ c + ‖A‖
  rw [modified_energy_embedding_radial_identity hU c C₀ hE z A, hnorm]
  have hdiff := hU.differentiable (by decide) z.fst
  have hrad := modified_energy_radial_growth_le hdiff hc C₀ z.snd A (hE z)
  rw [fderiv_modified_energy_controlled_drift hdiff c C₀ z.snd A] at hrad
  rw [show 4 * c * ⟪z.fst, z.snd⟫ + 2 * ⟪z.snd, A⟫ =
    2 * (2 * c * ⟪z.fst, z.snd⟫ + ⟪z.snd, A⟫) by ring]
  exact hrad

end SpaceTimeHWI.Kinetic

end
