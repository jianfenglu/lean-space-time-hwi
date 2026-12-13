/-
Finite action and the actual controlled Hamiltonian drift.
-/
module

public import SpaceTimeHWI.Kinetic.ContinuityEquationLift
public import SpaceTimeHWI.Kinetic.EnergyEmbedding
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integrability supplied by the finite control action

These ordinary providers derive control L2 and L1 from the actual nonnegative
quadratic action. The full controlled Hamiltonian current is locally
integrable on all spacetime, including neighborhoods of endpoint times.
No global integrability of the force or full drift is imposed.

The modified energy then supplies the radial cancellation for the literal
zero-extended lifted drift. Its radial quotient is genuinely integrable
against the actual pushed occupation measure. No path law is assumed or
constructed by these results.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section Action

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {μ : Measure α} {A : α → V}

/-- The finite nonnegative quadratic action gives an actual L2 control. -/
theorem memLp_two_of_quadratic_action (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) : MemLp A 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2
  have hsq : Measurable (fun z => ‖A z‖ ^ 2) := by fun_prop
  exact ⟨hsq.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg ‖A z‖)).2 hfinite⟩

/-- On a finite measure, finite quadratic action also gives actual L1 control. -/
theorem integrable_of_quadratic_action [IsFiniteMeasure μ] (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) : Integrable A μ :=
  (memLp_two_of_quadratic_action hA hfinite).integrable (by norm_num)

end Action

section ControlledHamiltonian

variable {d : ℕ}
local notation "H" => EuclideanSpace ℝ (Fin d)
local notation "P" => WithLp 2 (H × H)
local notation "Q" => WithLp 2 (P × ℝ)

/-- Smoothness of the potential and Borel measurability of the chosen control
give a jointly Borel controlled Hamiltonian drift on the physical phase space. -/
theorem measurable_controlled_hamiltonian_drift {U : H → ℝ}
    (hU : ContDiff ℝ 1 U) {A : ℝ × P → H} (hA : Measurable A) :
    Measurable (fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)) := by
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hU.continuous_fderiv one_ne_zero)
  have hx : Measurable (fun z : ℝ × P => z.2.fst) :=
    (WithLp.fstL 2 ℝ H H).continuous.measurable.comp measurable_snd
  have hv : Measurable (fun z : ℝ × P => z.2.snd) :=
    (WithLp.sndL 2 ℝ H H).continuous.measurable.comp measurable_snd
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.measurable.comp
    (hv.prodMk (((hgrad.measurable.comp hx).neg).add hA))

/-- Finite control action makes the actual spacetime current locally
integrable everywhere. The force is used only through its local continuity. -/
theorem locallyIntegrable_controlled_hamiltonian_current {μ : Measure (ℝ × P)}
    [IsFiniteMeasure μ] {U : H → ℝ} (hU : ContDiff ℝ 1 U)
    {A : ℝ × P → H} (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) :
    LocallyIntegrable
      (fun z => ((1 : ℝ), WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z))) μ := by
  have hgrad : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hU.continuous_fderiv one_ne_zero)
  have hx : Continuous (fun z : ℝ × P => z.2.fst) :=
    (WithLp.fstL 2 ℝ H H).continuous.comp continuous_snd
  have hv : Continuous (fun z : ℝ × P => z.2.snd) :=
    (WithLp.sndL 2 ℝ H H).continuous.comp continuous_snd
  have hham : Continuous
      (fun z : ℝ × P => ((1 : ℝ), WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst))) :=
    continuous_const.prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp
        (hv.prodMk (hgrad.comp hx).neg))
  let L : H →L[ℝ] (ℝ × P) := (ContinuousLinearMap.inr ℝ ℝ P).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H H))
  have hAi := integrable_of_quadratic_action hA hfinite
  have hLi : Integrable (fun z => L (A z)) μ := L.integrable_comp hAi
  apply (hham.locallyIntegrable.add hLi.locallyIntegrable).congr
  exact Eventually.of_forall fun z => by
    change ((1 : ℝ) + 0,
      WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst) + WithLp.toLp 2 (0, A z)) = _
    simp only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]

/-- The literal lifted spacetime current is locally integrable on the whole
ambient space. This includes neighborhoods of both endpoint times. -/
theorem locallyIntegrable_lifted_controlled_current {U : H → ℝ}
    (hU : ContDiff ℝ ∞ U) (c C₀ : ℝ)
    (hE : ∀ z : P, 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
    (μ : Measure (ℝ × P)) [IsFiniteMeasure μ]
    (A : ℝ × P → H) (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) :
    let E : P → ℝ := fun z =>
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
    let ι : P → Q := fun z => WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))
    let b : ℝ × P → P := fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)
    let b' : ℝ × Q → Q := ({z : ℝ × Q | z.2 ∈ range ι}).indicator
      (fun z => fderiv ℝ ι z.2.fst (b (z.1, z.2.fst)))
    LocallyIntegrable (fun z => ((1 : ℝ), b' z))
      (μ.map (fun z => (z.1, ι z.2))) := by
  dsimp only
  let E : P → ℝ := fun z =>
    U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
  let ι : P → Q := fun z => WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))
  let b : ℝ × P → P := fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)
  have hEnergy : ContDiff ℝ ∞ E := contDiff_modified_energy_l2 hU c C₀
  have hpos (z : P) : 0 < 4 * E z - ‖z‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) (modified_energy_l2_radicand_lower_bound U c C₀ z (hE z))
  have hi : ContDiff ℝ ∞ ι := contDiff_energy_embedding hEnergy hpos
  have hemb : IsClosedEmbedding ι := isClosedEmbedding_energy_embedding hEnergy.continuous
  have hπ : Function.LeftInverse (fun y : Q => y.fst) ι := fun _ => rfl
  have hF : ContDiff ℝ ∞ (fun z : ℝ × P => (z.1, ι z.2)) :=
    contDiff_fst.prodMk (hi.comp contDiff_snd)
  have hFemb : IsClosedEmbedding (fun z : ℝ × P => (z.1, ι z.2)) :=
    (show IsClosedEmbedding (id : ℝ → ℝ) from .id).prodMap hemb
  have hJ : LocallyIntegrable (fun z => ((1 : ℝ), b z)) μ :=
    locallyIntegrable_controlled_hamiltonian_current (hU.of_le (by simp)) hA hfinite
  apply locallyIntegrableOn_univ.mp
  apply locallyIntegrableOn_map_current (Ω := ⊤) (Ω' := ⊤)
    (hF.of_le (by simp)) hFemb rfl
    (hJ.locallyIntegrableOn univ)
  rintro ⟨t, z⟩ _htz
  change (1, ({w : ℝ × Q | w.2 ∈ range ι}).indicator
    (fun w => fderiv ℝ ι w.2.fst (b (w.1, w.2.fst))) (t, ι z)) = _
  rw [zero_extension_lifted_drift_on_image hπ b t z]
  have hiz : HasFDerivAt ι (fderiv ℝ ι z) z :=
    (hi.differentiable (by simp) z).hasFDerivAt
  have hsnd : HasFDerivAt (Prod.snd : ℝ × P → P)
      (ContinuousLinearMap.snd ℝ ℝ P) (t, z) := hasFDerivAt_snd
  have hicomp : HasFDerivAt (fun w : ℝ × P => ι w.2)
      ((fderiv ℝ ι z).comp (ContinuousLinearMap.snd ℝ ℝ P)) (t, z) :=
    hiz.comp (t, z) hsnd
  have hd : HasFDerivAt (fun w : ℝ × P => (w.1, ι w.2))
      ((ContinuousLinearMap.fst ℝ ℝ P).prod
        ((fderiv ℝ ι z).comp (ContinuousLinearMap.snd ℝ ℝ P))) (t, z) :=
    hasFDerivAt_fst.prodMk hicomp
  rw [hd.fderiv]
  rfl

/-- Finite action gives the actual radial integrability required after the
energy lift. The controlled force cancels before domination by `c + ‖A‖`. -/
theorem integrable_lifted_radial_quotient {U : H → ℝ}
    (hU : ContDiff ℝ ∞ U) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ)
    (hE : ∀ z : P, 1 + ‖z.fst‖ ^ 2 + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2 ≤
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2)
    (μ : Measure (ℝ × P)) [IsFiniteMeasure μ]
    (A : ℝ × P → H) (hA : Measurable A)
    (hfinite : (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) :
    let E : P → ℝ := fun z =>
      U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
    let ι : P → Q := fun z => WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))
    let b : ℝ × P → P := fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)
    let b' : ℝ × Q → Q := ({z : ℝ × Q | z.2 ∈ range ι}).indicator
      (fun z => fderiv ℝ ι z.2.fst (b (z.1, z.2.fst)))
    Integrable (fun z => |⟪b' z, z.2⟫| / (1 + ‖z.2‖) ^ 2)
      (μ.map (fun z => (z.1, ι z.2))) := by
  dsimp only
  let E : P → ℝ := fun z =>
    U z.fst + c * ‖z.fst‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.snd‖ ^ 2
  let ι : P → Q := fun z => WithLp.toLp 2 (z, Real.sqrt (4 * E z - ‖z‖ ^ 2))
  let b : ℝ × P → P := fun z => WithLp.toLp 2 (z.2.snd, -gradient U z.2.fst + A z)
  let b' : ℝ × Q → Q := ({z : ℝ × Q | z.2 ∈ range ι}).indicator
    (fun z => fderiv ℝ ι z.2.fst (b (z.1, z.2.fst)))
  have hEnergy : ContDiff ℝ ∞ E := contDiff_modified_energy_l2 hU c C₀
  have hpos (z : P) : 0 < 4 * E z - ‖z‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) (modified_energy_l2_radicand_lower_bound U c C₀ z (hE z))
  have hi : ContDiff ℝ ∞ ι := contDiff_energy_embedding hEnergy hpos
  have hemb : IsClosedEmbedding ι := isClosedEmbedding_energy_embedding hEnergy.continuous
  have hπ : Function.LeftInverse (fun y : Q => y.fst) ι := fun _ => rfl
  have hπcont : Continuous (fun y : Q => y.fst) := (WithLp.fstL 2 ℝ P ℝ).continuous
  have hb : Measurable b := measurable_controlled_hamiltonian_drift (hU.of_le (by simp)) hA
  have hb' : Measurable b' :=
    measurable_zero_extension_lifted_drift (hi.of_le (by simp)) hemb hπcont hb
  have hinner : Measurable (fun z : ℝ × Q => ⟪b' z, z.2⟫) :=
    hb'.inner measurable_snd
  have hq : Measurable (fun z : ℝ × Q => |⟪b' z, z.2⟫| / (1 + ‖z.2‖) ^ 2) :=
    (continuous_abs.measurable.comp hinner).div
      ((measurable_const.add measurable_snd.norm).pow_const 2)
  have hF : Measurable (fun z : ℝ × P => (z.1, ι z.2)) :=
    measurable_fst.prodMk (hi.continuous.measurable.comp measurable_snd)
  apply (integrable_map_measure hq.aestronglyMeasurable hF.aemeasurable).2
  have hAi := integrable_of_quadratic_action hA hfinite
  apply ((integrable_const c).add hAi.norm).mono' (hq.comp hF).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change ‖|⟪b' (z.1, ι z.2), ι z.2⟫| / (1 + ‖ι z.2‖) ^ 2‖ ≤ c + ‖A z‖
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
    dsimp only [b']
    rw [zero_extension_lifted_drift_on_image hπ b z.1 z.2]
    exact modified_energy_embedding_radial_growth_le (hU.of_le (by simp)) hc C₀ hE z.2 (A z)

end ControlledHamiltonian

end SpaceTimeHWI.Kinetic

end
