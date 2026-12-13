/-
Integrability and second-moment bounds for the Wasserstein current.
-/
module

public import SpaceTimeHWI.Transport.MapUniqueness
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-!
# A finite current from actual second moments

These ordinary analytic providers derive current integrability from the second
moments of the phase law and the transported target law. The current is the
literal integral of `inner v (x - T x)`. No chosen transport map is defined.
The resulting Cauchy--Schwarz estimate uses the full velocity second moment;
the source's sharper conditional-mean and Fisher-information estimates require
additional arguments.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace SpaceTimeHWI.Transport

section InnerProduct

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}

/-- Two actual L2 functions have an integrable pointwise inner product. -/
theorem integrable_inner_of_memLp_two (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x => norm_inner_le_norm (f x) (g x)))

/-- Integral Cauchy--Schwarz for actual L2 functions, with the two squared
norm integrals visible. -/
theorem integral_inner_sq_le_of_memLp_two (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hfg : (∫ x, inner ℝ (f x) (g x) ∂μ) =
      inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  have hff : (∫ x, ‖f x‖ ^ 2 ∂μ) = inner ℝ (hf.toLp f) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hfx
    rw [hfx, real_inner_self_eq_norm_sq]
  have hgg : (∫ x, ‖g x‖ ^ 2 ∂μ) = inner ℝ (hg.toLp g) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hgx
    rw [hgx, real_inner_self_eq_norm_sq]
  rw [sq_abs, hfg, hff, hgg, pow_two]
  exact real_inner_mul_inner_self_le _ _

end InnerProduct

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A finite phase-space second moment gives an L2 position projection. -/
theorem memLp_position_of_memLp_phase {γ : Measure (E × E)}
    (hγ : MemLp id 2 γ) : MemLp (fun z : E × E => z.1) 2 γ :=
  (ContinuousLinearMap.fst ℝ E E).comp_memLp' hγ

/-- A finite phase-space second moment gives an L2 velocity projection. -/
theorem memLp_velocity_of_memLp_phase {γ : Measure (E × E)}
    (hγ : MemLp id 2 γ) : MemLp (fun z : E × E => z.2) 2 γ :=
  (ContinuousLinearMap.snd ℝ E E).comp_memLp' hγ

/-- The actual spatial marginal inherits the finite second moment. -/
theorem memLp_spatial_marginal {γ : Measure (E × E)} (hγ : MemLp id 2 γ) :
    MemLp id 2 γ.fst :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).2
    (memLp_position_of_memLp_phase hγ)

/-- The target second moment transfers through an actual transport
pushforward and then through the spatial projection. -/
theorem memLp_transported_position {γ : Measure (E × E)} {σ : Measure E}
    (hσ : MemLp id 2 σ) {T : E → E} (hT : Measurable T)
    (hpush : γ.fst.map T = σ) : MemLp (fun z : E × E => T z.1) 2 γ := by
  have hmap : MemLp id 2 (γ.fst.map T) := hpush.symm ▸ hσ
  have hTm : MemLp T 2 γ.fst := hmap.comp_of_map hT.aemeasurable
  exact hTm.comp_of_map measurable_fst.aemeasurable

/-- Position minus transported position is L2, from the two laws' actual
second moments. -/
theorem memLp_displacement_of_transport {γ : Measure (E × E)} {σ : Measure E}
    (hγ : MemLp id 2 γ) (hσ : MemLp id 2 σ) {T : E → E} (hT : Measurable T)
    (hpush : γ.fst.map T = σ) :
    MemLp (fun z : E × E => z.1 - T z.1) 2 γ :=
  (memLp_position_of_memLp_phase hγ).sub (memLp_transported_position hσ hT hpush)

/-- Actual phase and target second moments prove integrability of the current;
integrability is a conclusion, not an additional hypothesis. -/
theorem integrable_current_of_transport {γ : Measure (E × E)} {σ : Measure E}
    (hγ : MemLp id 2 γ) (hσ : MemLp id 2 σ) {T : E → E} (hT : Measurable T)
    (hpush : γ.fst.map T = σ) :
    Integrable (fun z : E × E => inner ℝ z.2 (z.1 - T z.1)) γ :=
  integrable_inner_of_memLp_two (memLp_velocity_of_memLp_phase hγ)
    (memLp_displacement_of_transport hγ hσ hT hpush)

/-- The finite current is bounded by its actual displacement and velocity
energies. This statement does not require optimality of the transport map. -/
theorem current_sq_le_displacement_mul_velocity {γ : Measure (E × E)} {σ : Measure E}
    (hγ : MemLp id 2 γ) (hσ : MemLp id 2 σ) {T : E → E} (hT : Measurable T)
    (hpush : γ.fst.map T = σ) :
    |∫ z, inner ℝ z.2 (z.1 - T z.1) ∂γ| ^ 2 ≤
      (∫ z, ‖z.1 - T z.1‖ ^ 2 ∂γ) * (∫ z, ‖z.2‖ ^ 2 ∂γ) := by
  rw [mul_comm]
  exact integral_inner_sq_le_of_memLp_two (memLp_velocity_of_memLp_phase hγ)
    (memLp_displacement_of_transport hγ hσ hT hpush)

/-- The extended optimal cost equals `ofReal` of the actual displacement
energy. This identity proves finiteness without converting infinity to zero. -/
theorem ofReal_integral_displacement_sq_eq_transportCost
    (γ : ProbabilityMeasure (E × E)) (σ : ProbabilityMeasure E)
    (hγ : MemLp id 2 (γ : Measure (E × E))) (hσ : MemLp id 2 (σ : Measure E))
    {T : E → E} (hT : Measurable T)
    (hpush : (γ : Measure (E × E)).fst.map T = σ)
    (hopt : (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(γ : Measure (E × E)).fst) =
      transportCost 2 (γ.map Prod.fst) σ) :
    ENNReal.ofReal (∫ z, ‖z.1 - T z.1‖ ^ 2 ∂(γ : Measure (E × E))) =
      transportCost 2 (γ.map Prod.fst) σ := by
  have hdisp := memLp_displacement_of_transport hγ hσ hT hpush
  have hcostm : Measurable (fun x : E => edist x (T x) ^ (2 : ℝ)) :=
    (measurable_id.edist hT).pow_const _
  rw [ofReal_integral_eq_lintegral_ofReal hdisp.integrable_norm_pow'
    (Filter.Eventually.of_forall (fun z => sq_nonneg ‖z.1 - T z.1‖))]
  rw [← hopt, Measure.fst, lintegral_map hcostm measurable_fst]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two,
    eDist_eq_eNorm_sub]

/-- An optimal map between the actual finite-moment laws has finite cost,
and its real displacement energy is the real value of that finite cost. -/
theorem finite_transportCost_and_displacement_energy
    (γ : ProbabilityMeasure (E × E)) (σ : ProbabilityMeasure E)
    (hγ : MemLp id 2 (γ : Measure (E × E))) (hσ : MemLp id 2 (σ : Measure E))
    {T : E → E} (hT : Measurable T)
    (hpush : (γ : Measure (E × E)).fst.map T = σ)
    (hopt : (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(γ : Measure (E × E)).fst) =
      transportCost 2 (γ.map Prod.fst) σ) :
    transportCost 2 (γ.map Prod.fst) σ < ∞ ∧
      (∫ z, ‖z.1 - T z.1‖ ^ 2 ∂(γ : Measure (E × E))) =
        (transportCost 2 (γ.map Prod.fst) σ).toReal := by
  have hcost := ofReal_integral_displacement_sq_eq_transportCost γ σ hγ hσ hT hpush hopt
  constructor
  · rw [← hcost]
    exact ENNReal.ofReal_lt_top
  · rw [← hcost, ENNReal.toReal_ofReal (integral_nonneg (fun z => sq_nonneg _))]

/-- The current of an optimal map is bounded by its finite quadratic
transport cost times the actual velocity second moment. -/
theorem current_sq_le_transportCost_mul_velocity
    (γ : ProbabilityMeasure (E × E)) (σ : ProbabilityMeasure E)
    (hγ : MemLp id 2 (γ : Measure (E × E))) (hσ : MemLp id 2 (σ : Measure E))
    {T : E → E} (hT : Measurable T)
    (hpush : (γ : Measure (E × E)).fst.map T = σ)
    (hopt : (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(γ : Measure (E × E)).fst) =
      transportCost 2 (γ.map Prod.fst) σ) :
    |∫ z, inner ℝ z.2 (z.1 - T z.1) ∂(γ : Measure (E × E))| ^ 2 ≤
      (transportCost 2 (γ.map Prod.fst) σ).toReal *
        (∫ z, ‖z.2‖ ^ 2 ∂(γ : Measure (E × E))) := by
  have hbound := current_sq_le_displacement_mul_velocity hγ hσ hT hpush
  rw [(finite_transportCost_and_displacement_energy γ σ hγ hσ hT hpush hopt).2] at hbound
  exact hbound

/-- The same estimate in terms of the actual Wasserstein distance, whose
finiteness is proved before its real value is used. -/
theorem current_sq_le_wasserstein_sq_mul_velocity
    (γ : ProbabilityMeasure (E × E)) (σ : ProbabilityMeasure E)
    (hγ : MemLp id 2 (γ : Measure (E × E))) (hσ : MemLp id 2 (σ : Measure E))
    {T : E → E} (hT : Measurable T)
    (hpush : (γ : Measure (E × E)).fst.map T = σ)
    (hopt : (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(γ : Measure (E × E)).fst) =
      transportCost 2 (γ.map Prod.fst) σ) :
    wasserstein 2 (γ.map Prod.fst) σ < ∞ ∧
      |∫ z, inner ℝ z.2 (z.1 - T z.1) ∂(γ : Measure (E × E))| ^ 2 ≤
        (wasserstein 2 (γ.map Prod.fst) σ).toReal ^ 2 *
          (∫ z, ‖z.2‖ ^ 2 ∂(γ : Measure (E × E))) := by
  have hfinite := (finite_transportCost_and_displacement_energy γ σ hγ hσ hT hpush hopt).1
  have hW : wasserstein 2 (γ.map Prod.fst) σ < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one zero_le_two) hfinite.ne
  have hsq : (wasserstein 2 (γ.map Prod.fst) σ).toReal ^ 2 =
      (transportCost 2 (γ.map Prod.fst) σ).toReal := by
    rw [wasserstein, ← ENNReal.toReal_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  refine ⟨hW, ?_⟩
  rw [hsq]
  exact current_sq_le_transportCost_mul_velocity γ σ hγ hσ hT hpush hopt

private theorem memLp_id_two_of_second_moment {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {η : Measure F}
    (hη : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂η < ∞) : MemLp id 2 η := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    aestronglyMeasurable_id).2
  simpa using hη

/-- Genuine phase and target P2 laws, with absolutely continuous spatial
marginal, admit an optimal map with an integrable current and the finite
Wasserstein/velocity-moment bound. No optimizer or current integrability is
assumed in this existence theorem. -/
theorem exists_optimal_map_current_bound
    (γ : ProbabilityMeasure (E × E)) (σ : ProbabilityMeasure E)
    (hγ2 : ∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(γ : Measure (E × E)) < ∞)
    (hσ2 : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure E) < ∞)
    (hac : (γ : Measure (E × E)).fst ≪ volume) :
    ∃ T : E → E, Measurable T ∧
      (γ : Measure (E × E)).fst.map T = σ ∧
      (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂(γ : Measure (E × E)).fst) =
        transportCost 2 (γ.map Prod.fst) σ ∧
      Integrable (fun z : E × E => inner ℝ z.2 (z.1 - T z.1)) (γ : Measure (E × E)) ∧
      transportCost 2 (γ.map Prod.fst) σ < ∞ ∧
      wasserstein 2 (γ.map Prod.fst) σ < ∞ ∧
      |∫ z, inner ℝ z.2 (z.1 - T z.1) ∂(γ : Measure (E × E))| ^ 2 ≤
        (wasserstein 2 (γ.map Prod.fst) σ).toReal ^ 2 *
          (∫ z, ‖z.2‖ ^ 2 ∂(γ : Measure (E × E))) := by
  have hγ : MemLp id 2 (γ : Measure (E × E)) := memLp_id_two_of_second_moment hγ2
  have hσ : MemLp id 2 (σ : Measure E) := memLp_id_two_of_second_moment hσ2
  have hspatial := memLp_spatial_marginal hγ
  have hspatial2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂((γ.map Prod.fst) : Measure E) < ∞ := by
    simpa [Measure.fst] using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      two_ne_zero ENNReal.ofNat_ne_top hspatial
  obtain ⟨T, hT, hpush, hopt, _⟩ :=
    exists_optimal_map_ae_unique (γ.map Prod.fst) σ hspatial2 hσ2 hac
  exact ⟨T, hT, hpush, hopt, integrable_current_of_transport hγ hσ hT hpush,
    (finite_transportCost_and_displacement_energy γ σ hγ hσ hT hpush hopt).1,
    current_sq_le_wasserstein_sq_mul_velocity γ σ hγ hσ hT hpush hopt⟩

end SpaceTimeHWI.Transport

end
