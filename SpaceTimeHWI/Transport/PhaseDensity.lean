/-
Absolute continuity of physical phase-space spatial marginals.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The actual physical volume and its spatial marginal

The phase carrier has the genuine quadratic `WithLp 2` metric and its
canonical inner-product-space volume. The volume-preserving equivalence
with the ordinary product proves the projection identity. Absolute
continuity then transfers to the spatial marginal even though velocity
volume may be infinite. The proof also covers dimension zero.
-/

public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SpaceTimeHWI.Transport

/-- Absolute continuity of a genuine physical phase law gives absolute
continuity of its spatial marginal under the actual canonical volumes. -/
theorem spatial_marginal_absolutelyContinuous_of_phase
    {d : ℕ} (ν : ProbabilityMeasure (WithLp 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (hν : (ν : Measure (WithLp 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) ≪ volume) :
    (ν.map (fun z => z.fst) : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := WithLp 2 (V × V)
  have hm : Measurable (fun z : P => z.fst) := (WithLp.continuous_fst 2 V V).measurable
  have hvol : (volume : Measure P).map (fun z => z.fst) =
      (volume (univ : Set V)) • (volume : Measure V) := by
    calc
      _ = ((volume : Measure P).map (WithLp.ofLp : P → V × V)).map Prod.fst := by
        rw [Measure.map_map measurable_fst (WithLp.volume_preserving_ofLp V V).measurable]
        rfl
      _ = (volume : Measure (V × V)).map Prod.fst := by
        rw [(WithLp.volume_preserving_ofLp V V).map_eq]
      _ = _ := Measure.map_fst_prod
  rw [ProbabilityMeasure.toMeasure_map]
  have hmap := hν.map hm
  rw [hvol] at hmap
  exact hmap.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

end SpaceTimeHWI.Transport
end
