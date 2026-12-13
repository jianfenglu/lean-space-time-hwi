module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Algebra

/-!
# Genuine L1 convergence under fiber integration

Fubini supplies integrability of the actual time rates, and the norm inequality
passes spacetime L1 convergence to the time-integrated rates. This ordinary
provider is used in the entropy chain limit.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace SpaceTimeHWI.Analysis

/-- Fiber integration preserves genuine L1 convergence. Integrability of
both the fibers and their time marginals is obtained by Fubini. -/
theorem tendsto_integral_norm_fiber_integral_sub
    {X Y E ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {l : Filter ι} {F : X × Y → E} {Fn : ι → X × Y → E}
    (hF : Integrable F (μ.prod ν)) (hFn : ∀ i, Integrable (Fn i) (μ.prod ν))
    (hlim : Tendsto (fun i => ∫ p, ‖Fn i p - F p‖ ∂μ.prod ν) l (𝓝 0)) :
    Integrable (fun x => ∫ y, F (x, y) ∂ν) μ ∧
      (∀ i, Integrable (fun x => ∫ y, Fn i (x, y) ∂ν) μ) ∧
      Tendsto (fun i => ∫ x, ‖(∫ y, Fn i (x, y) ∂ν) - ∫ y, F (x, y) ∂ν‖ ∂μ)
        l (𝓝 0) := by
  refine ⟨hF.integral_prod_left, fun i => (hFn i).integral_prod_left, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hlim
  intro i
  rw [← integral_fn_integral_sub norm (hFn i) hF]
  rw [integral_prod (f := fun p => ‖Fn i p - F p‖) ((hFn i).sub hF).norm]
  exact integral_mono ((hFn i).sub hF).integral_prod_left.norm
    ((hFn i).sub hF).norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)

end SpaceTimeHWI.Analysis
