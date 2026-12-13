/-
Actual quadratic moments and Wasserstein limits on Hilbert product carriers.
-/
module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.NormNum

/-!
# Quadratic joint laws in the Euclidean product metric

The L2 product norm gives an exact extended-valued sum of the two marginal
second moments. Genuine marginal W2 convergence, together with weak convergence
of the joint law, therefore gives joint W2 convergence. All finite-moment
obligations are proved before invoking the finite-moment characterization.
These ordinary providers do not identify an unknown joint weak limit.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.WassersteinWanted

namespace SpaceTimeHWI.Transport

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- The physical product norm has the exact sum-of-squares identity in ENNReal. -/
theorem eNorm_two_withLp_prod (z : WithLp 2 (X × Y)) :
    ‖z‖ₑ ^ (2 : ℝ) = ‖z.fst‖ₑ ^ (2 : ℝ) + ‖z.snd‖ₑ ^ (2 : ℝ) := by
  have h := congrArg ENNReal.ofReal (WithLp.prod_norm_sq_eq_of_L2 z)
  simpa only [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two] using h

variable [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace (WithLp 2 (X × Y))] [BorelSpace (WithLp 2 (X × Y))]

/-- The second moment equals the sum of its actual marginal moments, including infinity. -/
theorem lintegral_two_moment_withLp_prod (π : Measure (WithLp 2 (X × Y))) :
    (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂π) =
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂π.map (fun z => z.fst)) +
      (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂π.map (fun z => z.snd)) := by
  have hfst : Measurable (fun z : WithLp 2 (X × Y) => z.fst) := by fun_prop
  have hsnd : Measurable (fun z : WithLp 2 (X × Y) => z.snd) := by fun_prop
  rw [lintegral_map (by fun_prop) hfst, lintegral_map (by fun_prop) hsnd]
  simp only [eNorm_two_withLp_prod]
  exact lintegral_add_left (by fun_prop) _

variable [CompleteSpace X] [CompleteSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

/-- Weak convergence of actual joint laws and W2 convergence of their two marginals
imply joint W2 convergence in the L2 product metric. -/
theorem tendsto_wasserstein_two_joint_of_marginals
    {πs : ℕ → ProbabilityMeasure (WithLp 2 (X × Y))}
    {π : ProbabilityMeasure (WithLp 2 (X × Y))}
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {νs : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (hμs2 : ∀ n, (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μs n : Measure X)) < ⊤)
    (hμ2 : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure X)) < ⊤)
    (hνs2 : ∀ n, (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(νs n : Measure Y)) < ⊤)
    (hν2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(ν : Measure Y)) < ⊤)
    (hfst : ∀ n, (πs n).map (fun z => z.fst) = μs n)
    (hfstπ : π.map (fun z => z.fst) = μ)
    (hsnd : ∀ n, (πs n).map (fun z => z.snd) = νs n)
    (hsndπ : π.map (fun z => z.snd) = ν)
    (hweak : Tendsto πs atTop (𝓝 π))
    (hμ : Tendsto (fun n => wasserstein 2 (μs n) μ) atTop (𝓝 0))
    (hν : Tendsto (fun n => wasserstein 2 (νs n) ν) atTop (𝓝 0)) :
    Tendsto (fun n => wasserstein 2 (πs n) π) atTop (𝓝 0) := by
  have hmoment (ρ : ProbabilityMeasure (WithLp 2 (X × Y))) :
      (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(ρ : Measure (WithLp 2 (X × Y)))) =
        (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(ρ.map (fun z => z.fst) : Measure X)) +
        (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(ρ.map (fun z => z.snd) : Measure Y)) :=
    lintegral_two_moment_withLp_prod _
  have hπs2 (n : ℕ) :
      (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(πs n : Measure (WithLp 2 (X × Y)))) < ⊤ := by
    rw [hmoment, hfst, hsnd]
    exact ENNReal.add_lt_top.2 ⟨hμs2 n, hνs2 n⟩
  have hπ2 :
      (∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂(π : Measure (WithLp 2 (X × Y)))) < ⊤ := by
    rw [hmoment, hfstπ, hsndπ]
    exact ENNReal.add_lt_top.2 ⟨hμ2, hν2⟩
  have hx := (tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2) (0 : X)
    μs μ (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hμs2)
      (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hμ2)).1 hμ |>.2
  have hy := (tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2) (0 : Y)
    νs ν (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hνs2)
      (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hν2)).1 hν |>.2
  apply (tendsto_wasserstein_iff (by norm_num : (1 : ℝ) ≤ 2)
    (0 : WithLp 2 (X × Y)) πs π
    (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hπs2)
    (by simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using hπ2)).2
  refine ⟨hweak, ?_⟩
  simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg, hmoment, hfst, hsnd,
    hfstπ, hsndπ] using hx.add hy

end SpaceTimeHWI.Transport

end
