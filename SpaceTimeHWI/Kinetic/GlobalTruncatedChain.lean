module

public import SpaceTimeHWI.Kinetic.EnergyCutoffRates
import SpaceTimeHWI.Analysis.FiberIntegralL1
import SpaceTimeHWI.Probability.EntropyChainLimit
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing the spatial cutoff from the actual local chain

Modified-energy tests supplied by the Hessian lower bound remove the spatial
cutoff at each fixed entropy truncation. Their actual three rate limits and
the endpoint trace limits yield the genuine global truncated identity. The
compact-test local chain remains an explicit input to this ordinary provider;
no kinetic chain rule or final paper statement is asserted here.
-/

public section
set_option autoImplicit false

open MeasureTheory Filter Set TopologicalSpace
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped Topology ContDiff Distributions

namespace SpaceTimeHWI.Kinetic

private theorem integral_tendsto_of_integrable_l1
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {F : ℕ → X → ℝ}
    (hf : Integrable f μ) (hF : ∀ n, Integrable (F n) μ)
    (hlim : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  rw [← integral_sub (hF n) hf]
  exact norm_integral_le_integral_norm _

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The actual compact-test local renormalization rule implies the global
truncated entropy identity by removing genuine modified-energy tests. The
local rule is explicit input to this ordinary implication. Its kinetic PDE
proof, and the later entropy-index limit, are separate providers. -/
theorem global_truncated_entropy_chain_of_local_renormalization
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure P) [IsProbabilityMeasure μ]
    (g : ℝ → P → ℝ)
    (hg0 : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂μ, 0 ≤ g t z)
    (hmass : ∀ t ∈ Icc 0 T, (∫ z, g t z ∂μ) = 1)
    {q : Z → ℝ} (hq : Integrable q ((volume.restrict (Ioo 0 T)).prod μ))
    (hq0 : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, 0 ≤ q p)
    {W : Z → V} (hW : Integrable W ((volume.restrict (Ioo 0 T)).prod μ))
    {J : Z → ℝ} (hJ : Integrable J ((volume.restrict (Ioo 0 T)).prod μ))
    (hlocal : ∀ ψ : 𝓓((⊤ : Opens P), ℝ), ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (∫ z, ψ z * entropyTruncation n (g t z) ∂μ) -
        (∫ z, ψ z * entropyTruncation n (g 0 z) ∂μ) =
          ∫ u in 0..t, ∫ z,
            entropyTruncation n (q (u, z)) * fderiv ℝ ψ z (z.2, -gradient U z.1) +
              deriv (entropyTruncation n) (q (u, z)) * fderiv ℝ ψ z (0, W (u, z)) +
              ψ z * (entropyCutoff n (q (u, z)) * J (u, z)) ∂μ) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (∫ z, entropyTruncation n (g t z) ∂μ) - (∫ z, entropyTruncation n (g 0 z) ∂μ) =
        ∫ u in 0..t, ∫ z, entropyCutoff n (q (u, z)) * J (u, z) ∂μ := by
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨c, C₀, χ, _, hχ, _, hrange, hone, _, _, hcompact, hrates⟩ :=
    exists_kinetic_energy_cutoffs_with_rate_limits U hU hK τ μ hq hq0 hW hJ
  let E : P → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hE : Measurable E := by apply Continuous.measurable; fun_prop
  let R : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hR (m : ℕ) : 1 ≤ R m := by
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let ψ : ℕ → 𝓓((⊤ : Opens P), ℝ) := fun m => {
    toFun := fun z => χ (E z / R m)
    contDiff' := (hcompact (R m) (zero_lt_one.trans_le (hR m))).2
    hasCompactSupport' := (hcompact (R m) (zero_lt_one.trans_le (hR m))).1
    tsupport_subset' := subset_univ _ }
  intro n t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have htrace (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun m => ∫ z, ψ m z * entropyTruncation n (g s z) ∂μ) atTop
        (𝓝 (∫ z, entropyTruncation n (g s z) ∂μ)) := by
    have hb := integrable_entropyTruncation_of_integral_eq_one (hg0 s hs) (hmass s hs) n
    have hcut := integrable_and_tendsto_l1_energy_cutoff hE.aemeasurable hb hχ.continuous hrange hone
    exact integral_tendsto_of_integrable_l1 hb (fun m => hcut.1 (R m)) (hcut.2.comp hRlim)
  let M : Z → ℝ := fun p => entropyCutoff n (q p) * J p
  let A : ℕ → Z → ℝ := fun m p => entropyTruncation n (q p) *
    fderiv ℝ (ψ m) p.2 (p.2.2, -gradient U p.2.1)
  let B : ℕ → Z → ℝ := fun m p => deriv (entropyTruncation n) (q p) *
    fderiv ℝ (ψ m) p.2 (0, W p)
  let C : ℕ → Z → ℝ := fun m p => ψ m p.2 * M p
  let L : ℕ → Z → ℝ := fun m p => A m p + B m p + C m p
  have hM : Integrable M (τ.prod μ) := by
    apply hJ.bdd_mul (c := (1 : ℝ))
      ((entropyCutoff_contDiff n).continuous.comp_aestronglyMeasurable hq.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (entropyCutoff_nonneg n (q p))]
        using entropyCutoff_le_one n (q p)
  have hA (m : ℕ) : Integrable (A m) (τ.prod μ) := (hrates n).1 (R m) (hR m) |>.1
  have hB (m : ℕ) : Integrable (B m) (τ.prod μ) := (hrates n).1 (R m) (hR m) |>.2
  have hC (m : ℕ) : Integrable (C m) (τ.prod μ) := (hrates n).2.2.2.1 (R m)
  have hL (m : ℕ) : Integrable (L m) (τ.prod μ) := ((hA m).add (hB m)).add (hC m)
  have ha : Tendsto (fun m => ∫ p, ‖A m p‖ ∂τ.prod μ) atTop (𝓝 0) := (hrates n).2.1.comp hRlim
  have hb : Tendsto (fun m => ∫ p, ‖B m p‖ ∂τ.prod μ) atTop (𝓝 0) := (hrates n).2.2.1.comp hRlim
  have hc : Tendsto (fun m => ∫ p, ‖C m p - M p‖ ∂τ.prod μ) atTop (𝓝 0) :=
    (hrates n).2.2.2.2.comp hRlim
  have hlim : Tendsto (fun m => ∫ p, ‖L m p - M p‖ ∂τ.prod μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (by simpa only [add_zero] using (ha.add hb).add hc)
    intro m
    calc
      _ ≤ ∫ p, (‖A m p‖ + ‖B m p‖) + ‖C m p - M p‖ ∂τ.prod μ := by
        apply integral_mono ((hL m).sub hM).norm
          (((hA m).norm.add (hB m).norm).add ((hC m).sub hM).norm)
        intro p
        change ‖(A m p + B m p + C m p) - M p‖ ≤ _
        rw [add_sub_assoc]
        dsimp only [Pi.add_apply, Pi.sub_apply]
        have h₁ := norm_add_le (A m p) (B m p)
        have h₂ := norm_add_le (A m p + B m p) (C m p - M p)
        linarith
      _ = (∫ p, ‖A m p‖ ∂τ.prod μ) + (∫ p, ‖B m p‖ ∂τ.prod μ) +
          ∫ p, ‖C m p - M p‖ ∂τ.prod μ := by
        have he₁ := integral_add ((hA m).norm.add (hB m).norm) ((hC m).sub hM).norm
        have he₂ := integral_add (hA m).norm (hB m).norm
        dsimp only [Pi.add_apply, Pi.sub_apply] at he₁ he₂
        rw [he₁, he₂]
  have hfib := tendsto_integral_norm_fiber_integral_sub hM hL hlim
  have hRt : IntervalIntegrable (fun u => ∫ z, M (u, z) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hfib.1
  have hRnt (m : ℕ) : IntervalIntegrable (fun u => ∫ z, L m (u, z) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hfib.2.1 m)
  have hright := tendsto_intervalIntegral_of_integral_norm_sub_tendsto_zero
    hT hRnt hRt hfib.2.2 t ht
  have hleft := (htrace t ht).sub (htrace 0 h0)
  apply tendsto_nhds_unique _ hright
  apply hleft.congr'
  exact Eventually.of_forall fun m => hlocal (ψ m) n t ht

end SpaceTimeHWI.Kinetic

end
