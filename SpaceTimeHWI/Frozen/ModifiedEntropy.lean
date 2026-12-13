/-
Li--Lu, arXiv:2611.04831v2, Proposition 6.1 (`prop:heavy-ball`), controlled modified entropy estimate.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Kinetic.ModifiedEntropy

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators

namespace SpaceTimeHWI.Paper

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

/-- **Proposition 6.1 (`prop:heavy-ball`) of Li--Lu (`arXiv:2611.04831v2`)**:
for `K`-strongly convex `U` (`K > 0`), friction `γ > 0`, and any weak controlled Langevin
solution `(ν, u)` with finite initial entropy, finite velocity Fisher information, and
finite control kinetic energy, with universal constants `c₀ > 0`, `C > 0` and
`β = c₀ min(γ, K / γ)`:
1. Optimal transport maps `T_opt t` exist from `(ν t).map Prod.fst` to `μ_X`.
2. `H_β(ν_t) := Ent_μ(g_t) + β C_{μ_X}(g_t) + β γ D_{μ_X}(g_t)` is continuous and `BV` on `[0, T]`.
3. `(1 / 2) Ent_μ(g_t) ≤ H_β(ν_t) ≤ 2 Ent_μ(g_t)` (`eq:heavy-ball-equivalence`).
4. In `D'(0, T)`, `d/dt H_β(ν_t) + (β / 2) H_β(ν_t) ≤ (C / γ) ∫ g_t |u_t|² dμ`
   (`eq:heavy-ball-controlled`).
5. For all `0 ≤ s ≤ t ≤ T`,
   `H_β(ν_t) ≤ exp (-β (t - s) / 2) H_β(ν_s) + (C / γ) ∫_s^t exp (-β (t - r) / 2) ∫ g_r |u_r|² dμ dr`
   (`eq:heavy-ball-integrated`). -/
theorem controlled_modified_entropy_estimate :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {d : ℕ} (T : ℝ) (_hT : 0 ≤ T)
      (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ) (_hK : 0 < K)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
      (γ : ℝ) (_hγ : 0 < γ)
      (ν : C(Icc 0 T, ProbabilityMeasure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
      (_hν : ∀ s, (ν s : Measure _) =
        ((gibbsMeasure volume U hZ).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal (g s z)))
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, _hT⟩⟩ : Measure _)
        ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT t))
        (hg0 (projIcc 0 T _hT t)) (hmass (projIcc 0 T _hT t))
        ∂volume.restrict (Ioo 0 T)) < ⊤)
      (u : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d))
      (_hu_meas : Measurable u)
      (_hu_ctrl : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (projIcc 0 T _hT t) z * ‖u (t, z)‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let V := EuclideanSpace ℝ (Fin d)
    let P := V × V
    let Z := ℝ × P
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let κ := probabilityCurveKernel _hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let β : ℝ := c₀ * min γ (K / γ)
    let ctrlEnergy : ℝ → ℝ := fun t => ∫ z : P, f (t, z) * ‖u (t, z)‖ ^ 2 ∂μ
    (∀ φ : 𝓓(Ω, ℝ),
      (∫ p in Ω, ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) = 0) →
    (∃ T_opt : Icc 0 T → V → V,
      ∀ t : Icc 0 T, Measurable (T_opt t) ∧
        ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm) ∧
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
      let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 ((ν t).map Prod.fst) μ_X_pm).toReal
      let C_cur : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
      let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
      let H_β : Icc 0 T → ℝ := fun t => H_tot t + β * C_cur t + β * γ * D t
      let H_β_ext : ℝ → ℝ := fun t => H_β (projIcc 0 T _hT t)
      (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ < ⊤) ∧
      Continuous H_β ∧
      BoundedVariationOn H_β_ext (Icc 0 T) ∧
      (∀ t : Icc 0 T, (1 / 2 : ℝ) * H_tot t ≤ H_β t ∧ H_β t ≤ 2 * H_tot t) ∧
      IntegrableOn ctrlEnergy (Ioo 0 T) volume ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) →
        -(∫ t in Ioo 0 T, H_β_ext t * deriv η t) + (β / 2 : ℝ) * (∫ t in Ioo 0 T, H_β_ext t * η t) ≤
          (C / γ) * (∫ t in Ioo 0 T, ctrlEnergy t * η t)) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        H_β_ext t ≤ Real.exp (-(β / 2 : ℝ) * (t - s)) * H_β_ext s +
          (C / γ) * ∫ r in s..t, Real.exp (-(β / 2 : ℝ) * (t - r)) * ctrlEnergy r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Kinetic.controlled_modified_entropy_estimate
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
