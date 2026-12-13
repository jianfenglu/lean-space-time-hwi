/-
Actual limiting characteristic laws for compact-localized approximations.
-/
module

public import SpaceTimeHWI.Kinetic.CompactPathTightness
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith

/-!
# Constructing a localized rough characteristic law

Common bounded-observable L1 compatibility implies uniform integrability of
the actual approximation drifts. Finitely many initial approximations are
handled separately using their own integrability. The resulting path-law
tightness, Prokhorov extraction, all-time marginal convergence and endpoint
defect argument construct an actual limiting characteristic law.

This is an ordinary compact-localization criterion. The approximation laws,
initial moment bound, marginal convergence and occupation compatibility are
explicit inputs. The actual time-boundary compatibility for the regularized
occupation laws must still be proved before this criterion supplies the
localized rough-superposition construction. It asserts no source theorem on
the original law from a global full-drift integrability premise.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

section ExcessTails

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem integrable_excess_norm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Integrable f μ) (R : ℝ) :
    Integrable (fun x => max (‖f x‖ - R) 0) μ :=
  (hf.norm.sub (integrable_const R)).sup (integrable_const 0)

omit [NormedSpace ℝ E] in
private theorem integral_excess_le_bounded_error
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Integrable f μ) (G : X →ᵇ E) {R : ℝ} (hR : ‖G‖ ≤ R) :
    (∫ x, max (‖f x‖ - R) 0 ∂μ) ≤ ∫ x, ‖f x - G x‖ ∂μ := by
  apply integral_mono (integrable_excess_norm hf R) (hf.sub (G.integrable (μ := μ))).norm
  intro x
  change max (‖f x‖ - R) 0 ≤ ‖f x - G x‖
  apply max_le _ (norm_nonneg _)
  have htriangle := norm_le_norm_sub_add (f x) (G x)
  linarith only [htriangle, G.norm_coe_le_norm x, hR]

/-- Common bounded-observable occupation compatibility forces genuine uniform
L1 excess tails of the approximation drifts, including their finite prefix. -/
theorem uniform_excess_tails_of_occupation_compatibility
    {a b : ℝ} (hab : a ≤ b)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure E))
    (ν : C(Icc a b, ProbabilityMeasure E))
    {bs : ℕ → ℝ × E → E} {b₀ : ℝ × E → E}
    (hbsi : ∀ n, Integrable (bs n) (occupationMeasure hab (νs n)))
    (hb₀i : Integrable b₀ (occupationMeasure hab ν))
    (hcompat : ∀ G : (ℝ × E) →ᵇ E, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤
        (∫ z, ‖b₀ z - G z‖ ∂occupationMeasure hab ν) + ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ n,
      (∫⁻ z, ENNReal.ofReal (max (‖bs n z‖ - R) 0)
        ∂occupationMeasure hab (νs n)) ≤ ε := by
  have hreal (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧ ∀ n,
      (∫ z, max (‖bs n z‖ - R) 0 ∂occupationMeasure hab (νs n)) ≤ ε := by
    obtain ⟨G, hG, _hGi⟩ := hb₀i.exists_boundedContinuous_integral_sub_le (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hcompat G (ε / 2) (half_pos hε))
    have heach (n : ℕ) : ∃ R : ℝ, 0 ≤ R ∧
        (∫ z, max (‖bs n z‖ - R) 0 ∂occupationMeasure hab (νs n)) ≤ ε := by
      obtain ⟨Gn, hGn, _hGni⟩ := (hbsi n).exists_boundedContinuous_integral_sub_le hε
      exact ⟨‖Gn‖, norm_nonneg _,
        (integral_excess_le_bounded_error (hbsi n) Gn le_rfl).trans hGn⟩
    choose R hR hRbound using heach
    let Q : ℝ := ‖G‖ + ∑ k ∈ Finset.range N, R k
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, R k :=
      Finset.sum_nonneg (fun k _ => hR k)
    have hGQ : ‖G‖ ≤ Q := le_add_of_nonneg_right hsum
    refine ⟨Q, (norm_nonneg _).trans hGQ, ?_⟩
    intro n
    by_cases hn : N ≤ n
    · have he := integral_excess_le_bounded_error (hbsi n) G hGQ
      exact he.trans (le_trans (hN n hn) (by linarith only [hG]))
    · have hRQ : R n ≤ Q := by
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
        exact (Finset.single_le_sum (fun k _ => hR k) hmem).trans
          (le_add_of_nonneg_left (norm_nonneg G))
      apply le_trans _ (hRbound n)
      apply integral_mono (integrable_excess_norm (hbsi n) Q)
        (integrable_excess_norm (hbsi n) (R n))
      intro z
      exact max_le_max (sub_le_sub_left hRQ _) le_rfl
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨0, le_rfl, fun _ => htop ▸ le_top⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨R, hR, hRbound⟩ := hreal ε.toReal hεreal
  refine ⟨R, hR, ?_⟩
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_excess_norm (hbsi n) R)
    (Eventually.of_forall (fun z => le_max_right _ _))]
  exact (ENNReal.ofReal_le_ofReal (hRbound n)).trans_eq (ENNReal.ofReal_toReal htop)

end ExcessTails

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [ProperSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Occupation-compatible localized approximations construct an actual
limiting characteristic law. Tightness, all-time marginals, every endpoint
integral identity, absolute continuity and the a.e. ODE are conclusions. -/
theorem exists_characteristic_law_of_occupation_compatible_approximations
    {a b : ℝ} (hab : a ≤ b)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure E))
    (ν : C(Icc a b, ProbabilityMeasure E))
    (Ps : ℕ → ProbabilityMeasure C(Icc a b, E))
    (hPs : ∀ n t, (Ps n).map (fun γ : C(Icc a b, E) => γ t) = νs n t)
    (hν : ∀ t, Tendsto (fun n => νs n t) atTop (𝓝 (ν t)))
    {bs : ℕ → ℝ × E → E} {b₀ : ℝ × E → E}
    (hbs : ∀ n, Measurable (bs n)) (hb₀ : Measurable b₀)
    (hbsi : ∀ n, Integrable (bs n) (occupationMeasure hab (νs n)))
    (hb₀i : Integrable b₀ (occupationMeasure hab ν))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hinit : ∀ n, (∫⁻ x, ‖x‖ₑ ∂(νs n ⟨a, le_rfl, hab⟩ : Measure E)) ≤ M)
    (hchar : ∀ n, ∀ᵐ γ ∂(Ps n : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (bs n (t, γ (projIcc a b hab t))) t)
    (hcompat : ∀ G : (ℝ × E) →ᵇ E, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (∫ z, ‖bs n z - G z‖ ∂occupationMeasure hab (νs n)) ≤
        (∫ z, ‖b₀ z - G z‖ ∂occupationMeasure hab ν) + ε) :
    ∃ Q : ProbabilityMeasure C(Icc a b, E), ∃ f : ℕ → ℕ,
      StrictMono f ∧ Tendsto (Ps ∘ f) atTop (𝓝 Q) ∧
      (∀ t, Q.map (fun γ : C(Icc a b, E) => γ t) = ν t) ∧
      (∀ᵐ γ ∂(Q : Measure C(Icc a b, E)),
        (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u))) ∧
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (b₀ (t, γ (projIcc a b hab t))) t) := by
  have htight := isTightMeasureSet_characteristic_laws_of_uniform_excess_tails
    hab νs Ps hPs hbs hbsi hM hinit
    (uniform_excess_tails_of_occupation_compatibility hab νs ν hbsi hb₀i hcompat) hchar
  have hmarglim (t : Icc a b) :
      Tendsto (fun n => (Ps n).map (fun γ : C(Icc a b, E) => γ t))
        atTop (𝓝 (ν t)) := by
    simpa only [hPs] using hν t
  obtain ⟨Q, f, hf, hlim, hQ⟩ :=
    exists_subsequence_continuous_path_law_with_marginals Ps htight ν hmarglim
  refine ⟨Q, f, hf, hlim, hQ, ?_⟩
  apply ae_characteristics_of_occupation_L1_compatible_limit hab (νs ∘ f) ν (Ps ∘ f) Q
    (fun n => hPs (f n)) hQ hlim (fun n => hbs (f n)) hb₀
    (fun n => hbsi (f n)) hb₀i (fun n => hchar (f n))
  intro G ε hε
  exact hf.tendsto_atTop.eventually (hcompat G ε hε)

end Limit

end SpaceTimeHWI.Kinetic

end
