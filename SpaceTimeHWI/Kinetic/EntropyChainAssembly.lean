module

public import SpaceTimeHWI.Kinetic.GibbsSourceLocalChain
public import SpaceTimeHWI.Kinetic.GlobalTruncatedChain
public import SpaceTimeHWI.Probability.EntropyMixedChain

/-!
# The entropy chain from the original weak kinetic equation

The original source current, weak Fisher information and genuine weak PDE
supply the local renormalization rule. Actual modified-energy tests remove
the spatial cutoff, and the true entropy truncations then give finite KL at
every closed time before its real representation is used. The result retains
one measurable weak score and the normalized mixed Lebesgue rate.

This ordinary assembly has no conditional chain-rule input. Exact source
statement approval and the literal original-density rate are separate steps.
-/

public section
set_option autoImplicit false

open MeasureTheory InformationTheory ProbabilityTheory Filter Set TopologicalSpace MetaMathlibExt
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability
open scoped ENNReal Topology ContDiff RealInnerProductSpace Distributions

namespace SpaceTimeHWI.Kinetic

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The original kinetic weak equation, finite current/Fisher action and
finite initial entropy supply the full normalized entropy chain. The local
chain, spatial cutoff removal and entropy-index limit are all proved inside
the assembly. No positive-time finite entropy or chain identity is input. -/
theorem gibbs_source_normalized_entropy_chain
    {T : ℝ} (hT : 0 ≤ T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ t, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g t z)
    (hmass : ∀ t, (∫ z, g t z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hlaw : ∀ t, (ν t : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g t z)))
    (hinit : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let B : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    ∃ S : Z → V, StronglyMeasurable S ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • B p) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • S p) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasWeakGradientAlong (⊤ : Opens P)
        (ContinuousLinearMap.inr ℝ V V) (g (projIcc 0 T hT t))
        (fun z => (w z)⁻¹ • S (t, z))) ∧
      let J : Z → ℝ := fun p =>
        ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫
      let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal
      Integrable J ((volume.restrict (Ioo 0 T)).prod volume) ∧
        IntervalIntegrable (fun u => ∫ z, J (u, z)) volume 0 T ∧
        (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT t) : Measure P) μ < ⊤ ∧
          Integrable (fun z => g (projIcc 0 T hT t) z * Real.log (g (projIcc 0 T hT t) z)) μ) ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          H t - H s = ∫ u in s..t, ∫ z, J (u, z) := by
  intro μ κ f w ρ B Ω hPDE
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨S, hS, hBn, hSn, _, hweak, _, hJg, hlocal⟩ :=
    gibbs_source_local_endpoint_chain_gibbs hT U hU hZ ν g hg0 hmass hlaw W hW
      hcontrol hFisher hPDE
  let J : Z → ℝ := fun p =>
    ⟪(Real.sqrt (ρ p))⁻¹ • B p, (Real.sqrt (ρ p))⁻¹ • S p⟫
  let Jg : Z → ℝ := fun p => (w p.2)⁻¹ * J p
  have hd := narrow_curve_joint_density hT ν μ g hg0 hmass hlaw
  have hf0 (p : Z) : 0 ≤ f p := hd.2.1 p
  have hf : Integrable f (τ.prod μ) := by
    apply (integrable_prod_iff hd.1.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (hd.2.2.1 t).1, ?_⟩
    have heq : (fun t => ∫ z, ‖f (t, z)‖ ∂μ) = fun _ => (1 : ℝ) := by
      funext t
      simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      exact (hd.2.2.1 t).2.1
    rw [heq]
    exact integrable_const 1
  have hcurrent := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g
    hg0 hmass hlaw W hW hcontrol
  have hw : Measurable w := (contDiff_gibbs_phase_density U hU).continuous.measurable
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hμ : μ = (volume : Measure P).withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hprod : τ.prod μ = (τ.prod (volume : Measure P)).withDensity
      (fun p : Z => ENNReal.ofReal (w p.2)) := by
    rw [hμ]
    exact prod_withDensity_right hw.ennreal_ofReal
  have hWint : Integrable W (τ.prod μ) := by
    rw [hprod]
    apply (integrable_withDensity_iff_integrable_smul'
      (hw.comp measurable_snd).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    have hi : Integrable (fun p : Z => w p.2 • W p) (τ.prod volume) := hcurrent.2.1
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hw0 _).le] using hi
  have htrunc := global_truncated_entropy_chain_of_local_renormalization U hU hK hT μ
    (fun t z => g (projIcc 0 T hT t) z)
    (fun t _ => hg0 (projIcc 0 T hT t)) (fun t _ => hmass (projIcc 0 T hT t))
    hf (Eventually.of_forall hf0) hWint hJg
    (fun ψ n t ht => (hlocal ψ n).2.2.2.2 0 ⟨le_rfl, hT⟩ t ht)
  have hrate (n : ℕ) : (fun u => ∫ z, entropyCutoff n (f (u, z)) * Jg (u, z) ∂μ) =
      fun u => ∫ z, entropyCutoff n (ρ (u, z) / w z) * J (u, z) := by
    funext u
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      have hq : ρ (u, z) / w z = f (u, z) := mul_div_cancel_left₀ _ (hw0 z).ne'
      simp only [ENNReal.toReal_ofReal (hw0 z).le, smul_eq_mul, hq, Jg]
      field_simp [(hw0 z).ne']
  have hchain (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ z, entropyTruncation n (g (projIcc 0 T hT t) z) ∂μ) -
        (∫ z, entropyTruncation n (g (projIcc 0 T hT 0) z) ∂μ) =
          ∫ u in 0..t, ∫ z, entropyCutoff n (ρ (u, z) / w z) * J (u, z) := by
    rw [← hrate n]
    exact htrunc n t ht
  have h0 : projIcc 0 T hT 0 = ⟨0, ⟨le_rfl, hT⟩⟩ := by ext; simp
  have hi : klDiv (μ.withDensity (fun z => ENNReal.ofReal (g (projIcc 0 T hT 0) z))) μ < ⊤ := by
    rw [← hlaw (projIcc 0 T hT 0), h0]
    exact hinit
  have hρ := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hlaw
  have hout := finite_entropy_and_absolute_continuity_of_normalized_truncated_chain
    hT (fun t z => g (projIcc 0 T hT t) z)
    (fun t _ => hg0 (projIcc 0 T hT t)) (fun t _ => hmass (projIcc 0 T hT t)) hi
    hρ.1.aemeasurable (Eventually.of_forall hρ.2.1) hw hw0 hBn hSn hchain
  refine ⟨S, hS, hBn, hSn, hweak, ?_⟩
  intro J' H
  have heq : (fun t => (klDiv (μ.withDensity
      (fun z => ENNReal.ofReal (g (projIcc 0 T hT t) z)))) μ |>.toReal) = H := by
    funext t
    rw [← hlaw (projIcc 0 T hT t)]
  rw [heq] at hout
  refine ⟨hout.1, hout.2.1, ?_, hout.2.2.2.1, hout.2.2.2.2⟩
  intro t ht
  rw [hlaw (projIcc 0 T hT t)]
  exact hout.2.2.1 t ht


end SpaceTimeHWI.Kinetic

end
