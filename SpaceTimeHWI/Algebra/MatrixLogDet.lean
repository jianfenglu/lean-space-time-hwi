/-
Matrix trace and log-determinant inequalities for the space-time HWI project.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trace and log-determinant inequality for positive definite matrices

For symmetric positive-definite matrices `S` and `G` on `ℝ^d`, applying
`log r ≤ r - 1` to the positive eigenvalues of `S^(1/2) G S^(1/2)` gives
`d + log (det S) + log (det G) ≤ tr (S * G)`.

Used in Section 4 (Lemma 4.2, `sources/arxiv-2611.04831v2.tex` lines 906–911)
to bound `|m|² + tr Σ_g - tr(Σ_g G) + log det G` by `|m|² + tr Σ_g - d - log det Σ_g`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace SpaceTimeHWI.Algebra

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric positive-definite square root `R` of a real positive-definite matrix `S`,
constructed by taking square roots of the eigenvalues in an orthonormal eigenbasis. -/
private theorem exists_posDef_sqrt {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ R : Matrix ι ι ℝ, R.PosDef ∧ R * R = S := by
  let U := hS.isHermitian.eigenvectorUnitary
  let ev := hS.isHermitian.eigenvalues
  let D : Matrix ι ι ℝ := diagonal (fun i => Real.sqrt (ev i))
  let R : Matrix ι ι ℝ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U D
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun i => Real.sqrt_pos.mpr (hS.eigenvalues_pos i)
  have hR_mul : R * R = S := by
    calc
      R * R = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (D * D) := by
        rw [← map_mul]
      _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (diagonal (RCLike.ofReal ∘ ev)) := by
        congr 1
        rw [diagonal_mul_diagonal]
        ext i j
        simp only [RCLike.ofReal_real_eq_id, diagonal_apply]
        split_ifs with hij
        · exact Real.mul_self_sqrt (hS.eigenvalues_pos i).le
        · rfl
      _ = S := hS.isHermitian.spectral_theorem.symm
  have hR_pos : R.PosDef := by
    change (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U D).PosDef
    rw [Unitary.conjStarAlgAut_apply]
    have hUnit : IsUnit (U : Matrix ι ι ℝ) :=
      ⟨⟨(U : Matrix ι ι ℝ), (star U : Matrix ι ι ℝ), U.2.2, U.2.1⟩, rfl⟩
    exact hD_pos.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hUnit)
  exact ⟨R, hR_pos, hR_mul⟩

/-- Trace and log-determinant inequality `card ι + log (det S) + log (det G) ≤ tr (S * G)`
for positive-definite real matrices `S` and `G`. -/
theorem card_add_log_det_add_log_det_le_trace_mul
    {S G : Matrix ι ι ℝ} (hS : S.PosDef) (hG : G.PosDef) :
    (Fintype.card ι : ℝ) + Real.log S.det + Real.log G.det ≤ (S * G).trace := by
  obtain ⟨R, hR_pos, hRR⟩ := exists_posDef_sqrt hS
  let M : Matrix ι ι ℝ := R * G * R
  have hM_pos : M.PosDef := by
    have hR_herm : Rᴴ = R := hR_pos.isHermitian
    simpa only [M, hR_herm] using
      hG.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hR_pos.isUnit)
  have hM_trace : M.trace = (S * G).trace := by
    calc
      M.trace = (R * G * R).trace := rfl
      _ = (R * R * G).trace := by
        simpa [Matrix.mul_assoc] using Matrix.trace_mul_cycle R G R
      _ = (S * G).trace := by rw [hRR]
  have hS_det_pos : 0 < S.det := hS.det_pos
  have hG_det_pos : 0 < G.det := hG.det_pos
  have hR_det_sq : R.det * R.det = S.det := by
    rw [← Matrix.det_mul, hRR]
  have hM_det : M.det = S.det * G.det := by
    calc
      M.det = R.det * G.det * R.det := by simp [M, Matrix.det_mul]
      _ = (R.det * R.det) * G.det := by ring
      _ = S.det * G.det := by rw [hR_det_sq]
  let ev := hM_pos.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hM_pos.eigenvalues_pos
  have hdet_prod : M.det = ∏ i, ev i := by
    simpa [ev] using hM_pos.isHermitian.det_eq_prod_eigenvalues
  have htr_sum : M.trace = ∑ i, ev i := by
    simpa [ev] using hM_pos.isHermitian.trace_eq_sum_eigenvalues
  have hlog_det : Real.log S.det + Real.log G.det = ∑ i, Real.log (ev i) := by
    rw [← Real.log_mul hS_det_pos.ne' hG_det_pos.ne', ← hM_det, hdet_prod, Real.log_prod]
    exact fun i _ => (hev_pos i).ne'
  have hsum_le : ∑ i : ι, Real.log (ev i) ≤ ∑ i : ι, (ev i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hev_pos i)
  have hsum_sub : (∑ i : ι, (ev i - 1)) = (∑ i : ι, ev i) - (Fintype.card ι : ℝ) := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [hlog_det, hM_trace, htr_sum, hsum_le, hsum_sub]

/-- Rearranged trace / log-determinant bound for positive-definite `S` and `G`:
`S.trace - (S * G).trace + Real.log G.det ≤ S.trace - card ι - Real.log S.det`. -/
theorem trace_sub_trace_mul_add_log_det_le
    {S G : Matrix ι ι ℝ} (hS : S.PosDef) (hG : G.PosDef) :
    S.trace - (S * G).trace + Real.log G.det ≤
      S.trace - (Fintype.card ι : ℝ) - Real.log S.det := by
  linarith [card_add_log_det_add_log_det_le_trace_mul hS hG]

/-- Corollary when `G` is positive semidefinite with strictly positive determinant. -/
theorem trace_sub_trace_mul_add_log_det_le_of_posSemidef
    {S G : Matrix ι ι ℝ} (hS : S.PosDef) (hG : G.PosSemidef) (hG_det : 0 < G.det) :
    S.trace - (S * G).trace + Real.log G.det ≤
      S.trace - (Fintype.card ι : ℝ) - Real.log S.det :=
  trace_sub_trace_mul_add_log_det_le hS (hG.posDef_iff_det_ne_zero.mpr hG_det.ne')

end Generic

section FinDim

/-- `Fin d` specialization of `trace_sub_trace_mul_add_log_det_le`. -/
theorem trace_sub_trace_mul_add_log_det_le_fin {d : ℕ}
    {S G : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hG : G.PosDef) :
    S.trace - (S * G).trace + Real.log G.det ≤
      S.trace - (d : ℝ) - Real.log S.det := by
  simpa using trace_sub_trace_mul_add_log_det_le hS hG

/-- `Fin d` specialization for positive semidefinite `G` with `0 < G.det`. -/
theorem trace_sub_trace_mul_add_log_det_le_of_posSemidef_fin {d : ℕ}
    {S G : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hG : G.PosSemidef) (hG_det : 0 < G.det) :
    S.trace - (S * G).trace + Real.log G.det ≤
      S.trace - (d : ℝ) - Real.log S.det := by
  simpa using trace_sub_trace_mul_add_log_det_le_of_posSemidef hS hG hG_det

end FinDim

end SpaceTimeHWI.Algebra

end
