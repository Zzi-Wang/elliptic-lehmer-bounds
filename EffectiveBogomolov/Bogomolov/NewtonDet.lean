import Bogomolov.MixedDeterminant

/-! Second Newton identity, obtained by multiplying opposite pencils.
Realification doubles trace, while the determinant of a realification
is the square of the Hermitian determinant. -/
namespace Bogomolov
open Matrix Polynomial
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem second_product (p q : R[X]) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ]

theorem pencil_zero (M : Matrix ι ι R) : (pencil M).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  change (evalRingHom (0:R)) (pencil M) = 1
  rw [pencil,RingHom.map_det]
  suffices (evalRingHom (0 : R)).mapMatrix (1 + (X:R[X]) • M.map C) = 1 by
    rw [this,Matrix.det_one]
  ext i j
  by_cases h : i = j <;> simp [RingHom.mapMatrix_apply,Matrix.one_apply,h]

theorem pencil_neg (M : Matrix ι ι R) :
    pencil (-M) = (pencil M).comp (C (-1) * X) := by
  change _ = Polynomial.compRingHom (C (-1) * X) (pencil M)
  rw [pencil,pencil,RingHom.map_det]
  congr 1
  ext i j : 1
  change _ = Polynomial.comp ((1 + (X:R[X]) • M.map C) i j) (C (-1) * X)
  by_cases h : i = j <;> simp [add_comp,mul_comp,h]

theorem pencil_opposite (M : Matrix ι ι R) :
    pencil M * pencil (-M) = pencil (offMatrix M M) := by
  have h : (-M).map C = -(M.map C) := Matrix.map_neg _ (map_neg C) M
  have he : (1 + (X:R[X]) • M.map C) * (1 + (X:R[X]) • (-M).map C) =
      (1 - ((X:R[X]) • M.map C) * ((X:R[X]) • M.map C)) := by
    rw [h,smul_neg,← sub_eq_add_neg,add_mul,one_mul,mul_sub,mul_one]
    abel
  have ha : (1 + (X : R[X]) • (offMatrix M M).map C) =
      Matrix.fromBlocks 1 ((X : R[X]) • M.map C) ((X : R[X]) • M.map C) 1 := by
    ext i j
    cases i <;> cases j <;> simp [offMatrix,Matrix.one_apply]
  rw [pencil,pencil,pencil,← Matrix.det_mul,he,ha,Matrix.det_fromBlocks_one₁₁]

theorem pencil_newton (M : Matrix ι ι R) :
    2 * (pencil M).coeff 2 = M.trace ^ 2 - (M*M).trace := by
  have h := congrArg (fun p : R[X] => p.coeff 2) (pencil_opposite M)
  rw [second_product,off_quadratic,pencil_zero,pencil_zero,pencil_linear,pencil_linear,
    trace_neg,pencil_neg,comp_C_mul_X_coeff] at h
  rw [show (2:R) * (pencil M).coeff 2 = (pencil M).coeff 0 * ((pencil M).coeff 2 * (-1)^2) +
      M.trace * -M.trace + (pencil M).coeff 2 * 1 + M.trace^2 by rw [pencil_zero]; ring]
  rw [pencil_zero,h]
  ring


theorem cross_trace (M N : Matrix ι ι ℝ) :
    detCross M N = M.trace*N.trace - (M*N).trace := by
  have h := pencil_newton (M+N)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    trace_add,Matrix.trace_mul_comm N M] at h
  unfold detCross
  linarith [pencil_newton M,pencil_newton N]

/-- Coefficient of the mixed term in the square root of the real
determinant. In a complex-linear orthonormal frame it is the complex
mixed determinant. -/
def volumeCross (M N : Matrix ι ι ℝ) :=
  (detCross M N - M.trace * N.trace / 2) / 2

theorem volumeCross_formula (M N : Matrix ι ι ℝ) :
    volumeCross M N = M.trace * N.trace / 4 - (M*N).trace / 2 := by
  rw [volumeCross,cross_trace]
  ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem volumeCross_off (B B' : Matrix ι κ ℝ) (U U' : Matrix κ ι ℝ) :
    volumeCross (offMatrix B U) (offMatrix B' U') =
      -((U*B').trace + (U'*B).trace)/2 := by
  rw [volumeCross,off_cross]
  simp [offMatrix,Matrix.trace_fromBlocks]

theorem volumeCross_diag_off (B : Matrix ι κ ℝ) (U : Matrix κ ι ℝ)
    (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) :
    volumeCross (fromBlocks A 0 0 D) (offMatrix B U) = 0 := by
  simp [volumeCross_formula,offMatrix,Matrix.trace_fromBlocks,Matrix.fromBlocks_multiply]


theorem pencil_root_first {M : Matrix ι ι ℝ} {p : ℝ[X]}
    (hp : p.coeff 0 = 1) (h : p^2 = pencil M) : p.coeff 1 = M.trace/2 := by
  have he := pencil_linear M
  rw [← h,sq,Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * p.coeff j)] at he
  simp [Finset.sum_range_succ,hp] at he
  linarith

theorem pencil_root_second {M : Matrix ι ι ℝ} {p : ℝ[X]}
    (hp : p.coeff 0 = 1) (h : p^2 = pencil M) :
    p.coeff 2 = ((pencil M).coeff 2 - (M.trace/2)^2) / 2 := by
  have he := pencil_root_first hp h
  rw [← h,sq,second_product,hp,he]
  ring

theorem volumeCross_eq_root {M N : Matrix ι ι ℝ} {p q r : ℝ[X]}
    (hp : p.coeff 0 = 1) (hq : q.coeff 0 = 1) (hr : r.coeff 0 = 1)
    (h : p^2 = pencil M) (k : q^2 = pencil N) (l : r^2 = pencil (M+N)) :
    volumeCross M N = r.coeff 2 - p.coeff 2 - q.coeff 2 := by
  rw [pencil_root_second hp h,pencil_root_second hq k,pencil_root_second hr l,
    volumeCross,detCross,trace_add]
  ring

end
end Bogomolov
