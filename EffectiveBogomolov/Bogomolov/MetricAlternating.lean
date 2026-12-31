import Bogomolov.MetricArea
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The determinant of an integral alternating matrix is a square.
A nonzero two by two pivot leaves another alternating matrix by Schur
complement. The argument first works over the rationals, after which
the denominator of a square root must be one. -/

open Matrix
namespace Bogomolov
noncomputable section

theorem metric_pivot_reindex {n : ℕ} {i j : Fin (n+2)} (h : i ≠ j) :
    ∃ e : Fin 2 ⊕ Fin n ≃ Fin (n+2), e (.inl 0) = i ∧ e (.inl 1) = j := by
  let f : Fin 2 ⊕ Fin n ≃ Fin (n+2) := finSumFinEquiv.trans (finCongr (Nat.add_comm ..))
  let g := f.trans (Equiv.swap (f (.inl 0)) i)
  have hg : g (.inl 0) = i := Equiv.swap_apply_left (f (.inl 0)) i
  have hne : i ≠ g (.inl 1) := by
    rw [← hg,g.injective.ne_iff]
    simp
  exact ⟨g.trans (Equiv.swap (g (.inl 1)) j),
    by rw [Equiv.trans_apply,hg,Equiv.swap_apply_of_ne_of_ne hne h],
    Equiv.swap_apply_left (g (.inl 1)) j⟩

theorem metric_alternating_diagonal {ι : Type*} {A : Matrix ι ι ℚ}
    (h : Aᵀ = -A) (i : ι) : A i i = 0 := by
  have e : A i i = -A i i := congrArg (fun B : Matrix ι ι ℚ => B i i) h
  linarith

theorem metric_alternating_inverse {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℚ) [Invertible A] (h : Aᵀ = -A) :
    (⅟A)ᵀ = -(⅟A) := by
  have e : (⅟A)ᵀ * A = -1 := by
    have eq := congrArg Matrix.transpose (mul_invOf_self A)
    rw [transpose_mul,h,Matrix.mul_neg,transpose_one] at eq
    rw [← eq,neg_neg]
  calc
    (⅟A)ᵀ = (⅟A)ᵀ * (A * ⅟A) := by rw [mul_invOf_self,Matrix.mul_one]
    _ = -(⅟A) := by rw [← Matrix.mul_assoc,e,Matrix.neg_mul,Matrix.one_mul]

theorem metric_alternating_schur {n : ℕ}
    (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℚ) (h : Aᵀ = -A)
    [Invertible A.toBlocks₁₁] :
    (A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂)ᵀ =
      -(A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂) := by
  have he (i j) : A j i = -A i j := congrArg (fun B => B i j) h
  have h₁ : A.toBlocks₁₁ᵀ = -A.toBlocks₁₁ := Matrix.ext fun _ _ => he _ _
  have h₂ : A.toBlocks₁₂ᵀ = -A.toBlocks₂₁ := Matrix.ext fun _ _ => he _ _
  have h₃ : A.toBlocks₂₁ᵀ = -A.toBlocks₁₂ := Matrix.ext fun _ _ => he _ _
  have h₄ : A.toBlocks₂₂ᵀ = -A.toBlocks₂₂ := Matrix.ext fun _ _ => he _ _
  rw [transpose_sub,h₄,transpose_mul,transpose_mul,h₂,h₃,
    metric_alternating_inverse _ h₁]
  simp only [Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  abel

theorem metric_alternating_rational_det (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ)
    (hB : Bᵀ = -B) : ∃ t : ℚ, B.det = t^2 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp⟩
  | one =>
    exact ⟨0,by rw [det_fin_one,metric_alternating_diagonal hB]; norm_num⟩
  | more n ih _ =>
    by_cases h : B = 0
    · exact ⟨0,by rw [h,det_zero]; norm_num⟩
    have hn : ∃ i j, B i j ≠ 0 := by
      by_contra! he
      exact h (Matrix.ext he)
    obtain ⟨i,j,hij⟩ := hn
    have he : i ≠ j := by rintro rfl; exact hij (metric_alternating_diagonal hB _)
    obtain ⟨e,he₁,he₂⟩ := metric_pivot_reindex he
    let A := B.submatrix e e
    have hA : Aᵀ = -A :=
      Matrix.ext fun a b => congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℚ =>
        M (e a) (e b)) hB
    have hs : A.toBlocks₁₁.det = B i j ^ 2 := by
      have hji : B j i = -B i j := congrArg (fun M => M i j) hB
      rw [det_fin_two]
      change B (e (.inl 0)) (e (.inl 0)) * B (e (.inl 1)) (e (.inl 1)) -
        B (e (.inl 0)) (e (.inl 1)) * B (e (.inl 1)) (e (.inl 0)) = _
      rw [he₁,he₂,hji,metric_alternating_diagonal hB]
      ring
    let _ : Invertible A.toBlocks₁₁ :=
      invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (hs.symm ▸ pow_ne_zero 2 hij))
    obtain ⟨t,ht⟩ := ih _ (metric_alternating_schur A hA)
    refine ⟨B i j * t,?_⟩
    have hd : B.det = A.det := (det_submatrix_equiv_self e B).symm
    rw [hd,← fromBlocks_toBlocks A,det_fromBlocks₁₁,hs,ht,mul_pow]

theorem metric_alternating_integer_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (h : Bᵀ = -B) : ∃ k : ℤ, B.det = k^2 := by
  let σ := Int.castRingHom ℚ
  have hh : (σ.mapMatrix B)ᵀ = -(σ.mapMatrix B) := by
    have he (i j) : B j i = -B i j := congrArg (fun A => A i j) h
    ext i j
    change σ (B j i) = -σ (B i j)
    rw [he,map_neg]
  obtain ⟨t,ht⟩ := metric_alternating_rational_det n _ hh
  rw [← RingHom.map_det] at ht
  change (B.det:ℚ) = t^2 at ht
  have hd : t.den = 1 := by
    have h' := congrArg Rat.den ht
    rw [Rat.den_intCast,Rat.den_pow] at h'
    exact (Nat.pow_eq_one.mp h'.symm).resolve_right (by norm_num)
  exact ⟨t.num,Int.cast_injective (α := ℚ) (by rw [Int.cast_pow,(Rat.den_eq_one_iff _).mp hd,ht])⟩

end
end Bogomolov
