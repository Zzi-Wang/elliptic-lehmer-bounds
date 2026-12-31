import Bogomolov.ArithTensorMinor

/-! Absolute Plücker heights and external products, uniformly in defining fields. -/
open Matrix Module Equiv
namespace Bogomolov
noncomputable section

variable {I J K L F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype K] [Fintype J] [Fintype L]

theorem outer_height {x : I → F} {y : K → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    absHeight (outerVector x y) = absHeight x + absHeight y := absHeight_segre hx hy

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I] in
theorem vector_pow_ne {x : I → F} (hx : x ≠ 0) (a : ℕ) : x^a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i,pow_ne_zero a hi⟩

variable [DecidableEq J] [DecidableEq L]

theorem det_entries_height {P : Type*} [Finite P] (x : I → F) (hx : x ≠ 0)
    (u : P → J → J → I) :
    absHeight (fun p => (Matrix.of fun i j => x (u p i j)).det) ≤
      Real.log (Fintype.card J).factorial + (Fintype.card J:ℝ) * absHeight x := by
  let A (z : P × Perm J) := ∏ j, x (u z.1 (z.2 j) j)
  let s := fun σ : Perm J => ((Perm.sign σ : ℤ) : F)
  have h : (fun p => (Matrix.of fun i j => x (u p i j)).det) =
      fun p => ∑ σ, A (p,σ) * s σ := by
    funext p
    rw [Matrix.det_apply']
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  have hA : absHeight A ≤ (Fintype.card J:ℝ) * absHeight x := by
    have hsel := absHeight_select (fun k : J → I => ∏ i, x (k i))
      (fun z : P × Perm J => fun i => u z.1 (z.2 i) i)
    rw [absHeight_outer (fun _ : J => x) (fun _ => hx),Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at hsel
    exact hsel
  rw [h]
  apply (absHeight_linear A s).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,show absHeight s = 0 from absHeight_sign,add_zero]
  exact add_le_add le_rfl hA

theorem outer_minor_lower {v : J → I → F} {w : L → K → F}
    (hv : LinearIndependent F v) (hw : LinearIndependent F w) :
    (Fintype.card L:ℝ) * absHeight (minors v) +
      (Fintype.card J:ℝ) * absHeight (minors w) ≤ absHeight (minors (outerFamily v w)) := by
  have h := absHeight_select (minors (outerFamily v w))
    (fun z : (J → I) × (L → K) => fun p => (z.1 p.1,z.2 p.2))
  have he : minors (outerFamily v w) ∘
      (fun z : (J → I) × (L → K) => fun p => (z.1 p.1,z.2 p.2)) =
      outerVector (minors v ^ Fintype.card L) (minors w ^ Fintype.card J) :=
    funext fun _ => rectangular_minor .. 
  rw [he,outer_height (vector_pow_ne (minors_nonzero hv) _)
    (vector_pow_ne (minors_nonzero hw) _),absHeight_pow,absHeight_pow] at h
  exact h

theorem outer_minor_upper [Nonempty J] [Nonempty L]
    {v : J → I → F} {w : L → K → F}
    (hv : LinearIndependent F v) (hw : LinearIndependent F w) :
    absHeight (minors (outerFamily v w)) ≤
      (Fintype.card L:ℝ) * absHeight (minors v) +
      (Fintype.card J:ℝ) * absHeight (minors w) +
        Real.log (Fintype.card (J × L)).factorial := by
  let a := (Fintype.card J-1)*Fintype.card L
  let b := (Fintype.card L-1)*Fintype.card J
  let r := outerVector (minors v ^ a) (minors w ^ b)
  let t := minors (outerFamily v w)
  let x := outerVector (minors v) (minors w)
  let P := ((J → I) × (L → K)) × (J × L → I × K)
  let u (z : P) (i j : J × L) :=
    (Function.update z.1.1 i.1 (z.2 j).1,Function.update z.1.2 i.2 (z.2 j).2)
  have hr : r ≠ 0 := outerVector_ne (vector_pow_ne (minors_nonzero hv) _)
    (vector_pow_ne (minors_nonzero hw) _)
  have ht : t ≠ 0 := minors_nonzero (outerFamily_independent hv hw)
  have hx : x ≠ 0 := outerVector_ne (minors_nonzero hv) (minors_nonzero hw)
  have he : outerVector r t = fun z : P => (Matrix.of fun i j => x (u z i j)).det := by
    funext z
    exact outer_minor_identity v w z.1.1 z.1.2 z.2
  have h := det_entries_height x hx u
  rw [← he,outer_height hr ht] at h
  unfold r x t at h
  rw [outer_height (vector_pow_ne (minors_nonzero hv) _)
    (vector_pow_ne (minors_nonzero hw) _),absHeight_pow,absHeight_pow,
    outer_height (minors_nonzero hv) (minors_nonzero hw)] at h
  unfold a b at h
  rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub Fintype.card_pos,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one,Nat.cast_mul] at h
  rw [Fintype.card_prod]
  linarith

end
end Bogomolov
