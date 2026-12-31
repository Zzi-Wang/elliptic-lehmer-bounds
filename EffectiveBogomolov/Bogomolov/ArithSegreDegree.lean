import Bogomolov.ArithLeading
import Bogomolov.ArithSquare

/-! Exact projective degree formulas for external products and Veronese
re-embeddings, and the unnormalized canonical Hilbert square identity. -/
namespace Bogomolov
open Module Filter Set
noncomputable section
variable {I J F A B : Type*} [Field F] [Fintype I] [Fintype J] {P : A → I → F} {Q : B → J → F}
  {S : Set A} {T : Set B}

omit [Fintype I] in
theorem evaluation_onto (v : A → I → F) {u : B → A} (hu : Function.Surjective u)
    (n : ℕ) : evaluationSpace (v ∘ u) n = evaluationSpace v n := by
  unfold evaluationSpace
  rw [show (fun y => veronese n ((v ∘ u) y)) = (fun x => veronese n (v x)) ∘ u from rfl,
    hu.range_comp]

theorem hilbert_outer (P : A → I → F) (Q : B → J → F) (S : Set A) (T : Set B) (n : ℕ) :
    hilbert (locusIdeal (outerFamily P Q) (S ×ˢ T)) n =
      hilbert (locusIdeal P S) n * hilbert (locusIdeal Q T) n := by
  have h : (fun z : S ×ˢ T => outerFamily P Q z) =
      outerFamily (fun x : S => P x) (fun y : T => Q y) ∘ Equiv.Set.prod S T := rfl
  rw [hilbert_rank,hilbert_rank,hilbert_rank,h, evaluation_onto _ (Equiv.Set.prod S T).surjective,
    evaluation_rank_outer, Nat.cast_mul]

theorem projective_outer (hp : ∀ x, P x ≠ 0) (hq : ∀ y, Q y ≠ 0)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    dimension (outerFamily P Q) (S ×ˢ T) = dimension P S + dimension Q T ∧
    projectiveDegree (outerFamily P Q) (S ×ˢ T) =
      ((dimension P S + dimension Q T).choose (dimension P S):ℤ) *
        projectiveDegree P S * projectiveDegree Q T := by
  have hd := arith_diff_product (hilbert_numerical (locus_homogeneous P S)).degree
    (hilbert_numerical (locus_homogeneous Q T)).degree
  have h : hilbert (locusIdeal (outerFamily P Q) (S ×ˢ T)) =
      fun n => hilbert (locusIdeal P S) n * hilbert (locusIdeal Q T) n :=
    funext (hilbert_outer P Q S T)
  rw [← h] at hd
  apply arith_leading_unique hd
  have h1 := projectiveDegree_pos P hp hs
  have h2 := projectiveDegree_pos Q hq ht
  have h3 := Nat.choose_pos (Nat.le_add_right (dimension P S) (dimension Q T))
  change ((dimension P S + dimension Q T).choose (dimension P S):ℤ) *
    projectiveDegree P S * projectiveDegree Q T ≠ 0
  positivity

def flattenMonomial (I : Type*) (n q : ℕ) :
    (Fin n → Fin q → I) ≃ (Fin (n*q) → I) :=
  (Equiv.curry (Fin n) (Fin q) I).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl I))

omit [Fintype I] in
theorem evaluation_veronese (v : A → I → F) (q n : ℕ) :
    evaluationSpace (fun x => veronese q (v x)) n =
      (evaluationSpace v (n*q)).map
        (LinearEquiv.funCongrLeft F F (flattenMonomial I n q)).toLinearMap := by
  rw [evaluationSpace,evaluationSpace,Submodule.map_span,← Set.range_comp]
  congr 2
  funext x u
  change (∏ i, ∏ j, v x (u i j)) = ∏ k, v x (flattenMonomial I n q u k)
  rw [← finProdFinEquiv.prod_comp (fun k => v x (flattenMonomial I n q u k)),
    Fintype.prod_prod_type]
  simp [flattenMonomial]

theorem hilbert_veronese (P : A → I → F) (S : Set A) (q n : ℕ) :
    hilbert (locusIdeal (fun x => veronese q (P x)) S) n = hilbert (locusIdeal P S) (n*q) := by
  rw [hilbert_rank,hilbert_rank,evaluation_veronese,LinearEquiv.finrank_map_eq]

theorem projective_veronese (hp : ∀ x, P x ≠ 0) (hs : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    dimension (fun x => veronese q (P x)) S = dimension P S ∧
    projectiveDegree (fun x => veronese q (P x)) S =
      (q:ℤ)^dimension P S * projectiveDegree P S := by
  have hd := arith_diff_dilate (hilbert_numerical (locus_homogeneous P S)).degree q hq 0
  have h : hilbert (locusIdeal (fun x => veronese q (P x)) S) =
      fun n => hilbert (locusIdeal P S) (q*n+0) := by
    funext n
    rw [hilbert_veronese,Nat.mul_comm,Nat.add_zero]
  rw [← h] at hd
  apply arith_leading_unique hd
  have h1 := projectiveDegree_pos P hp hs
  change (q:ℤ)^dimension P S * projectiveDegree P S ≠ 0
  positivity

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem hilbertMean_veronese (P : A → I → F) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    hilbertMean (fun x => veronese q (P x)) n = q * hilbertMean P (n*q) := by
  rw [hilbertMean,hilbertMean,evaluation_veronese,LinearEquiv.finrank_map_eq,
    grassHeight_reindex,Nat.cast_mul,← mul_assoc,mul_div_assoc']
  symm
  rw [mul_comm (q:ℝ), mul_div_mul_right _ _ (by positivity)]

variable [AddCommGroup A]

/-- Top self-pairing via the canonical Hilbert limsup. -/
def upperHilbertIntersection (P : A → I → F) (S : Set A) : ℝ :=
  ((dimension P S:ℝ)+1) * (projectiveDegree P S:ℝ) * upperHilbertMean P S

variable [IsAlgClosed F]

theorem PolarizedModel.upperHilbert_square (H : PolarizedModel P) (hS : IntegralProper P S) :
    upperHilbertIntersection (segreSquare P) (S ×ˢ S) =
      2 * (((dimension P S + dimension P S + 1).choose (dimension P S)):ℝ) *
        (projectiveDegree P S:ℝ) * upperHilbertIntersection P S := by
  obtain ⟨hd,hD⟩ := projective_outer H.nonzero H.nonzero hS.integral.1 hS.integral.1
  change dimension (segreSquare P) (S ×ˢ S) = _ at hd
  change projectiveDegree (segreSquare P) (S ×ˢ S) = _ at hD
  have h := Nat.choose_mul_succ_eq (dimension P S + dimension P S) (dimension P S)
  rw [show dimension P S + dimension P S + 1 - dimension P S = dimension P S + 1 by omega] at h
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [upperHilbertIntersection,upperHilbertIntersection,hd,hD,H.square_mean hS]
  push_cast at he ⊢
  linear_combination (2 * (projectiveDegree P S:ℝ)^2 * upperHilbertMean P S) * he

end
end Bogomolov
