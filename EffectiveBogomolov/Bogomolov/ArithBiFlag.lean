import Bogomolov.ArithBiSliceGrass
import Bogomolov.ArithSparseFlag
import Bogomolov.ArithFlagCounting

/-! Correcting the determinant by an explicit linear cost gives a
filtration inequality with no error along the entire flag. -/
namespace Bogomolov
open Filter Set Module MvPolynomial
noncomputable section

theorem arith_correct_grass {A B C R T c δ : ℝ} {j d : ℕ}
    (h : B + A ≤ C + R*δ) (hr : 0 ≤ R) (ht : 0 ≤ T) (hc : 0 ≤ c)
    (hd : 0 < d) (hδ : 0 ≤ δ) :
    B + c*(j+d:ℕ)*T + (A + (c+δ/d)*j*R) ≤ C + (c+δ/d)*(j+d:ℕ)*(R+T) := by
  have h₁ : 0 ≤ (c+δ/d)*(d:ℝ)*R - δ*R := by
    rw [add_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    linarith [mul_nonneg (mul_nonneg hc (Nat.cast_nonneg d)) hr]
  have h₂ := mul_nonneg (mul_nonneg (div_nonneg hδ (Nat.cast_nonneg d))
    (show 0 ≤ (j:ℝ)+d by positivity)) ht
  rw [Nat.cast_add]
  linarith

variable {Y I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : Y → I → F} {Q : Y → J → F} {d e k m : ℕ} {S T : Set Y} {c : ℝ}

theorem SparseFlag.cost_nonneg (h : SparseFlag Q S T k m c) : 0 ≤ c := by
  induction h with
  | nil _ => exact le_rfl
  | cut _ _ _ _ _ _ _ _ _ ih =>
    exact add_nonneg ih (div_nonneg (add_nonneg (absHeight_nonneg _) (Real.log_natCast_nonneg _))
      (Nat.cast_nonneg _))

variable [Fintype I] [Fintype J]

def correctedHeight (P : Y → I → F) (Q : Y → J → F) (S : Set Y) (c : ℝ) (g : Grid) :=
  biPieceHeight P Q S g + c*g.2*(biRank (arith_slice P S) (arith_slice Q S) g:ℝ)

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I] [Fintype J] in
theorem biRank_real_nonneg (P : Y → I → F) (Q : Y → J → F) (g : Grid) :
    0 ≤ (biRank P Q g : ℝ) := by rw [biRank,Int.cast_natCast];positivity

theorem biPieceHeight_nonneg (P : Y → I → F) (Q : Y → J → F) (S : Set Y) (g : Grid) :
    0 ≤ biPieceHeight P Q S g := grassHeight_nonneg _

theorem correctedHeight_nonneg (P : Y → I → F) (Q : Y → J → F) (S : Set Y)
    (hc : 0 ≤ c) (g : Grid) : 0 ≤ correctedHeight P Q S c g :=
  add_nonneg (biPieceHeight_nonneg P Q S g) (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _))
    (biRank_real_nonneg _ _ _))

variable [IsAlgClosed F]

theorem correctedHeight_step {q : ℕ} {a : Fin q → F} {w : Fin q → Fin d → J}
    (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hi : @IsIrreducible Y (zariski Q) S) (ht : T ⊆ S)
    (hd : 0 < d) {f : MvPolynomial J F} (hf : f.IsHomogeneous d)
    {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T))
    (ha : ∀ y ∈ S, eval (Q y) f = ∑ t, a t * veronese d (Q y) (w t)) (hc' : 0 ≤ c) :
    ∀ᶠ g in atTop,
      correctedHeight P Q T c (g+(0,d)) +
        correctedHeight P Q S (c+(absHeight a + Real.log q)/d) g ≤
      correctedHeight P Q S (c+(absHeight a + Real.log q)/d) (g+(0,d)) := by
  filter_upwards [arith_cut_bigrass h hp hq hc hi ht hf hx he hs ha,
    arith_cut_birank h hp hq hc hi ht hf hx he hs] with g hg hg'
  rw [Fintype.card_fin] at hg
  unfold correctedHeight
  rw [hg',Int.cast_add]
  exact arith_correct_grass (j := g.2) hg
    (biRank_real_nonneg _ _ _) (biRank_real_nonneg _ _ _) hc'
    hd (add_nonneg (absHeight_nonneg _) (Real.log_natCast_nonneg _))

theorem SparseFlag.biheight (hl : SparseFlag Q S T k m c)
    (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q) :
    ∃ N, ∀ i ≥ N, ∀ b, ∀ j ≥ N, ((j-N:ℕ):ℝ)^k * biPieceHeight P Q T (i,b) ≤
      k.factorial*m*correctedHeight P Q S c (i,j+b) := by
  induction hl with
  | @nil S hi =>
    refine ⟨0,fun i _ b j _ => ?_⟩
    simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,correctedHeight,zero_mul,add_zero]
    have h₁ : @IsIrreducible S (zariski (diagonalSeries (arith_slice P S)
        (arith_slice Q S))) univ :=
      ((h.pull _).diagonal (RegularSeries.refl _)).irreducible (arith_restrict_integral hi)
    exact biHeight_monotone (fun _ => hp _) (fun _ => hq _) h₁
      (show (i,b) ≤ (i,j+b) from ⟨le_rfl,Nat.le_add_left _ _⟩)
  | @cut S U T k m d q f x a w c hi ht hd hf hx he hs ha tail ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨g,hg⟩ := eventually_atTop.mp
      (correctedHeight_step h hp hq hc hi ht hd hf hx he hs ha tail.cost_nonneg)
    let N := M+g.1+g.2
    let C := c+(absHeight a + Real.log q)/d
    have hC : 0 ≤ C := add_nonneg tail.cost_nonneg (div_nonneg
      (add_nonneg (absHeight_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _))
    refine ⟨N+d,fun i hi b j hj => ?_⟩
    have hv (j) := correctedHeight_nonneg P Q S hC (i,j+b)
    have hs' (j : ℕ) (hj : N ≤ j) :
        correctedHeight P Q U c (i,j+d+b) + correctedHeight P Q S C (i,j+b) ≤
          correctedHeight P Q S C (i,j+d+b) := by
      rw [show (i,j+d+b) = (i,j+b)+(0,d) from Prod.ext rfl (by simp [add_right_comm])]
      exact hg _ ⟨by unfold N at hi;omega,by unfold N at hj;change g.2 ≤ j+b;omega⟩
    have hb := biPieceHeight_nonneg P Q T (i,b)
    have hw (j : ℕ) (hj : N ≤ j) :
        ((j-N:ℕ):ℝ)^k * biPieceHeight P Q T (i,b) ≤
          k.factorial*m*correctedHeight P Q U c (i,j+b) := by
      apply le_trans _ (hM i (by unfold N at hi;omega) b j (by unfold N at hj;omega))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (by unfold N;omega)) k) hb
    exact arith_flag_step (V := fun j => correctedHeight P Q S C (i,j+b))
      (W := fun j => correctedHeight P Q U c (i,j+b))
      hd hb hv hs' hw j hj

end
end Bogomolov
