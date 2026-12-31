import Bogomolov.ArithSliceVolume
import Bogomolov.ArithFlagDegree

/-! Iterating arithmetic Bézout. The total normalized error is the
sum of the costs per degree of the cutting equations. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section

variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (P : A → I → F)

inductive SparseFlag : Set A → Set A → ℕ → ℕ → ℝ → Prop
  | nil {S : Set A} (hi : @IsIrreducible A (zariski P) S) : SparseFlag S S 0 1 0
  | cut {S T U : Set A} {k m d q : ℕ} {f : MvPolynomial I F} {x : A}
      {a : Fin q → F} {w : Fin q → Fin d → I} {c : ℝ}
      (hi : @IsIrreducible A (zariski P) S) (ht : T ⊆ S)
      (hd : 0 < d) (hf : f.IsHomogeneous d) (hx : x ∈ S) (he : eval (P x) f ≠ 0)
      (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T))
      (h : ∀ y ∈ S, eval (P y) f = ∑ t, a t * veronese d (P y) (w t))
      (tail : SparseFlag T U k m c) :
      SparseFlag S U (k+1) (m*d) (c+(absHeight a + Real.log q)/d)

variable {P} {S T : Set A} {k m r : ℕ} {c : ℝ}

theorem SparseFlag.flag (h : SparseFlag P S T k m c) : ProjectiveFlag P S T k m := by
  induction h with
  | nil hi => exact .nil hi
  | cut hi ht hd hf hx he hs _ _ ih => exact .cut hi ht hd hf hx he hs ih

variable [Fintype I] [IsAlgClosed F]

theorem SparseFlag.volume (h : SparseFlag P S T k m c)
    (hp : ∀ x, P x ≠ 0) (hr : dimension P S = r+k) :
    locusVolume P T ≤ m * (locusVolume P S + projectiveDegree P S * c) := by
  induction h with
  | nil _ => simp
  | @cut S U T k m d q f x a w c hi ht hd hf hx he hs ha tail ih =>
    have hh : dimension P S = (r+k)+1 := hr
    obtain ⟨hu,hD⟩ := arith_hypersurface_degree hp hi hh hd hf hx he hs
    have hb := arith_cut_volume hp hi tail.flag.start_integral ht hh hd hf hx he hs ha
    rw [Fintype.card_fin] at hb
    apply (ih hu).trans
    rw [hD,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc (m:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (add_le_add hb le_rfl).trans_eq
    field_simp
    ring

theorem SparseFlag.curve_mean (h : SparseFlag P S T k m c)
    (hp : ∀ x, P x ≠ 0) (hr : dimension P S = 1+k) :
    2 * projectiveMean (fun y : T => P y) ≤
      ((dimension P S:ℝ)+1)*projectiveMean (fun y : S => P y) + c := by
  obtain ⟨hd,hD⟩ := h.flag.degree hp hr
  have hv := h.volume hp hr
  rw [locusVolume_formula hp h.flag.integral,locusVolume_formula hp h.flag.start_integral,
    hd,hD,Int.cast_mul,Int.cast_natCast,Nat.cast_one] at hv
  have hm := h.flag.pos
  have h₀ := projectiveDegree_pos P hp h.flag.start_integral.1
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)*projectiveDegree P S by positivity)
  linarith

end
end Bogomolov
