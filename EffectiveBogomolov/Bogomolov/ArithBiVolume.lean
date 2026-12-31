import Bogomolov.ArithBiFlagLimit

/-! Arithmetic Bézout with one family cutting and an independent
system tested on the restriction. The coefficient of the restricted
height is the full binomial coefficient. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F} {S T : Set Y} {e a b j k m r : ℕ} {c : ℝ}

theorem scaledDiagonal_locus_dimension (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (ha : 0 < a) (hb : 0 < b) :
    dimension (scaledDiagonal P Q a b) S = dimension Q S := by
  let p := arith_slice P S
  let q := arith_slice Q S
  have h₀ : RegularSeries q p e := h.pull _
  have h₁ : @IsIrreducible S (zariski q) univ := arith_restrict_integral hi
  have hp' : ∀ x, p x ≠ 0 := fun _ => hp _
  have hq' : ∀ x, q x ≠ 0 := fun _ => hq _
  have h₂ := (scaledDiagonal_dimension hp' hq'
    ((h₀.diagonal (RegularSeries.refl q)).irreducible h₁) ha hb).trans
    (h₀.diagonal_dimension hq' hp' h₁)
  exact (slice_dimension _ _).symm.trans (h₂.trans (slice_dimension Q S))

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem SparseFlag.bivolume (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = r+k) (ht : dimension (scaledDiagonal P Q a j) T = r)
    (ha : 0 < a) (hb : 0 < b) :
    ((r+k+1).choose k:ℝ) * b^k * locusVolume (scaledDiagonal P Q a j) T ≤
      m * (locusVolume (scaledDiagonal P Q a (b+j)) S + (((r+k:ℕ):ℝ)+1) *
        (b+j:ℕ) * c * projectiveDegree (scaledDiagonal P Q a (b+j)) S) := by
  have hi := hl.flag.start_integral
  have hs := (scaledDiagonal_locus_dimension h hp hq hi ha (b := b+j) (by omega)).trans hr
  have h₁ := biPieceHeight_limit h hp hq hl.flag.integral ht
  have h₂ := correctedHeight_limit h hp hq hi hs c
  obtain ⟨N,hN⟩ := hl.biheight h hp hq hc
  apply arith_flag_limit (N := N) h₁ h₂ hb
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Nat.add_mul]
  exact hN _ (hn.trans (Nat.le_mul_of_pos_left n ha)) (j*n) _
    (hn.trans (Nat.le_mul_of_pos_left n hb))

theorem SparseFlag.bivolume_positive (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = r+k)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    ((r+k+1).choose k:ℝ) * b^k * locusVolume (scaledDiagonal P Q a j) T ≤
      m * (locusVolume (scaledDiagonal P Q a (b+j)) S + (((r+k:ℕ):ℝ)+1) *
        (b+j:ℕ) * c * projectiveDegree (scaledDiagonal P Q a (b+j)) S) :=
  hl.bivolume h hp hq hc hr
    ((scaledDiagonal_locus_dimension h hp hq hl.flag.integral ha hj).trans
      (hl.flag.degree hq hr).1) ha hb

end
end Bogomolov
