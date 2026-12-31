import Bogomolov.ArithDenseVolume

/-! The axis of the two-variable filtration is the true single
Hilbert determinant, including its leading term. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem biHeight_left (P : Y → I → F) (Q : Y → J → F) (n : ℕ) :
    biHeight P Q (n,0) = grassHeight (evaluationSpace P n) := by
  let e := Equiv.prodUnique (Fin n → I) (Fin 0 → J)
  have he : biEvaluation P Q (n,0) = (evaluationSpace P n).map
      (LinearEquiv.funCongrLeft F F e).toLinearMap := by
    rw [biEvaluation,evaluationSpace,Submodule.map_span,← Set.range_comp]
    congr 2
    funext x i
    change veronese n (P x) i.1 * veronese 0 (Q x) i.2 = veronese n (P x) i.1
    simp [veronese]
  rw [biHeight,he,grassHeight_reindex]

theorem biPieceHeight_left (P : Y → I → F) (Q : Y → J → F) (S : Set Y) (n : ℕ) :
    biPieceHeight P Q S (n,0) = pieceHeight P S n := biHeight_left _ _ _

variable [IsAlgClosed F] {P : Y → I → F} {Q : Y → J → F} {S T : Set Y}
    {e a b r k m : ℕ} {c : ℝ}

theorem pieceHeight_ray_limit (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski P) T)
    (hr : dimension P T = r) (ha : 0 < a) :
    Tendsto (fun n : ℕ => pieceHeight P T (a*n) / (n:ℝ)^(r+1))
      atTop (𝓝 ((a:ℝ)^(r+1) * locusVolume P T / (r+1).factorial)) := by
  have ht : Tendsto (fun n => a*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id
  have h := ((pieceHeight_tendsto hp hi hr).comp ht).const_mul ((a:ℝ)^(r+1))
  rw [← mul_div_assoc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  field_simp

theorem SparseFlag.axis_bound (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = r+k) (ht : dimension P T = r) (ha : 0 < a) (hb : 0 < b) :
    ((r+k+1).choose k:ℝ) * b^k * ((a:ℝ)^(r+1) * locusVolume P T) ≤
      m * (locusVolume (scaledDiagonal P Q a b) S + (((r+k:ℕ):ℝ)+1) *
        b * c * projectiveDegree (scaledDiagonal P Q a b) S) := by
  have hi := hl.flag.start_integral
  have hs := (scaledDiagonal_locus_dimension h hp hq hi ha hb).trans hr
  have h₁ := pieceHeight_ray_limit hp (h.locus_integral hl.flag.integral) ht ha
  have h₂ := correctedHeight_limit h hp hq hi hs c
  obtain ⟨N,hN⟩ := hl.biheight h hp hq hc
  apply arith_flag_limit (N := N) h₁ h₂ hb
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₀ := hN _ (hn.trans (Nat.le_mul_of_pos_left n ha)) 0 _
    (hn.trans (Nat.le_mul_of_pos_left n hb))
  rwa [biPieceHeight_left,Nat.add_zero] at h₀

end
end Bogomolov
