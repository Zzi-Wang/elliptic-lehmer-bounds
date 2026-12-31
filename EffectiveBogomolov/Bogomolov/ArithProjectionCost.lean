import Bogomolov.ArithBoundedProjection
import Bogomolov.ArithCanonicalLimit

/-! Passing from sparse formulas to volume bounds, and adding
costs of separate comparisons on the same projective variety. -/
namespace Bogomolov
open Set Filter Topology Real
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P P' : Y → I → F} {Q : Y → J → F} {S : Set Y} {C D : ℝ} {r : ℕ}

omit [Fintype I] in
theorem equalProjective.slice (h : equalProjective P P') (S : Set Y) :
    equalProjective (arith_slice P S) (arith_slice P' S) := fun x => h x

theorem equalProjective.locus_degree (h : equalProjective P P') (S : Set Y) :
    projectiveDegree P S = projectiveDegree P' S := by
  rw [← slice_degree P S,← slice_degree P' S]
  exact (h.slice S).degree

theorem equalProjective.locus_dimension (h : equalProjective P P') (S : Set Y) :
    Bogomolov.dimension P S = Bogomolov.dimension P' S := by
  rw [← slice_dimension P S,← slice_dimension P' S]
  exact (h.slice S).dimension

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem BoundedProjection.degree (h : BoundedProjection P Q C) (hd : dimension P S = dimension Q S) :
    projectiveDegree P S ≤ projectiveDegree Q S := by
  obtain ⟨_,a,u,P',he,h',_⟩ := h
  rw [← he.locus_degree S,← slice_degree P' S,← slice_degree Q S]
  exact series_degree_le (h'.slice S).series_le
    ((slice_dimension P' S).trans ((he.locus_dimension S).trans
      (hd.trans (slice_dimension Q S).symm)))

variable [IsAlgClosed F]

theorem equalProjective.locus_volume (h : equalProjective P P') (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) S) : locusVolume P S = locusVolume P' S := by
  have hp' : ∀ x, P' x ≠ 0 := by
    intro x
    obtain ⟨c,hc,he⟩ := h.symm x
    rw [he]
    exact smul_ne_zero hc (hp _)
  have hj : @IsIrreducible Y (zariski P') S := by rw [← h.topology];exact hi
  rw [locusVolume_formula hp hi,locusVolume_formula hp' hj,h.locus_degree S,h.locus_dimension S]
  exact congrArg (_ * ·) (h.slice S).mean

theorem BoundedProjection.volume (h : BoundedProjection P Q C)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (hP : dimension P S = r) (hQ : dimension Q S = r) :
    locusVolume P S ≤ locusVolume Q S + ((r:ℝ)+1)*projectiveDegree Q S*C := by
  have hj := h.regular.locus_integral hi
  obtain ⟨n,a,u,P',he,h',hc⟩ := h
  have hp' (x) : P' x ≠ 0 := by
    obtain ⟨c,hc,he⟩ := he x
    rw [he]
    exact smul_ne_zero hc (hp _)
  rw [he.symm.locus_volume hp hj]
  have h₁ := h'.locus_volume hp' hq hi ((he.locus_dimension _).trans hP) hQ
  rw [Fintype.card_fin] at h₁
  have h₀ := projectiveDegree_pos Q hq hi.1
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))

variable {A B A' B' : SectionFamily Y F}

omit [IsAlgClosed F] in
theorem BoundedProjection.pad (h : BoundedProjection A.coords B.coords C)
    (L : SectionFamily Y F) : BoundedProjection (A+L).coords (B+L).coords C :=
  (h.diagonal L.coords).transfer (A.add_coords L) (B.add_coords L).symm

omit [IsAlgClosed F] in
theorem BoundedProjection.add (h : BoundedProjection A.coords B.coords C)
    (h' : BoundedProjection A'.coords B'.coords D) :
    BoundedProjection (A+A').coords (B+B').coords (C+D) := by
  have he := h'.pad B
  rw [add_comm A' B,add_comm B' B] at he
  exact (h.pad A').trans he

omit [IsAlgClosed F] in
theorem BoundedProjection.smul (h : BoundedProjection A.coords B.coords C) (n : ℕ) :
    BoundedProjection (n • A).coords (n • B).coords (n*C) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul,Nat.cast_zero,zero_mul]
    exact BoundedProjection.select Subset.rfl
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

end
end Bogomolov
