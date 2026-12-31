import Bogomolov.ArithFamilyParallelogram
import Bogomolov.ArithFamilyIndex

/-! Adding a complementary positive system before a bounded
projection controls the constant term of the surface test. -/
namespace Bogomolov
open Set Filter
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J] {P : Y → I → F}
    {Q : Y → J → F} {S T : Set Y} {A B W Z : SectionFamily Y F}

theorem SectionFamily.degree_le_add (ha : A.RegularOn Q) (hb : B.RegularOn Q)
    (h : A.Recovers Q) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S) :
    A.degree S ≤ (A+B).degree S := by
  have he := A.add_coords B
  have hd₁ := h.dimension ha hq hi
  have hd₂ := (h.add B).dimension (ha.add hb) hq hi
  have hj := (ha.add hb).integral hi
  rw [sectionSet_topology he] at hj
  have hj' := arith_restrict_integral hj
  rw [show (fun x : S => diagonalSeries A.coords B.coords x) =
    diagonalSeries (arith_slice A.coords S) (arith_slice B.coords S) from rfl] at hj'
  rw [degree,degree,sectionSet_degree he,← slice_degree,← slice_degree (diagonalSeries A.coords B.coords) S]
  have hd : dimension (arith_slice A.coords S) univ =
      dimension (arith_slice (diagonalSeries A.coords B.coords) S) univ := by
    rw [slice_dimension,slice_dimension,← sectionSet_dimension he,hd₁,hd₂]
  unfold dimension at hd
  have h₁ := (hilbert_numerical (locus_homogeneous (arith_slice A.coords S) univ)).degree
  rw [hd] at h₁
  apply arith_parallel_le h₁ (hilbert_numerical (locus_homogeneous _ _)).degree
  intro n
  rw [← biRank_left _ (arith_slice B.coords S)]
  exact (biRank_monotone (fun _ => A.nonzero _) (fun _ => B.nonzero _) hj'
    (show (n,0) ≤ (n,n) from ⟨le_rfl,Nat.zero_le _⟩)).trans_eq
    (biRank_diagonal (arith_slice A.coords S) (arith_slice B.coords S) n)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {C c : ℝ} {m : ℕ}

theorem SectionFamily.projected_cost (ha : A.RegularOn Q) (hb : B.RegularOn Q)
    (h : A.Recovers Q) (hw : W.RegularOn Q) (hW : W.Recovers Q)
    (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (hd : dimension Q S = 2) (hc : 0 ≤ c)
    (hp : BoundedProjection (A+B).coords W.coords C) :
    A.volume S + 3*c*A.degree S ≤ W.volume S + 3*(C+c)*W.degree S := by
  have h₁ := ((h.add B).dimension (ha.add hb) hq hi).trans hd
  have h₂ := (hW.dimension hw hq hi).trans hd
  have h₃ := hp.volume (A+B).nonzero W.nonzero (hw.integral hi) h₁ h₂
  have h₄ : A.degree S ≤ W.degree S := (degree_le_add ha hb h hq hi).trans
    (hp.degree (h₁.trans h₂.symm))
  change (A+B).volume S ≤ W.volume S + (((2:ℕ):ℝ)+1)*W.degree S*C at h₃
  rw [Nat.cast_ofNat] at h₃
  have h₅ : (A.degree S:ℝ) ≤ W.degree S := by exact_mod_cast h₄
  linarith [volume_le_add ha hb h hq hi,mul_le_mul_of_nonneg_left h₅ hc]

theorem SparseFlag.surface_projected (hl : SparseFlag Q S T 1 m c)
    (ha : A.RegularOn Q) (hb : B.RegularOn Q)
    (hA : A.Recovers Q)
    (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q) (hd : dimension Q S = 2)
    (hw : W.RegularOn Q) (hW : W.Recovers Q) (hz : Z.RegularOn Q)
    (hp : BoundedProjection (A+B+sectionFamily Q hq+Z).coords W.coords C) :
    3*(-A.indexValue B T) ≤ m*(W.volume S + 3*(C+c)*W.degree S) := by
  have h₁ := hl.family_bound (ha.add hb) (hA.add B) hq hc hd
  have h₂ := SectionFamily.projected_cost ((ha.add hb).add (sectionFamily_self hq))
    hz ((hA.add B).add _) hw hW hq hl.flag.start_integral hd hl.cost_nonneg hp
  exact (mul_le_mul_of_nonneg_left (SectionFamily.index_floor ha hb hl.flag.integral)
    (by norm_num : (0:ℝ) ≤ 3)).trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))

end
end Bogomolov
