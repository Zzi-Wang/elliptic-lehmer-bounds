import SchemeBridge.PatchIncidence
import Bogomolov.MetricReindex
import Bogomolov.RegularAtlas

/-! Projective degree as a Fubini–Study volume, including construction
of an atlas for each complex projective model and every integral closed
subvariety. -/
open Bogomolov MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SchemeBridge
variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
  (H : PolarizedModel P) {S T : Set A}

include H in
theorem degree_by_atlas {N : ℕ} {e : Fin (N+1) ≃ I}
    (hi : @IsIrreducible A (zariski P) S) (hs : @IsClosed A (zariski P) S)
    (ht : @IsClosed A (zariski P) T) (hlt : T ⊂ S)
    (C : AffineAtlas P (S \ T) e (dimension P S)) :
    fsArea C.affine C.piece = ((projectiveDegree P S).toNat : ℝ≥0∞) := by
  let R := metricReindex P e
  have hz : @IsClosed _ (zariski R) S := by unfold R;rw [metricReindex_topology P e];exact hs
  have hT : @IsClosed _ (zariski R) T := by unfold R;rw [metricReindex_topology P e];exact ht
  have hir : @IsIrreducible _ (zariski R) S := by unfold R;rw [metricReindex_topology P e];exact hi
  have hd : dimension R S = dimension P S := metricReindex_dimension P e S
  have h := fsArea_degree R C.piece C.point C.affine C.measurable C.smooth C.injective
    C.disjoint C.normalized (metricReindex_closed P e H.closed)
    (metricReindex_nonzero P e H.nonzero) (metricReindex_separates P e H.separates)
    hz hir hT hlt hd C.cover
  exact h.trans (by rw [show projectiveDegree R S = projectiveDegree P S from
    metricReindex_degree P e S])

include H in
theorem exists_degree_atlas
    (hi : @IsIrreducible A (zariski P) S) (hs : @IsClosed A (zariski P) S) :
    ∃ (N : ℕ) (e : Fin (N+1) ≃ I) (T : Set A), @IsClosed A (zariski P) T ∧ T ⊂ S ∧
      ∃ C : AffineAtlas P (S \ T) e (dimension P S),
        fsArea C.affine C.piece = ((projectiveDegree P S).toNat : ℝ≥0∞) ∧
        (fsArea C.affine C.piece).toReal = (projectiveDegree P S:ℝ) := by
  obtain ⟨N,e,T,ht,hlt,⟨C⟩⟩ := exists_regular_affine_atlas H hi hs
  have h := degree_by_atlas H hi hs ht hlt C
  refine ⟨N,e,T,ht,hlt,C,h,?_⟩
  rw [h,ENNReal.toReal_natCast,← Int.cast_natCast,Int.toNat_of_nonneg
    (projectiveDegree_pos P H.nonzero hi.1).le]

end SchemeBridge
end
