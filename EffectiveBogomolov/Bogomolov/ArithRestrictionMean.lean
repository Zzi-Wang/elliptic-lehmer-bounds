import Bogomolov.MetricEmbedMean
import Bogomolov.ArithPlaceMap

/-! Restriction of archimedean places. Representatives can be
aligned consistently with a fixed totally imaginary base field. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {K L M : Type*} [Field K] [Field L] [Field M]

def arithRestrict (ι : K →+* L) (v : InfinitePlace L) :=
  InfinitePlace.mk (v.embedding.comp ι)

theorem arithRestrict_mk (ι : K →+* L) (τ : L →+* ℂ) :
    arithRestrict ι (InfinitePlace.mk τ) = InfinitePlace.mk (τ.comp ι) := by
  rw [arithRestrict]
  rcases InfinitePlace.embedding_mk_eq τ with h|h
  · rw [h]
  · rw [h]
    exact InfinitePlace.mk_conjugate_eq (τ.comp ι)

theorem arithRestrict_comp (ι : K →+* L) (ρ : L →+* M) (w : InfinitePlace M) :
    arithRestrict ι (arithRestrict ρ w) = arithRestrict (ρ.comp ι) w := by
  rw [show arithRestrict ρ w = InfinitePlace.mk (w.embedding.comp ρ) from rfl,arithRestrict_mk]
  rfl

theorem arith_archMean_restrict [NumberField K] [NumberField L]
    (ι : K →+* L) (f : InfinitePlace K → ℝ) :
    archMean (fun w => f (arithRestrict ι w)) = archMean f := by
  rw [← embeddingMean_places,← embeddingMean_places f]
  simp only [arithRestrict_mk]
  exact embeddingMean_extension ι (fun σ => f (InfinitePlace.mk σ))

theorem arith_aligned_place (ι : K →+* L) (τ : L →+* ℂ) :
    InfinitePlace.mk (alignedEmbedding ι τ) = InfinitePlace.mk τ := by
  unfold alignedEmbedding
  split
  · rfl
  · exact InfinitePlace.mk_conjugate_eq τ

theorem arith_aligned_unique [IsTotallyComplex K] (ι : K →+* L)
    {σ τ : L →+* ℂ} (h : InfinitePlace.mk σ = InfinitePlace.mk τ)
    (he : σ.comp ι = τ.comp ι) : σ = τ := by
  rcases InfinitePlace.mk_eq_iff.mp h with h|h
  · exact h
  · have he' : ComplexEmbedding.conjugate (σ.comp ι) = σ.comp ι :=
      (congrArg (fun v : L →+* ℂ => v.comp ι) h).trans he.symm
    exact False.elim (IsTotallyComplex.complexEmbedding_not_isReal _
      (ComplexEmbedding.isReal_iff.mpr he'))

theorem arith_aligned_eq [IsTotallyComplex K] (ι : K →+* L)
    {σ τ : L →+* ℂ} (h : InfinitePlace.mk σ = InfinitePlace.mk τ) :
    alignedEmbedding ι σ = alignedEmbedding ι τ := by
  apply arith_aligned_unique ι
  · rw [arith_aligned_place,arith_aligned_place,h]
  · rw [alignedEmbedding_restrict,alignedEmbedding_restrict,
      ← arithRestrict_mk,← arithRestrict_mk,h]

end
end Bogomolov
