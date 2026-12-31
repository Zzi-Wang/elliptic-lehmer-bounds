import Bogomolov.ArithRestrictionMean

/-! Archimedean averages computed over a variable finite extension
of the common coefficient field. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

structure ArithAbove (K : IntermediateField ℚ F) where
  place : InfinitePlace K
  embedding : F →+* ℂ
  over : embedding.comp K.val.toRingHom = place.embedding

variable [Algebra.IsAlgebraic ℚ F] {K L M : IntermediateField ℚ F}

def arithAbove (h : K ≤ L) (w : InfinitePlace L) : ArithAbove K where
  place := arithRestrict (IntermediateField.inclusion h).toRingHom w
  embedding := alignedEmbedding K.val.toRingHom (archFiberEmbedding w)
  over := by
    rw [alignedEmbedding_restrict]
    have he : (archFiberEmbedding w).comp K.val.toRingHom =
        w.embedding.comp (IntermediateField.inclusion h).toRingHom := by
      exact congrArg (fun u : L →+* ℂ => u.comp (IntermediateField.inclusion h).toRingHom)
        (archFiberEmbedding_over w)
    rw [he];rfl

theorem arithAbove_restrict (h : K ≤ L) (w : InfinitePlace L) :
    (arithAbove h w).embedding.comp L.val.toRingHom =
      alignedEmbedding (IntermediateField.inclusion h).toRingHom w.embedding := by
  have ht := alignedEmbedding_tower (IntermediateField.inclusion h).toRingHom
    L.val.toRingHom (archFiberEmbedding w)
  rw [archFiberEmbedding_over] at ht
  exact ht

theorem arithAbove_place (h : K ≤ L) (w : InfinitePlace L) :
    InfinitePlace.mk ((arithAbove h w).embedding.comp L.val.toRingHom) = w := by
  rw [arithAbove_restrict,arith_aligned_place,InfinitePlace.mk_embedding]

def arithMeanOver [NumberField L] (h : K ≤ L) (f : ArithAbove K → ℝ) :=
  archMean (fun w : InfinitePlace L => f (arithAbove h w))

theorem arithMeanOver_base [NumberField K] [NumberField L] (h : K ≤ L)
    (f : InfinitePlace K → ℝ) :
    arithMeanOver h (fun v => f v.place) = archMean f :=
  arith_archMean_restrict (IntermediateField.inclusion h).toRingHom f

theorem arithMeanOver_compare [NumberField K] [NumberField L] (h : K ≤ L)
    {f : ArithAbove K → ℝ} {g : InfinitePlace K → ℝ} {ε : ℝ}
    (he : ∀ v, |f v-g v.place| ≤ ε) :
    |arithMeanOver h f - archMean g| ≤ ε := by
  rw [← arithMeanOver_base h g,arithMeanOver,arithMeanOver,archMean,archMean,
    ← Finset.sum_sub_distrib]
  simpa only [archMean,mul_sub] using
    archMean_bound (φ := fun w : InfinitePlace L => f (arithAbove h w)-g (arithAbove h w).place)
      (fun w => he (arithAbove h w))

theorem arithAbove_tower [IsTotallyComplex K] (h : K ≤ L) (j : L ≤ M) (w : InfinitePlace M) :
    (arithAbove (h.trans j) w).place =
        (arithAbove h (arithRestrict (IntermediateField.inclusion j).toRingHom w)).place ∧
      (arithAbove (h.trans j) w).embedding.comp L.val.toRingHom =
        (arithAbove h (arithRestrict (IntermediateField.inclusion j).toRingHom w)).embedding.comp
          L.val.toRingHom := by
  let v := arithRestrict (IntermediateField.inclusion j).toRingHom w
  have hp : (arithAbove (h.trans j) w).place = (arithAbove h v).place :=
    (arithRestrict_comp (IntermediateField.inclusion h).toRingHom
      (IntermediateField.inclusion j).toRingHom w).symm
  refine ⟨hp,?_⟩
  have he : (arithAbove (h.trans j) w).embedding.comp L.val.toRingHom =
      ((arithAbove (h.trans j) w).embedding.comp M.val.toRingHom).comp
        (IntermediateField.inclusion j).toRingHom := rfl
  apply arith_aligned_unique (IntermediateField.inclusion h).toRingHom
  · rw [he,← arithRestrict_mk,arithAbove_place,arithAbove_place]
  · exact (arithAbove (h.trans j) w).over.trans
      ((congrArg InfinitePlace.embedding hp).trans (arithAbove h v).over.symm)

theorem arithMeanOver_extension [IsTotallyComplex K] [NumberField L] [NumberField M]
    (h : K ≤ L) (j : L ≤ M) {f : ArithAbove K → ℝ}
    (hf : ∀ v w, v.place = w.place →
      v.embedding.comp L.val.toRingHom = w.embedding.comp L.val.toRingHom → f v = f w) :
    arithMeanOver (h.trans j) f = arithMeanOver h f := by
  unfold arithMeanOver
  rw [← arith_archMean_restrict (IntermediateField.inclusion j).toRingHom (fun w => f (arithAbove h w))]
  apply congrArg archMean
  funext w
  exact hf _ _ (arithAbove_tower h j w).1 (arithAbove_tower h j w).2

end
end Bogomolov
