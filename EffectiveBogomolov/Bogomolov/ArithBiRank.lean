import Bogomolov.ArithGrid
import Bogomolov.ArithOrbitDegree

/-! The numerical bivariate function is the rank of the product
of the homogeneous section spaces, for arbitrary point families. -/
namespace Bogomolov
open Module MvPolynomial Set
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {Y I J F : Type*} [Field F] (P : Y → I → F) (Q : Y → J → F)

def biMap : MvPolynomial (I ⊕ J) F →ₐ[F] (Y → F) :=
  aeval (Sum.elim (fun i x => P x i) (fun j x => Q x j))

def biIdeal : Ideal (MvPolynomial (I ⊕ J) F) :=
  Ideal.span {p | (∃ k, p ∈ biPiece I J F k) ∧ biMap P Q p = 0}

def biRank (k : Grid) : ℤ :=
  (finrank F ↥((linearSeries P)^k.1 * (linearSeries Q)^k.2 : Submodule F (Y → F)):ℤ)

theorem biIdeal_homogeneous : BiHomogeneous (biIdeal P Q) :=
  Ideal.homogeneous_span _ _ (fun _ h => h.1)

theorem biMap_left : (biLeft I J F).map (biMap P Q).toLinearMap = linearSeries P := by
  rw [biLeft,Submodule.map_span,← Set.range_comp]
  simp only [biMap,AlgHom.toLinearMap_apply,Function.comp_def,aeval_X,Sum.elim_inl,linearSeries]

theorem biMap_right : (biRight I J F).map (biMap P Q).toLinearMap = linearSeries Q := by
  rw [biRight,Submodule.map_span,← Set.range_comp]
  simp only [biMap,AlgHom.toLinearMap_apply,Function.comp_def,aeval_X,Sum.elim_inr,linearSeries]

theorem biMap_ker (k : Grid) :
    (LinearMap.ker ((biMap P Q).toLinearMap.domRestrict (biPiece I J F k))).map
      (biPiece I J F k).subtype = biKernel (biIdeal P Q) k := by
  have h : biIdeal P Q ≤ RingHom.ker (biMap P Q).toRingHom :=
    Ideal.span_le.mpr fun _ hp => RingHom.mem_ker.mpr hp.2
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.prop,Ideal.subset_span ⟨⟨k,q.prop⟩,LinearMap.mem_ker.mp hq⟩⟩
  · intro hp
    exact ⟨⟨p,hp.1⟩,LinearMap.mem_ker.mpr (RingHom.mem_ker.mp (h hp.2)),rfl⟩

theorem biMap_range (k : Grid) :
    LinearMap.range ((biMap P Q).toLinearMap.domRestrict (biPiece I J F k)) =
      (linearSeries P)^k.1 * (linearSeries Q)^k.2 := by
  change LinearMap.range ((biMap P Q).toLinearMap.comp (biPiece I J F k).subtype) = _
  rw [LinearMap.range_comp,Submodule.range_subtype,biPiece_eq,biStage,
    Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,biMap_left,biMap_right]

theorem biRank_flip (k : Grid) : biRank P Q k.swap = biRank Q P k := by
  unfold biRank
  rw [Prod.fst_swap,Prod.snd_swap,mul_comm]

variable [Fintype I] [Fintype J]

theorem biHilbert_rank : biHilbert (biIdeal P Q) = biRank P Q := by
  funext k
  have := biPiece_finite I J F k
  have h := ((biMap P Q).toLinearMap.domRestrict (biPiece I J F k)).finrank_range_add_finrank_ker
  rw [biMap_range] at h
  rw [biHilbert,← biMap_ker,Submodule.finrank_map_subtype_eq,biRank]
  omega

theorem biRank_numerical (d : Grid) (hd : d = (1,0) ∨ d = (0,1)) :
    gridNumerical d (biRank P Q) := by
  rw [← biHilbert_rank]
  exact biHilbert_numerical (biIdeal_homogeneous P Q) hd

theorem biRank_diagonal (n : ℕ) :
    biRank P Q (n,n) = hilbert (locusIdeal (diagonalSeries P Q) univ) n := by
  rw [← powerRank_hilbert,powerRank_series,linearSeries_diagonal,mul_pow]
  rfl

theorem biRank_ray (a b n : ℕ) :
    biRank P Q (a*n,b*n) =
      hilbert (locusIdeal (diagonalSeries (seriesPower P a) (seriesPower Q b)) univ) n := by
  rw [← powerRank_hilbert,powerRank_series,linearSeries_diagonal,linearSeries_pow,
    linearSeries_pow,mul_pow,← pow_mul,← pow_mul]
  rfl

end
end Bogomolov
