import Bogomolov.ArithRingPositive
import Bogomolov.ArithFilterRegular

/-! Bigraded linear series inside an arbitrary algebra, including
function fields and their extensions. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K R I J : Type*} [Field K] [CommRing R] [Algebra K R]

def biSpace (U V : Submodule K R) (k : Grid) := U^k.1 * V^k.2

def biSpaceRank (U V : Submodule K R) (k : Grid) : ℤ := finrank K (biSpace U V k)

theorem biSpace_add (U V : Submodule K R) (k l : Grid) :
    biSpace U V (k+l) = biSpace U V k * biSpace U V l := by
  simp only [biSpace,Prod.fst_add,Prod.snd_add,pow_add]
  ac_rfl

theorem biSpace_mul_mem {U V : Submodule K R} {k l : Grid} {x y : R}
    (hx : x ∈ biSpace U V k) (hy : y ∈ biSpace U V l) : x*y ∈ biSpace U V (k+l) := by
  rw [biSpace_add]
  exact Submodule.mul_mem_mul hx hy

theorem biSpace_finite {U V : Submodule K R} (hu : U.FG) (hv : V.FG) (k : Grid) :
    Module.Finite K (biSpace U V k) :=
  Module.Finite.iff_fg.mpr ((hu.pow _).mul (hv.pow _))

theorem biSpace_unit (U V : Submodule K R) : (1:R) ∈ biSpace U V (0,0) := by
  simp [biSpace]
  exact ⟨1,map_one _⟩

theorem biSpaceRank_flip (U V : Submodule K R) (k : Grid) :
    biSpaceRank U V k.swap = biSpaceRank V U k := by
  unfold biSpaceRank biSpace
  rw [Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem arith_finite_generators (U : Submodule K R) (hu : U.FG) :
    ∃ n, ∃ u : Fin n → R, Submodule.span K (Set.range u) = U := by
  obtain ⟨s,hs⟩ := hu
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_,fun i => e i,?_⟩
  change Submodule.span K (Set.range (Subtype.val ∘ e)) = _
  rw [e.surjective.range_comp,Subtype.range_coe_subtype]
  exact hs

variable (K) (u : I → R) (v : J → R)

def seriesMap : MvPolynomial (I ⊕ J) K →ₐ[K] R := aeval (Sum.elim u v)

def seriesIdeal : Ideal (MvPolynomial (I ⊕ J) K) :=
  Ideal.span {p | (∃ k, p ∈ biPiece I J K k) ∧ seriesMap K u v p = 0}

theorem seriesIdeal_homogeneous : BiHomogeneous (seriesIdeal K u v) :=
  Ideal.homogeneous_span _ _ (fun _ h => h.1)

theorem seriesIdeal_vanish {p : MvPolynomial (I ⊕ J) K} (h : p ∈ seriesIdeal K u v) :
    seriesMap K u v p = 0 := by
  have h' : seriesIdeal K u v ≤ RingHom.ker (seriesMap K u v).toRingHom :=
    Ideal.span_le.mpr fun _ hp => RingHom.mem_ker.mpr hp.2
  exact RingHom.mem_ker.mp (h' h)

theorem seriesMap_left : (biLeft I J K).map (seriesMap K u v).toLinearMap =
    Submodule.span K (Set.range u) := by
  rw [biLeft,Submodule.map_span,← Set.range_comp]
  simp only [seriesMap,AlgHom.toLinearMap_apply,Function.comp_def,aeval_X,Sum.elim_inl]

theorem seriesMap_right : (biRight I J K).map (seriesMap K u v).toLinearMap =
    Submodule.span K (Set.range v) := by
  rw [biRight,Submodule.map_span,← Set.range_comp]
  simp only [seriesMap,AlgHom.toLinearMap_apply,Function.comp_def,aeval_X,Sum.elim_inr]

theorem seriesMap_piece (k : Grid) :
    (biPiece I J K k).map (seriesMap K u v).toLinearMap =
      biSpace (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v)) k := by
  rw [biPiece_eq,biStage,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
    seriesMap_left,seriesMap_right]
  rfl

theorem seriesMap_kernel (k : Grid) :
    (LinearMap.ker ((seriesMap K u v).toLinearMap.domRestrict (biPiece I J K k))).map
      (biPiece I J K k).subtype = biKernel (seriesIdeal K u v) k := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.prop,Ideal.subset_span ⟨⟨k,q.prop⟩,LinearMap.mem_ker.mp hq⟩⟩
  · intro hp
    exact ⟨⟨p,hp.1⟩,LinearMap.mem_ker.mpr (seriesIdeal_vanish K u v hp.2),rfl⟩


theorem seriesMap_hilbert [Finite I] [Finite J] :
    biHilbert (seriesIdeal K u v) =
      biSpaceRank (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v)) := by
  funext k
  have := biPiece_finite I J K k
  have h := ((seriesMap K u v).toLinearMap.domRestrict (biPiece I J K k)).finrank_range_add_finrank_ker
  have he : LinearMap.range ((seriesMap K u v).toLinearMap.domRestrict (biPiece I J K k)) =
      biSpace (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v)) k := by
    rw [← seriesMap_piece]
    exact (LinearMap.range_comp _ _).trans (by rw [Submodule.range_subtype])
  rw [he] at h
  rw [biHilbert,← seriesMap_kernel,Submodule.finrank_map_subtype_eq,biSpaceRank]
  omega

variable {K}

theorem biSpaceRank_properties {U V : Submodule K R} (hu : U.FG) (hv : V.FG) :
    GridPositive (biSpaceRank U V) ∧ ∃ n, GridOrder (biSpaceRank U V) n := by
  obtain ⟨n,u,rfl⟩ := arith_finite_generators U hu
  obtain ⟨m,v,rfl⟩ := arith_finite_generators V hv
  rw [← seriesMap_hilbert]
  have h := seriesIdeal_homogeneous K u v
  exact ⟨biHilbert_positive h,gridOrder_exists (biHilbert_numerical h (Or.inl rfl))
    (biHilbert_numerical h (Or.inr rfl))⟩

end
end Bogomolov
