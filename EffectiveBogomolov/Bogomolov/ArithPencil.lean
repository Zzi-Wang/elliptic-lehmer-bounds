import Bogomolov.ArithBiSpace

/-! A regular pencil for a pair of finite linear series. Divisibility
is a statement inside products of spaces of sections, with a uniform
threshold in the second degree. -/
namespace Bogomolov
open Filter MvPolynomial Module Set
noncomputable section
variable {K R I J : Type*} [Field K] [CommRing R] [Algebra K R]

def PencilRegular (U V : Submodule K R) (x y : R) (N : ℕ) : Prop :=
  ∀ m n : ℕ, N ≤ n → ∀ z ∈ biSpace U V (m,n+1), ∀ w ∈ biSpace U V (m,n+1),
    z*y = w*x → ∃ r ∈ biSpace U V (m,n), z = r*x

theorem biPiece_gridY :
    biPiece I J K gridY = biRight I J K := by
  rw [biPiece_eq,biStage,gridY]
  simp

theorem biSpace_gridY (U V : Submodule K R) :
    biSpace U V gridY = V := by simp [biSpace,gridY]

theorem biSpace_mul_right {U V : Submodule K R} {m n : ℕ} {s t : R}
    (hs : s ∈ biSpace U V (m,n)) (ht : t ∈ V) : s*t ∈ biSpace U V (m,n+1) := by
  change s*t ∈ U^m * V^(n+1)
  rw [pow_succ,← mul_assoc]
  exact Submodule.mul_mem_mul hs ht

variable (u : I → R) (v : J → R) {f : MvPolynomial (I ⊕ J) K}

theorem seriesMap_divisor (hf : f ∈ biRight I J K)
    (k : Grid) {p : MvPolynomial (I ⊕ J) K} (hp : p ∈ biPiece I J K (k+gridY)) :
    p ∈ seriesIdeal K u v ⊔ Ideal.span {f} ↔
      ∃ r ∈ biSpace (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v)) k,
        seriesMap K u v p = r * seriesMap K u v f := by
  have hf' : f ∈ biPiece I J K gridY := by rw [biPiece_gridY];exact hf
  constructor
  · intro h
    have he : p ∈ biKernel (seriesIdeal K u v ⊔ Ideal.span {f}) (k+gridY) := ⟨hp,h⟩
    rw [bi_kernel_cut (seriesIdeal_homogeneous K u v) hf'] at he
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp he
    refine ⟨seriesMap K u v b,?_,?_⟩
    · rw [← seriesMap_piece]
      exact ⟨b,hb,rfl⟩
    · rw [map_add,seriesIdeal_vanish K u v ha.2,zero_add,LinearMap.mulRight_apply,map_mul]
  · rw [← seriesMap_piece]
    rintro ⟨_,⟨b,hb,rfl⟩,he⟩
    have h₀ : p-b*f ∈ seriesIdeal K u v := by
      apply Ideal.subset_span
      refine ⟨⟨k+gridY,Submodule.sub_mem _ hp
        (weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hb hf'))⟩,?_⟩
      rw [map_sub,map_mul,he]
      exact sub_self _
    exact Submodule.mem_sup.mpr ⟨_,h₀,b*f,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
      sub_add_cancel _ _⟩

variable [Infinite K] [Finite I] [Finite J]

theorem seriesMap_pencil (hf : f ∈ biRight I J K) :
    ∃ y ∈ Submodule.span K (Set.range v), ∃ N,
      PencilRegular (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v))
        (seriesMap K u v f) y N := by
  let U := seriesIdeal K u v ⊔ Ideal.span {f}
  obtain ⟨g,hg,h⟩ := arith_filter_regular (biRight I J K) U
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨seriesMap K u v g,?_,N,?_⟩
  · rw [← seriesMap_right K u]
    exact ⟨g,hg,rfl⟩
  intro m n hn z hz w hw he
  rw [← seriesMap_piece K u v] at hz hw
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨q,hq,rfl⟩ := hw
  have hg' : g ∈ biPiece I J K gridY := by rw [biPiece_gridY];exact hg
  have hf' : f ∈ biPiece I J K gridY := by rw [biPiece_gridY];exact hf
  have hdiff : p*g-q*f ∈ seriesIdeal K u v := by
    apply Ideal.subset_span
    refine ⟨⟨(m,n+1)+gridY,Submodule.sub_mem _
      (weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hp hg'))
      (weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hq hf'))⟩,?_⟩
    rw [map_sub,map_mul,map_mul]
    exact sub_eq_zero.mpr he
  have hpg : p*g ∈ U :=
    Submodule.mem_sup.mpr ⟨_,hdiff,q*f,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
      sub_add_cancel _ _⟩
  have hpu : p ∈ U := by
    rw [biPiece_eq] at hp
    exact hN (n+1) (by omega) ((biLeft I J K)^m) p hp hpg
  exact (seriesMap_divisor u v hf (m,n) hp).mp hpu

theorem exists_regular_pencil {U V : Submodule K R} (hu : U.FG) (hv : V.FG)
    {x : R} (hx : x ∈ V) : ∃ y ∈ V, ∃ N, PencilRegular U V x y N := by
  obtain ⟨i,u,rfl⟩ := arith_finite_generators U hu
  obtain ⟨j,v,rfl⟩ := arith_finite_generators V hv
  rw [← seriesMap_right K u] at hx
  obtain ⟨f,hf,rfl⟩ := hx
  exact seriesMap_pencil u v hf

end
end Bogomolov
