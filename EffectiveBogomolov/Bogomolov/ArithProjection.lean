import Bogomolov.ArithTensorBasis

/-! Under a coordinate projection, the height of a subspace dominates
the sum of the heights of its image and of its kernel. -/
namespace Bogomolov
open Matrix Module Set
noncomputable section
variable {I J F K L : Type*} [Field F]

theorem project_minor [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (u : J → I) (v : K → I → F) (w : L → I → F)
    (h : ∀ i j, v i (u j) = 0) (a : K → I) (b : L → J) :
    minors (Sum.elim v w) (Sum.elim a (u ∘ b)) =
      minors v a * minors (LinearMap.funLeft F F u ∘ w) b := by
  let A := Matrix.of fun i j => v j (a i)
  let B := Matrix.of fun i j => w j (a i)
  let D := Matrix.of fun i j => w j (u (b i))
  have he : Matrix.of (fun i j => (Sum.elim v w) j (Sum.elim a (u ∘ b) i)) =
      Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i <;> cases j <;> simp [A,B,D,h]
  unfold minors
  rw [he,Matrix.det_fromBlocks_zero₂₁]
  rfl

theorem arith_complement (f : (I → F) →ₗ[F] (J → F)) (V : Submodule F (I → F)) :
    let K := V ⊓ LinearMap.ker f
    ∃ W : Submodule F (I → F), Disjoint K W ∧ K ⊔ W = V ∧
      W.map f = V.map f ∧ Set.InjOn f W := by
  intro K
  obtain ⟨Q,hQ⟩ := K.exists_isCompl
  have hd : Disjoint K (Q ⊓ V) := hQ.disjoint.mono_right inf_le_left
  have he : K ⊔ Q ⊓ V = V := by
    rw [← sup_inf_assoc_of_le Q (show K ≤ V from inf_le_left),hQ.sup_eq_top,top_inf_eq]
  have hz : K.map f = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mp hx.2
  refine ⟨Q ⊓ V,hd,he,?_,?_⟩
  · nth_rw 2 [← he]
    rw [Submodule.map_sup,hz,bot_sup_eq]
  · intro x hx y hy hxy
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hd
    · exact ⟨V.sub_mem hx.2 hy.2,LinearMap.mem_ker.mpr (by rw [map_sub,hxy,sub_self])⟩
    · exact (Q ⊓ V).sub_mem hx hy

variable [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem grassHeight_ker_add_image (u : J → I) (V : Submodule F (I → F)) :
    let f := LinearMap.funLeft F F u
    grassHeight (V ⊓ LinearMap.ker f) + grassHeight (V.map f) ≤ grassHeight V := by
  let f := LinearMap.funLeft F F u
  let K := V ⊓ LinearMap.ker f
  obtain ⟨W,hd,he,hm,hi⟩ := arith_complement f V
  let v := fun i => (finBasis F K i).val
  let w := fun j => (finBasis F W j).val
  have hv : Submodule.span F (range v) = K := basis_vectors_span _ _
  have hw : Submodule.span F (range w) = W := basis_vectors_span _ _
  have hvi : LinearIndependent F v := basis_vectors_independent _ _
  have hwi : LinearIndependent F w := basis_vectors_independent _ _
  have hmi : LinearIndependent F (f ∘ w) := hwi.map_injOn f (by rwa [hw])
  have hsi : LinearIndependent F (Sum.elim v w) := by
    apply linearIndependent_sum.mpr
    refine ⟨hvi,hwi,?_⟩
    change Disjoint (Submodule.span F (range v)) (Submodule.span F (range w))
    rwa [hv,hw]
  have hs : Submodule.span F (range (Sum.elim v w)) = V := by
    rw [Set.Sum.elim_range,Submodule.span_union,hv,hw,he]
  have hmw : Submodule.span F (range (f ∘ w)) = V.map f := by
    rw [Set.range_comp,← Submodule.map_span,hw,hm]
  have hz (i) (j) : v i (u j) = 0 := congrFun (LinearMap.mem_ker.mp
    (show v i ∈ LinearMap.ker f from (finBasis F K i).prop.2)) j
  change grassHeight K + grassHeight (V.map f) ≤ grassHeight V
  rw [← hv,← hmw,← hs,grassHeight_span_eq hvi,grassHeight_span_eq hmi,grassHeight_span_eq hsi,
    ← absHeight_segre (minors_nonzero hvi) (minors_nonzero hmi)]
  have h := absHeight_select (minors (Sum.elim v w))
    (fun p : (_ → I) × (_ → J) => Sum.elim p.1 (u ∘ p.2))
  rw [Function.comp_def] at h
  simp only [project_minor u v w hz] at h
  exact h

theorem grassHeight_projection (u : J → I) (V : Submodule F (I → F)) :
    grassHeight (V.map (LinearMap.funLeft F F u)) ≤ grassHeight V :=
  (le_add_of_nonneg_left (grassHeight_nonneg _)).trans (grassHeight_ker_add_image u V)
end
end Bogomolov
