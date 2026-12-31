import Bogomolov.ArithProjection
import Bogomolov.ArithSectionSlope

/-! A sparse linear projection in Plücker coordinates. The loss is
charged only for projected rows, with no factorial in their count. -/
namespace Bogomolov
open Matrix Module Set Finset
noncomputable section

variable {I J F T K L : Type*} [Field F] [Fintype T]

def sparseProjection (a : T → F) (u : J → T → I) : (I → F) →ₗ[F] (J → F) where
  toFun v j := ∑ t, a t * v (u j t)
  map_add' v w := by ext j;simp [mul_add,sum_add_distrib]
  map_smul' c v := by ext j;simp [mul_left_comm,Finset.mul_sum]

theorem sparseProjection_apply (a : T → F) (u : J → T → I) (v : I → F) (j : J) :
    sparseProjection a u v j = ∑ t, a t * v (u j t) := rfl

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

theorem sparseProjection_det (a : T → F) (u : J → T → I)
    (Z : K ⊕ L → I → F) (b : K → I) (c : L → J) :
    (Matrix.of fun i j : K ⊕ L => Sum.elim (fun k => Z j (b k))
      (fun l => sparseProjection a u (Z j) (c l)) i).det =
      ∑ p : L → T, (∏ l, a (p l)) *
        minors Z (Sum.elim b (fun l => u (c l) (p l))) := by
  unfold minors
  have h (A : Matrix (K ⊕ L) (K ⊕ L) F) : A.det =
      ∑ σ : Equiv.Perm (K ⊕ L), (Equiv.Perm.sign σ:ℤ) * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose,Matrix.det_apply'];rfl
  simp_rw [h]
  simp only [Matrix.of_apply,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,sparseProjection_apply]
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem sparseProjection_minor (a : T → F) (u : J → T → I)
    (v : K → I → F) (w : L → I → F) (h : ∀ k, sparseProjection a u (v k) = 0)
    (b : K → I) (c : L → J) :
    minors v b * minors (sparseProjection a u ∘ w) c =
      ∑ p : L → T, (∏ l, a (p l)) *
        minors (Sum.elim v w) (Sum.elim b (fun l => u (c l) (p l))) := by
  rw [← sparseProjection_det]
  let A := Matrix.of fun i j => v j (b i)
  let B := Matrix.of fun i j => w j (b i)
  let D := Matrix.of fun i j => sparseProjection a u (w j) (c i)
  have he : (Matrix.of fun i j : K ⊕ L => Sum.elim (fun k => Sum.elim v w j (b k))
      (fun l => sparseProjection a u (Sum.elim v w j) (c l)) i) =
      Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i <;> cases j <;> simp [A,B,D,h]
  rw [he,Matrix.det_fromBlocks_zero₂₁]
  rfl

variable [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem sparseProjection_minors_height {a : T → F} (ha : a ≠ 0) (u : J → T → I)
    {v : K → I → F} {w : L → I → F} (h : ∀ k, sparseProjection a u (v k) = 0)
    (hv : LinearIndependent F v) (hw : LinearIndependent F (sparseProjection a u ∘ w))
    (hs : LinearIndependent F (Sum.elim v w)) :
    absHeight (minors v) + absHeight (minors (sparseProjection a u ∘ w)) ≤
      absHeight (minors (Sum.elim v w)) +
        (Fintype.card L:ℝ) * (absHeight a + Real.log (Fintype.card T)) := by
  let α := fun p : L → T => ∏ l, a (p l)
  have h₀ : α ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨fun _ => i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hi)⟩
  let f (z : (K → I) × (L → J)) (p : L → T) :=
    (p,Sum.elim z.1 (fun l => u (z.2 l) (p l)))
  have ht := arith_height_sum (outerVector α (minors (Sum.elim v w))) f
  have he : (fun z => ∑ p, outerVector α (minors (Sum.elim v w)) (f z p)) =
      outerVector (minors v) (minors (sparseProjection a u ∘ w)) :=
    funext fun z => (sparseProjection_minor a u v w h z.1 z.2).symm
  rw [he,outer_height (minors_nonzero hv) (minors_nonzero hw),
    outer_height h₀ (minors_nonzero hs),Fintype.card_fun,Nat.cast_pow,Real.log_pow] at ht
  unfold α at ht
  rw [absHeight_outer (fun _ : L => a) (fun _ => ha),sum_const,card_univ,nsmul_eq_mul] at ht
  linarith

theorem sparseProjection_height {a : T → F} (ha : a ≠ 0) (u : J → T → I)
    (V : Submodule F (I → F)) :
    let f := sparseProjection a u
    grassHeight (V ⊓ LinearMap.ker f) + grassHeight (V.map f) ≤
      grassHeight V + finrank F (V.map f) * (absHeight a + Real.log (Fintype.card T)) := by
  let f := sparseProjection a u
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
  have hz (i) : f (v i) = 0 := LinearMap.mem_ker.mp (finBasis F K i).prop.2
  change grassHeight K + grassHeight (V.map f) ≤ grassHeight V +
    finrank F (V.map f) * _
  rw [← hv,← hmw,← hs,grassHeight_span_eq hvi,grassHeight_span_eq hmi,grassHeight_span_eq hsi,
    finrank_eq_card_basis (Basis.span hmi)]
  exact sparseProjection_minors_height ha u hz hvi hmi hsi

end
end Bogomolov
