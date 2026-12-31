import Bogomolov.Biforms
/-! Bihomogeneous coordinates on products of Veronese embeddings. -/
namespace Bogomolov
open MvPolynomial
noncomputable section
variable {I J F : Type*} [Field F] {d e : ℕ}

def biTensor (F : Type*) [Field F] (u : Fin d → I) (v : Fin e → J) :
    MvPolynomial (I ⊕ J) F :=
  (∏ a, X (.inl (u a))) * ∏ b, X (.inr (v b))

theorem biTensor_hom (F : Type*) [Field F] (u : Fin d → I) (v : Fin e → J) :
    (biTensor F u v).IsWeightedHomogeneous (biWeight I J) (d,e) := by
  have hx := IsWeightedHomogeneous.prod Finset.univ
    (fun a => X (.inl (u a)) : Fin d → MvPolynomial (I ⊕ J) F)
    (fun _ => (1,0)) (w := biWeight I J) (fun _ _ => isWeightedHomogeneous_X _ _ _)
  have hy := IsWeightedHomogeneous.prod Finset.univ
    (fun b => X (.inr (v b)) : Fin e → MvPolynomial (I ⊕ J) F)
    (fun _ => (0,1)) (w := biWeight I J) (fun _ _ => isWeightedHomogeneous_X _ _ _)
  have ha : (∑ _ : Fin d, ((1,0) : ℕ × ℕ)) + ∑ _ : Fin e, ((0,1) : ℕ × ℕ) = (d,e) := by
    ext <;> simp
  exact ha ▸ hx.mul hy

theorem eval_biTensor (x : I → F) (y : J → F) (u : Fin d → I) (v : Fin e → J) :
    eval (Sum.elim x y) (biTensor F u v) = veronese d x u * veronese e y v := by
  simp [biTensor,veronese]

variable [Fintype I] [Fintype J]

theorem biform_scale {G : MvPolynomial (I ⊕ J) F}
    (hG : G.IsWeightedHomogeneous (biWeight I J) (d,e))
    (a b : F) (x : I → F) (y : J → F) :
    eval (Sum.elim (a • x) (b • y)) G = a^d * b^e * eval (Sum.elim x y) G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨u,v,h⟩ := ordered_bimonomial (F := F) m (hG (mem_support_iff.mp hm))
  rw [h,h,veronese_scalar,veronese_scalar,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end
end Bogomolov

