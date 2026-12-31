import Bogomolov.VeroneseCharts
import Bogomolov.GeometricIndex
import Bogomolov.ArithBiDegree

/-! Bihomogeneous sections of bidegree (2d,2d) yield quadratic forms
on the Segre square of the degree d Veronese embedding. -/
namespace Bogomolov
open MvPolynomial
noncomputable section
variable {I J F A : Type*} [Field F] [Fintype I] [Fintype J]

theorem weight_blocks (m : I ⊕ J →₀ ℕ) :
    Finsupp.weight (biWeight I J) m = (∑ i, m (.inl i),∑ j, m (.inr j)) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sum_type]
  ext <;> simp [biWeight,Prod.fst_sum,Prod.snd_sum]

theorem ordered_multiset {n : ℕ} (a : I → ℕ) (ha : ∑ i, a i = n) :
    ∃ u : Fin n → I, ∀ x : I → F, ∏ i, x i ^ a i = veronese n x u := by
  let e : Fin n ≃ (Σ i, Fin (a i)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,ha])).symm
  refine ⟨fun k => (e k).1,fun x => ?_⟩
  have h := e.prod_comp (fun k => x k.1)
  rw [Fintype.prod_sigma] at h
  simpa [veronese] using h.symm

theorem ordered_bimonomial {n k : ℕ} (m : I ⊕ J →₀ ℕ)
    (hm : Finsupp.weight (biWeight I J) m = (n,k)) :
    ∃ (u : Fin n → I) (v : Fin k → J), ∀ (a : F) (x : I → F) (y : J → F),
      eval (Sum.elim x y) (monomial m a) = a * (veronese n x u * veronese k y v) := by
  rw [weight_blocks,Prod.mk.injEq] at hm
  obtain ⟨u,hu⟩ := ordered_multiset (F := F) (fun i => m (.inl i)) hm.1
  obtain ⟨v,hv⟩ := ordered_multiset (F := F) (fun i => m (.inr i)) hm.2
  refine ⟨u,v,fun a x y => ?_⟩
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,hu,hv]

omit [Fintype I] [Fintype J] in
theorem ordered_blocks {r d : ℕ} (u : Fin (r*d) → I) (v : Fin (r*d) → J) :
    ∃ w : Fin r → ((Fin d → I) × (Fin d → J)), ∀ x : I → F, ∀ y : J → F,
      veronese (r*d) x u * veronese (r*d) y v =
        veronese r (fun p : (Fin d → I) × (Fin d → J) =>
          veronese d x p.1 * veronese d y p.2) w := by
  let e : Fin r × Fin d ≃ Fin (r*d) := finProdFinEquiv
  refine ⟨fun k => (fun l => u (e (k,l)),fun l => v (e (k,l))),fun x y => ?_⟩
  unfold veronese
  rw [← e.prod_comp (fun k => x (u k)), ← e.prod_comp (fun k => y (v k)),
    Fintype.prod_prod_type,Fintype.prod_prod_type, Finset.prod_mul_distrib]


/-- Group the ordered factors of a bihomogeneous monomial into blocks of
size d. The resulting form is evaluated on the full tensor coordinates. -/
theorem biform_to_blocks {r d : ℕ} {G : MvPolynomial (I ⊕ J) F}
    (hG : G.IsWeightedHomogeneous (biWeight I J) (r*d,r*d)) :
    ∃ H : MvPolynomial ((Fin d → I) × (Fin d → J)) F, H.IsHomogeneous r ∧
      ∀ (x : I → F) (y : J → F), eval (Sum.elim x y) G =
        eval (fun p => veronese d x p.1 * veronese d y p.2) H := by
  classical
  have aux (m : G.support) :
      ∃ H : MvPolynomial ((Fin d → I) × (Fin d → J)) F, H.IsHomogeneous r ∧
        ∀ (x : I → F) (y : J → F), eval (Sum.elim x y) (monomial m.val (G.coeff m.val)) =
          eval (fun p => veronese d x p.1 * veronese d y p.2) H := by
    obtain ⟨u,v,h⟩ := ordered_bimonomial (F := F) m.val (hG (mem_support_iff.mp m.prop))
    obtain ⟨w,hw⟩ := ordered_blocks (F := F) u v
    refine ⟨C (G.coeff m.val) * tensorForm w, (tensorForm_hom _).C_mul _,fun x y => ?_⟩
    rw [h,hw,map_mul,eval_C,eval_tensorForm]
  choose H hH hh using aux
  refine ⟨∑ m, H m, IsHomogeneous.sum _ _ r (fun m _ => hH m),fun x y => ?_⟩
  conv_lhs => rw [G.as_sum]
  rw [map_sum,map_sum,← Finset.sum_attach]
  exact Finset.sum_congr rfl fun m _ => hh m x y

variable [AddCommGroup A] {P : A → I → F}

def modelOfBiforms {d : ℕ} (hd : 0 < d)
    (hn : ∀ x, P x ≠ 0) (hc : projectivelyClosed P)
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)
    (hi : @IsIrreducible A (zariski P) Set.univ)
    (G : ((Fin d → I) × (Fin d → I)) → MvPolynomial (I ⊕ I) F)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (biWeight I I) (2*d,2*d))
    (he : ∀ x y, ∃ c : F, c ≠ 0 ∧ (fun i => eval (Sum.elim (P x) (P y)) (G i)) =
      c • segre (veronese d ∘ P) (x+y) (x-y)) : PolarizedModel (veronese d ∘ P) := by
  let f := fun i => Classical.choose (biform_to_blocks (r := 2) (d := d) (hG i))
  have hf (i) := Classical.choose_spec (biform_to_blocks (r := 2) (d := d) (hG i))
  refine ⟨⟨fun x => veronese_ne d (hn x),closed_veronese hd hc,f,fun i => (hf i).1,?_⟩,
    separates_veronese hd hn hs,?_⟩
  · intro x y
    obtain ⟨c,hc',he'⟩ := he x y
    exact ⟨c,hc',(funext fun i => ((hf i).2 (P x) (P y)).symm).trans he'⟩
  · rw [topology_veronese hd hn]
    exact hi

end
end Bogomolov

