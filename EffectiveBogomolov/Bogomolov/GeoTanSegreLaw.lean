import Bogomolov.GeoTanBaseDegree

/-! Quadratic addition laws and separation on the Segre square.
In particular algebraic subgroups of a product will themselves be
projective models in precisely the same coordinate conventions. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I F A : Type*} [Field F] [Fintype I] {P : A → I → F}

theorem geo_segre_forms {n : ℕ} {f g : MvPolynomial (I × I) F}
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) :
    ∃ p : MvPolynomial ((I × I) × (I × I)) F, p.IsHomogeneous n ∧
      ∀ x y : I × I → F, eval (fun k => x (k.1.1,k.2.1) * y (k.1.2,k.2.2)) p =
        eval x f * eval y g := by
  classical
  obtain ⟨u,hu⟩ := homogeneous_tensor hf
  obtain ⟨v,hv⟩ := homogeneous_tensor hg
  let w := fun (a b : Fin n → I × I) (i : Fin n) =>
    (((a i).1,(b i).1),((a i).2,(b i).2))
  refine ⟨∑ a, ∑ b, C (u a * v b) * ∏ i, X (w a b i),?_,fun x y => ?_⟩
  · apply IsHomogeneous.sum
    intro a _
    apply IsHomogeneous.sum
    intro b _
    apply IsHomogeneous.C_mul
    have h := IsHomogeneous.prod Finset.univ (fun i => X (w a b i)) (fun _ => 1)
      (fun _ _ => isHomogeneous_X F _)
    simpa using h
  · rw [hu,hv,Finset.sum_mul]
    simp only [map_sum,map_mul,eval_C,map_prod,eval_X,Finset.mul_sum,Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [w,Prod.mk.eta]
    ring

variable [AddCommGroup A] (D : PolarizedModel P)

omit [Fintype I] [AddCommGroup A] in
theorem geo_segre_nonzero (hn : ∀ x, P x ≠ 0) (x : A × A) : segreSquare P x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x.1)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn x.2)
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

include D in
omit [Fintype I] in
theorem geo_segre_separates (x y : A × A) (c : F) (hc : c ≠ 0)
    (h : segreSquare P x = c • segreSquare P y) : x = y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.nonzero x.1)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (D.nonzero x.2)
  change P x.1 i ≠ 0 at hi
  change P x.2 j ≠ 0 at hj
  have he (k l) : P x.1 k * P x.2 l = c * (P y.1 k * P y.2 l) := congrFun h (k,l)
  have hm := (mul_ne_zero_iff.mp (right_ne_zero_of_mul
    (show c * (P y.1 i * P y.2 j) ≠ 0 from (he i j) ▸ mul_ne_zero hi hj)))
  apply Prod.ext
  · refine D.separates _ _ (c*P y.2 j / P x.2 j) (div_ne_zero (mul_ne_zero hc hm.2) hj) ?_
    funext k
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj,he]
    ring
  · refine D.separates _ _ (c*P y.1 i / P x.1 i) (div_ne_zero (mul_ne_zero hc hm.1) hi) ?_
    funext l
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm (P x.2 l),he]
    ring

def geoSegreModel : PolarizedModel (segreSquare P) := by
  choose p hp he using fun (i : (I × I) × (I × I)) =>
    geo_segre_forms (D.quadratic (i.1.1,i.2.1)) (D.quadratic (i.1.2,i.2.2))
  refine ⟨⟨geo_segre_nonzero D.nonzero,closed_segre D.closed D.closed,p,hp,?_⟩,
    geo_segre_separates D,?_⟩
  · intro x y
    obtain ⟨a,ha,ha'⟩ := D.image x.1 y.1
    obtain ⟨b,hb,hb'⟩ := D.image x.2 y.2
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    funext i
    have h : segre (segreSquare P) x y = fun k =>
        segre P x.1 y.1 (k.1.1,k.2.1) * segre P x.2 y.2 (k.1.2,k.2.2) := by
      funext k
      simp only [segreSquare,segre]
      ring
    rw [h,he,congrFun ha' (i.1.1,i.2.1),congrFun hb' (i.1.2,i.2.2)]
    simp only [Pi.smul_apply,smul_eq_mul,segreSquare,segre,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub]
    ring
  · let _ := zariski P
    let _ := zariski (segreSquare P)
    have hh := irreducible_image₂ Prod.mk (segre_slice_first P) (segre_slice_second P)
      D.integral D.integral
    rw [show image2 Prod.mk (univ : Set A) univ = univ from
      eq_univ_of_forall fun x => ⟨x.1,trivial,x.2,trivial,rfl⟩] at hh
    exact hh

end
end Bogomolov