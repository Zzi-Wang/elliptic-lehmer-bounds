import Bogomolov.ArithFamilyVolume

/-! Sparse projected systems, with a uniform cost. The common
factor in projective coordinates may vary from point to point. -/
namespace Bogomolov
open Set Filter Topology Real
open scoped Pointwise
noncomputable section

variable {Y I J K F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]
    [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : Y → I → F} {Q : Y → J → F} {R : Y → K → F} {S : Set Y} {C D : ℝ}

def BoundedProjection (P : Y → I → F) (Q : Y → J → F) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (a : I × Fin n → F) (u : I → Fin n → J) (P' : Y → I → F),
    equalProjective P' P ∧ ProjectiveExpansion P' Q a u ∧ absHeight a + log n ≤ C

omit [Fintype J] in
theorem boundedProjection_of_expansion {a : I × K → F} {u : I → K → J}
    {P' : Y → I → F} (he : equalProjective P' P) (h : ProjectiveExpansion P' Q a u)
    (hc : absHeight a + log (Fintype.card K) ≤ C) :
    BoundedProjection P Q C := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K,a ∘ Equiv.prodCongr (Equiv.refl I) e,fun i t => u i (e t),
    P',he,?_,?_⟩
  · intro x i
    rw [h x i]
    exact (e.sum_comp (fun t => a (i,t) * Q x (u i t))).symm
  · rw [absHeight_reindex]
    exact hc

omit [Fintype J] in
theorem BoundedProjection.select (h : sectionSet P ⊆ sectionSet Q) :
    BoundedProjection P Q 0 := by
  obtain ⟨u,hu⟩ := sectionSet_select h
  refine ⟨1,1,fun i _ => u i,P,fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩,?_,?_⟩
  · intro x i
    simp [hu]
  · rw [arith_unit_height,Nat.cast_one,log_one,zero_add]

omit [Fintype J] in
theorem BoundedProjection.nonneg (h : BoundedProjection P Q C) : 0 ≤ C := by
  obtain ⟨n,a,_,_,_,_,hc⟩ := h
  exact (add_nonneg (absHeight_nonneg _) (log_natCast_nonneg _)).trans hc

omit [Fintype J] in
theorem BoundedProjection.regular (h : BoundedProjection P Q C) : RegularSeries Q P 1 := by
  obtain ⟨n,a,u,P',he,h',_⟩ := h
  intro x
  choose c hc hq using he
  refine ⟨c,hc x,fun i => ?_⟩
  have he' : c * (fun y => P y i) = fun y => P' y i :=
    funext fun y => (congrFun (hq y) i).symm
  rw [he',pow_one]
  exact h'.series_le (coordinate_section _ _)

omit [Fintype J] in
theorem BoundedProjection.diagonal (h : BoundedProjection P Q C) (R : Y → K → F) :
    BoundedProjection (diagonalSeries P R) (diagonalSeries Q R) C := by
  obtain ⟨n,a,u,P',he,h',hc⟩ := h
  let v := fun z : (I × K) × Fin n => (z.1.1,z.2)
  refine ⟨n,a ∘ v,fun i t => (u i.1 t,i.2),diagonalSeries P' R,?_,?_,?_⟩
  · intro y
    obtain ⟨c,hn,hc⟩ := he y
    refine ⟨c,hn,?_⟩
    funext i
    simp [diagonalSeries,outerVector,hc,mul_assoc]
  · intro y i
    unfold diagonalSeries outerVector
    rw [h' y,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · exact (add_le_add (absHeight_select _ _) le_rfl).trans hc

theorem arith_absHeight_zero (I F : Type*) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Fintype I] : absHeight (0 : I → F) = 0 := by
  have h := absHeight_pow (0 : I → F) 2
  rw [sq,zero_mul,Nat.cast_ofNat] at h
  linarith

omit [Fintype K] in
theorem BoundedProjection.trans (h : BoundedProjection P Q C)
    (h' : BoundedProjection Q R D) : BoundedProjection P R (C+D) := by
  obtain ⟨n,a,u,P',he,hp,hc⟩ := h
  obtain ⟨m,b,v,Q',he',hq,hd⟩ := h'
  choose c hne he₁ using he'
  let w := fun z : I × (Fin n × Fin m) => ((z.1,z.2.1),(u z.1 z.2.1,z.2.2))
  let p := fun y => c y • P' y
  have he₂ : equalProjective p P := by
    intro y
    obtain ⟨d,hd,hy⟩ := he y
    exact ⟨c y*d,mul_ne_zero (hne y) hd,by rw [← smul_smul,← hy]⟩
  apply boundedProjection_of_expansion (a := outerVector a b ∘ w)
    (u := fun i z => v (u i z.1) z.2) he₂
  · intro y i
    rw [Fintype.sum_prod_type]
    unfold p
    rw [Pi.smul_apply,smul_eq_mul,hp y i,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_left_comm,show c y * Q y (u i t) = Q' y (u i t) from
      (congrFun (he₁ y) _).symm,hq y,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
  · have h₀ : absHeight (outerVector a b) ≤ absHeight a + absHeight b := by
      by_cases ha : a = 0
      · rw [ha,show outerVector 0 b = 0 from by ext;simp [outerVector],
          arith_absHeight_zero,arith_absHeight_zero,zero_add]
        exact absHeight_nonneg _
      by_cases hb : b = 0
      · rw [hb,show outerVector a 0 = 0 from by ext;simp [outerVector],
          arith_absHeight_zero,arith_absHeight_zero,add_zero]
        exact absHeight_nonneg _
      exact (outer_height ha hb).le
    have h₁ : log (Fintype.card (Fin n × Fin m)) ≤ log n + log m := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
      by_cases hn : n = 0
      · simp [hn,log_natCast_nonneg]
      by_cases hm : m = 0
      · simp [hm,log_natCast_nonneg]
      rw [log_mul (by positivity) (by positivity)]
    have h₂ := (absHeight_select (outerVector a b) w).trans h₀
    linarith

theorem BoundedProjection.transfer {Z : Type*} {P' : Y → K → F} {Q' : Y → Z → F}
    (h : BoundedProjection P Q C) (hp : sectionSet P' = sectionSet P)
    (hq : sectionSet Q = sectionSet Q') : BoundedProjection P' Q' C := by
  have ht := ((BoundedProjection.select hp.le).trans h).trans (BoundedProjection.select hq.le)
  rwa [zero_add,add_zero] at ht

end
end Bogomolov
