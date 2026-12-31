import Bogomolov.MetricFamily

/-! Regularity of the finite tensor presentation and recovery of
the original coordinates from an identity factor. -/

open Set Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F ι : Type*} [Field F] {P : A → I → F} {Q : A → J → F}

theorem metricTensorSeries_prod {d : ι → ℕ} {f : ι → A → F}
    (h : ∀ i, f i ∈ (linearSeries P)^(d i)) (s : Finset ι) :
    (∏ i ∈ s, f i) ∈ (linearSeries P)^(∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.prod_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
    exact Submodule.mul_mem_mul (h i) ih

variable [Fintype ι] [AddCommGroup A] (u : ι → AddMonoid.End A)

theorem metricFamily_regular {d : ι → ℕ}
    (h : ∀ i, RegularSeries P (P ∘ u i) (d i)) :
    RegularSeries P (metricFamily P u) (∑ i, d i) := by
  intro x
  choose c hc he using fun i => h i x
  refine ⟨fun a => ∏ i, c i a,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),fun w => ?_⟩
  have h' := metricTensorSeries_prod (d := d)
    (f := fun i => c i * (fun y => P (u i y) (w i))) (fun i => he i _) Finset.univ
  convert h' using 1
  funext y
  simp [metricFamily,Finset.prod_mul_distrib]

theorem metricFamily_algebraic [Fintype I] [CharZero F] [IsAlgClosed F]
    (H : KummerPresentation P) (v : ι → GeoAlgebraicEnd P) :
    ∃ d, RegularSeries P (metricFamily P (fun i => (v i).toAddMonoidHom)) d := by
  choose d hd using fun i => metricEnd_regular H (v i)
  exact ⟨_,metricFamily_regular _ (d := d) hd⟩

variable [DecidableEq ι] (i : ι) (hi : u i = 1)

include hi in
theorem metricFamily_row (P : A → I → F) (w : ι → I) (x : A) :
    metricFamily P u x ∘ Function.update w i =
      (∏ j ∈ Finset.univ.erase i, P (u j x) (w j)) • P x := by
  funext k
  rw [Function.comp_apply,metricFamily,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Function.update_self,hi,show (1 : AddMonoid.End A) x = x from rfl,Pi.smul_apply,smul_eq_mul]
  apply congrArg (· * P x k)
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

omit [DecidableEq ι] in
theorem metricFamily_inverse (hp : ∀ x, P x ≠ 0) (h : ∃ i, u i = 1) :
    RegularSeries (metricFamily P u) P 1 := by
  classical
  obtain ⟨i,hi⟩ := h
  intro x
  choose w hw using fun j => Function.ne_iff.mp (hp (u j x))
  refine ⟨fun a => ∏ j ∈ Finset.univ.erase i, P (u j a) (w j),
    Finset.prod_ne_zero_iff.mpr (fun _ _ => hw _),fun k => ?_⟩
  rw [pow_one]
  convert coordinate_section (metricFamily P u) (Function.update w i k) using 1
  exact funext fun y => (congrFun (metricFamily_row u i hi P w y) k).symm

variable [Fintype I] {d : ℕ}
    (hR : RegularSeries P (metricFamily P u) d) (h₀ : ∃ i, u i = 1)

include hR h₀ in
omit [DecidableEq ι] in
theorem metricFamily_closed (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0) :
    projectivelyClosed (metricFamily P u) := by
  classical
  intro z hz he
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hz
  let ρ : I → (ι → I) := Function.update w i
  let v := z ∘ ρ
  have hv : v ≠ 0 := by
    refine Function.ne_iff.mpr ⟨w i,?_⟩
    change z (Function.update w i (w i)) ≠ 0
    rw [Function.update_eq_self]
    exact hw
  let a := fun x => ∏ j ∈ Finset.univ.erase i, P (u j x) (w j)
  have hρ (x) : metricFamily P u x ∘ ρ = a x • P x := metricFamily_row u i hi P w x
  obtain ⟨x,b,hb,hx⟩ := hc v hv (by
    rintro f ⟨⟨n,hd⟩,hf⟩
    have h' := he (rename ρ f) ⟨⟨n,hd.rename_isHomogeneous⟩,fun y => by
      rw [eval_rename,hρ,hd.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h'
    exact h')
  obtain ⟨p,c,hp,hc',hpc⟩ := metricSeries_chart hR x
  let Q := metricFamily P u
  have heq (k l : ι → I) : z k * Q x l = z l * Q x k := by
    let f := X k * rename ρ (p l) - X l * rename ρ (p k)
    have hd : f.IsHomogeneous (1+d) := ((isHomogeneous_X F _).mul
      (hp l).rename_isHomogeneous).sub ((isHomogeneous_X F _).mul (hp k).rename_isHomogeneous)
    have h' := he f ⟨⟨_,hd⟩,fun y => by
      simp only [f,map_sub,map_mul,eval_X,eval_rename,hρ,(hp k).eval_smul,(hp l).eval_smul,hpc]
      ring⟩
    simp only [f,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero] at h'
    change z k * eval v (p l) = z l * eval v (p k) at h'
    have hq (m) : eval v (p m) = (b^d*c x) * Q x m := by
      rw [hx,(hp m).eval_smul,hpc,mul_assoc]
    rw [hq,hq,mul_left_comm,mul_left_comm (z l)] at h'
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hb) hc') h'
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (metricFamily_nonzero hn u x)
  have hw' : Q x w ≠ 0 := right_ne_zero_of_mul ((heq k w).trans_ne (mul_ne_zero hw hk))
  refine ⟨x,z w / Q x w,div_ne_zero hw hw',funext fun l => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hw']
  exact heq l w

include hR h₀ in
theorem metricFamily_topology (hp : ∀ x, P x ≠ 0) :
    zariski (metricFamily P u) = zariski P :=
  TopologicalSpace.ext (funext fun S => propext
    ⟨continuous_def.mp hR.continuous S,
      continuous_def.mp (metricFamily_inverse u hp h₀).continuous S⟩)

end
end Bogomolov
