import Bogomolov.AdditionGeometry

/-! The Veronese map in ordered tensor coordinates preserves closedness,
separation and the topology. The equations used to recover a preimage
are valid over an arbitrary field, without taking roots. -/
namespace Bogomolov
open MvPolynomial
noncomputable section
variable {I A F : Type*} [Field F] {P : A → I → F}

def tensorForm {n : ℕ} (u : Fin n → I) : MvPolynomial I F := ∏ k, X (u k)

theorem tensorForm_hom {n : ℕ} (u : Fin n → I) :
    (tensorForm u : MvPolynomial I F).IsHomogeneous n := by
  simpa [tensorForm] using IsHomogeneous.prod Finset.univ (fun k => X (u k)) (fun _ => 1)
    (fun k _ => isHomogeneous_X F (u k))

theorem eval_tensorForm {n : ℕ} (v : I → F) (u : Fin n → I) :
    eval v (tensorForm u) = veronese n v u := by
  simp [tensorForm,veronese]

def vChart (n : ℕ) (i j : I) : Fin (n+1) → I := Fin.cons j (fun _ => i)

theorem vChart_eval (n : ℕ) (v : I → F) (i : I) :
    veronese (n+1) v ∘ vChart n i = v i ^ n • v := by
  funext j
  simp [veronese,vChart,Fin.prod_univ_succ,mul_comm]

theorem veronese_const (n : ℕ) (v : I → F) (i : I) :
    veronese n v (fun _ => i) = v i ^ n := by
  simp [veronese]

theorem veronese_scalar (n : ℕ) (v : I → F) (c : F) :
    veronese n (c • v) = c ^ n • veronese n v := by
  funext u
  simp [veronese,Finset.prod_mul_distrib]

theorem veronese_preimage {n : ℕ} (h : projectivelyClosed P) :
    projectivelyClosed (veronese (n+1) ∘ P) := by
  intro z hz hf
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hz
  change z u ≠ 0 at hu
  have hd : (∏ k, z (fun _ => u k)) = z u ^ (n+1) := by
    let w : Fin (n+1) → Fin (n+1) → I := fun k _ => u k
    have hh := hf (tensorForm w - X u ^ (n+1))
      ⟨⟨_, (tensorForm_hom _).sub (isHomogeneous_X_pow _ _)⟩, by
        intro x
        rw [map_sub,eval_tensorForm,map_pow,eval_X,Function.comp_apply,sub_eq_zero]
        change (∏ k, veronese (n+1) (P x) (fun _ => u k)) = (∏ k, P x (u k)) ^ (n+1)
        simp only [veronese_const,Finset.prod_pow]⟩
    rw [map_sub,eval_tensorForm,map_pow,eval_X,sub_eq_zero] at hh
    exact hh
  let i := u 0
  have hi : z (fun _ => i) ≠ 0 := (Finset.prod_ne_zero_iff.mp
    (hd ▸ pow_ne_zero (n+1) hu : (∏ k, z (fun _ => u k)) ≠ 0)) 0 (Finset.mem_univ _)
  have hw : z ∘ vChart n i ≠ 0 := by
    have he : vChart n i i = fun _ => i := by
      funext k
      cases k using Fin.cases <;> simp [vChart]
    exact Function.ne_iff.mpr ⟨i,by rw [Function.comp_apply,he];exact hi⟩
  obtain ⟨x,c,hc,hx⟩ := h _ hw (by
    rintro f ⟨⟨d,hd⟩,hv⟩
    have hr := hf (rename (vChart n i) f) ⟨⟨d,hd.rename_isHomogeneous⟩, by
      intro y
      rw [eval_rename,Function.comp_apply,vChart_eval,hd.eval_smul,hv,mul_zero]⟩
    rwa [eval_rename] at hr)
  let a : Fin (n+1) → I := fun _ => i
  refine ⟨x,c^(n+1) / z a ^ n, div_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hi),?_⟩
  funext t
  have he := hf (X t * X a ^ n - tensorForm (vChart n i ∘ t))
    ⟨⟨n+1, by rw [mul_comm]; exact ((isHomogeneous_X_pow _ _).mul
      (isHomogeneous_X _ _)).sub (tensorForm_hom _)⟩, by
      intro y
      rw [map_sub,map_mul,eval_X,map_pow,eval_X,eval_tensorForm,Function.comp_apply]
      change veronese (n+1) (P y) t * veronese (n+1) (P y) (fun _ => i) ^ n -
        veronese (n+1) (veronese (n+1) (P y) ∘ vChart n i) t = 0
      rw [veronese_const,vChart_eval,veronese_scalar,Pi.smul_apply,smul_eq_mul,
        ← pow_mul,← pow_mul,mul_comm n,mul_comm,sub_self]⟩
  rw [map_sub,map_mul,eval_X,map_pow,eval_X,eval_tensorForm,sub_eq_zero] at he
  change z t * z a ^ n = veronese (n+1) (z ∘ vChart n i) t at he
  rw [hx,veronese_scalar,Pi.smul_apply,smul_eq_mul] at he
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hi)]
  exact he


theorem closed_veronese {n : ℕ} (hn : 0 < n) (h : projectivelyClosed P) :
    projectivelyClosed (veronese n ∘ P) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact veronese_preimage h

theorem topology_veronese {n : ℕ} (hn : 0 < n) (hP : ∀ x, P x ≠ 0) :
    zariski (veronese n ∘ P) = zariski P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    apply chart_continuous
    intro x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hP x)
    refine ⟨1,fun j => X (vChart k i j),fun y => P y i ^ k,fun _ => isHomogeneous_X _ _,
      pow_ne_zero _ hi,fun y => ?_⟩
    simp only [eval_X,Function.comp_apply,id_eq]
    exact vChart_eval _ _ _
  · apply continuous_id_iff_le.mp
    apply regular_continuous (fun u => tensorForm u) tensorForm_hom
    exact fun x => ⟨1,one_ne_zero,by rw [one_smul]; exact funext (eval_tensorForm (P x))⟩

theorem separates_veronese {n : ℕ} (hn : 0 < n) (hP : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)
    (x y : A) (c : F) (hc : c ≠ 0) (he : veronese n (P x) = c • veronese n (P y)) : x = y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hP x)
  have h := congrFun he (fun _ => i)
  rw [veronese_const,Pi.smul_apply,veronese_const,smul_eq_mul] at h
  have hj : P y i ≠ 0 := by
    intro h0
    rw [h0,zero_pow (Nat.succ_ne_zero k),mul_zero] at h
    exact pow_ne_zero _ hi h
  refine hs x y (c * P y i ^ k / P x i ^ k)
    (div_ne_zero (mul_ne_zero hc (pow_ne_zero _ hj)) (pow_ne_zero _ hi)) ?_
  funext j
  have hv := congrFun (vChart_eval k (P x) i) j
  have hw := congrFun (vChart_eval k (P y) i) j
  rw [he,Function.comp_apply,Pi.smul_apply] at hv
  rw [Function.comp_apply] at hw
  rw [hw,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hv
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hi),
    mul_comm,← hv,mul_assoc]

end
end Bogomolov
