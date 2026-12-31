import Bogomolov.AbsoluteHeight
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Fintype.Perm

/-! Absolute logarithmic height of a finite dimensional subspace.
The permutation expansion costs log(h!) and includes no field degree. -/
namespace Bogomolov
open Module Equiv Matrix
noncomputable section

variable {I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem absHeight_select [Finite I] [Finite J] (x : I → F) (u : J → I) :
    absHeight (x ∘ u) ≤ absHeight x := by
  have h := absHeight_coe (fieldOfCoords x) (coords x ∘ u)
  change absHeight (x ∘ u) = _ at h
  rw [h]
  exact div_le_div_of_nonneg_right (Height.logHeight_comp_le u (coords x)) (by positivity)

theorem absHeight_outer [Finite I] [Fintype J] (v : J → I → F) (hn : ∀ j, v j ≠ 0) :
    absHeight (fun u : J → I => ∏ j, v j (u j)) = ∑ j, absHeight (v j) := by
  let z := Function.uncurry v
  let K := fieldOfCoords z
  let a : J → I → K := fun j i => coords z (j,i)
  have ha (j : J) : a j ≠ 0 := by
    intro h
    exact hn j (congrArg (fun f : I → K => fun i => (f i : F)) h)
  have eq : (fun u : J → I => ∏ j, v j (u j)) =
      (fun u : J → I => ((∏ j, a j (u j) : K) : F)) := by
    funext u
    simp [a,K,coords,z]
  have he (j : J) : absHeight (v j) = normalizedHeight (a j) := absHeight_coe K (a j)
  rw [eq,absHeight_coe]
  simp_rw [he,normalizedHeight]
  rw [Height.logHeight_fun_prod_eq ha, Finset.sum_div]

variable [Fintype J] [DecidableEq J]

def minors (v : J → I → F) (u : J → I) := (Matrix.of (fun i j => v j (u i))).det

theorem absHeight_sign :
    absHeight (fun σ : Perm J => ((Perm.sign σ : ℤ) : F)) = 0 := by
  let s := fun σ : Perm J => ((Perm.sign σ : ℤ) : F)
  have he : s^3 = s := by
    funext σ
    rw [Pi.pow_apply]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> norm_num [s,h]
  have h := absHeight_pow s 3
  rw [he] at h
  norm_num at h
  change absHeight s = 0
  linarith

theorem minors_height_le [Finite I] (v : J → I → F) (hn : ∀ j, v j ≠ 0) :
    absHeight (minors v) ≤ Real.log (Fintype.card J).factorial + ∑ j, absHeight (v j) := by
  let A (q : (J → I) × Perm J) := ∏ j, v j (q.1 (q.2 j))
  let s := fun σ : Perm J => ((Perm.sign σ : ℤ) : F)
  have he : minors v = fun u => ∑ σ : Perm J, A (u,σ) * s σ := by
    funext u
    rw [minors, Matrix.det_apply']
    exact Finset.sum_congr rfl fun _ _ => mul_comm .. 
  have ha : absHeight A ≤ ∑ j, absHeight (v j) := by
    rw [← absHeight_outer v hn]
    exact absHeight_select (fun u : J → I => ∏ j, v j (u j))
      (fun q : (J → I) × Perm J => q.1 ∘ q.2)
  rw [he]
  apply (absHeight_linear A s).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,show absHeight s = 0 from absHeight_sign,
    add_zero]
  exact add_le_add le_rfl ha

variable (W : Submodule F (I → F))

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem minors_change (b c : Basis J F W) :
    minors (fun j => (c j).val) =
      (b.toMatrix c).det • minors (fun j => (b j).val) := by
  funext u
  have hm : Matrix.of (fun i j => (c j).val (u i)) =
      Matrix.of (fun i j => (b j).val (u i)) * b.toMatrix c := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply,Basis.toMatrix_apply]
    have h := congrArg (fun w : W => w.val (u i)) (b.sum_repr (c j))
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  rw [minors,hm,Matrix.det_mul,mul_comm]
  rfl

theorem minors_change_height [Finite I] (b c : Basis J F W) :
    absHeight (minors (fun j => (c j).val)) = absHeight (minors (fun j => (b j).val)) := by
  have h : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self, Matrix.det_one]
  rw [minors_change W b c,absHeight_smul _ (left_ne_zero_of_mul_eq_one h)]

variable [Fintype I]

def grassHeight :=
  absHeight (minors (fun j => (Module.finBasis F W j).val))

theorem grassHeight_nonneg : 0 ≤ grassHeight W := absHeight_nonneg _

theorem grassHeight_eq (b : Basis (Fin (finrank F W)) F W) :
    grassHeight W = absHeight (minors (fun j => (b j).val)) :=
  minors_change_height W b (finBasis F W)


omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem basis_from_span {X : Type*} (v : X → I → F) (h : Submodule.span F (Set.range v) = W) :
    ∃ b : Basis (Fin (finrank F W)) F W, ∀ i, ∃ x, (b i).val = v x := by
  classical
  obtain ⟨J,a,_,ha,hind⟩ := exists_linearIndependent' F v
  rw [h] at ha
  clear h
  subst W
  have : Finite J := hind.finite
  let _ := Fintype.ofFinite J
  let c := Basis.span hind
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm
  refine ⟨c.reindex e,fun i => ⟨a (e.symm i), ?_⟩⟩
  rw [Basis.reindex_apply]
  exact Basis.coe_span_apply hind _

theorem grassHeight_bound {X : Type*} (v : X → I → F) (hv : ∀ x, v x ≠ 0)
    (h : Submodule.span F (Set.range v) = W) {C : ℝ} (hc : ∀ x, absHeight (v x) ≤ C) :
    grassHeight W ≤ Real.log (finrank F W).factorial + finrank F W * C := by
  obtain ⟨b,hb⟩ := basis_from_span W v h
  choose x hx using hb
  rw [grassHeight_eq W b]
  apply (minors_height_le _ (fun i => by rw [hx]; exact hv _)).trans
  simp only [Fintype.card_fin]
  apply add_le_add le_rfl
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => hc (x i))
  simpa only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h'

end
end Bogomolov
