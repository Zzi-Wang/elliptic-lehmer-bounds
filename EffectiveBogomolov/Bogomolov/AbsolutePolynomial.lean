import Bogomolov.AbsoluteHeight
import Bogomolov.Projective
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Bogomolov
open MvPolynomial
open scoped Pointwise
noncomputable section

variable {I J F : Type*} [Field F] [Fintype I] [Fintype J]

theorem homogeneous_tensor {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∃ A : (Fin d → I) → F, ∀ x : I → F,
      eval x p = ∑ u, A u * ∏ i, x (u i) := by
  classical
  let v (u : Fin d → I) : MvPolynomial I F := ∏ i, X (u i)
  have hm : p ∈ homogeneousSubmodule I F d := hp
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X,
    Submodule.span_pow] at hm
  have hs : (Set.range (X : I → MvPolynomial I F)) ^ d ⊆ Set.range v := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp ha
    choose u hu using hf
    exact ⟨u,Finset.prod_congr rfl fun i _ => hu i⟩
  obtain ⟨A,hA⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (Submodule.span_mono hs hm)
  refine ⟨A, fun x => ?_⟩
  rw [← hA]
  simp [v, Algebra.smul_def]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem absHeight_eval_le {p : J → MvPolynomial I F} {d : ℕ}
    (hp : ∀ j, (p j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ x : I → F, x ≠ 0 →
      absHeight (fun j => (p j).eval x) ≤ C + d * absHeight x := by
  classical
  choose A hA using fun j => homogeneous_tensor (hp j)
  let B (u : J × (Fin d → I)) := A u.1 u.2
  refine ⟨Real.log (Nat.card (Fin d → I)) + absHeight B, fun x hx => ?_⟩
  have h := absHeight_linear B (fun u : Fin d → I => ∏ i, x (u i))
  rw [absHeight_tensor _ hx] at h
  simp_rw [hA]
  exact h

theorem absHeight_eval_ge {q : I × J → MvPolynomial I F} {m d : ℕ}
    (hq : ∀ a, (q a).IsHomogeneous m) :
    ∃ C : ℝ, ∀ (x : I → F) (y : J → F), x ≠ 0 → y ≠ 0 →
      (∀ i, ∑ j, (q (i,j)).eval x * y j = x i ^ (m+d)) →
      d * absHeight x ≤ C + absHeight y := by
  classical
  obtain ⟨C,hC⟩ := absHeight_eval_le hq
  let B (u : I × ((I × J) × J)) : F :=
    if u.2.1 = (u.1,u.2.2) then 1 else 0
  refine ⟨Real.log (Nat.card ((I × J) × J)) + absHeight B + C, fun x y hx hy hxy => ?_⟩
  let z := fun a => (q a).eval x
  have hz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro he
    apply pow_ne_zero (m+d) hi
    rw [← hxy]
    change (∑ j, z (i,j) * y j) = 0
    simp [he]
  have h := absHeight_linear B (fun u : (I × J) × J => z u.1 * y u.2)
  rw [absHeight_segre hz hy] at h
  have he : (fun i => ∑ u : (I × J) × J, B (i,u) * (z u.1 * y u.2)) =
      x ^ (m+d) := by
    funext i
    rw [Pi.pow_apply, ← hxy, Fintype.sum_prod_type_right]
    simp [B, z, ite_mul]
  rw [he, absHeight_pow, Nat.cast_add] at h
  have h' : absHeight z ≤ C + m * absHeight x := hC x hx
  linarith

variable {A : Type*} [AddCommGroup A] {P : A → I → F}

theorem AdditionEquations.absApprox (E : AdditionEquations P) :
    ∃ C, ApproxQuad (fun x => absHeight (P x)) C := by
  obtain ⟨U,hU⟩ := absHeight_eval_le E.quad
  obtain ⟨L,hL⟩ := absHeight_eval_ge (d := 2) E.coeff
  refine ⟨max U L, fun x y => ?_⟩
  have nz (a b : A) : segre P a b ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (E.nonzero a)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (E.nonzero b)
    exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩
  have hs (a b : A) : absHeight (segre P a b) = absHeight (P a) + absHeight (P b) :=
    absHeight_segre (E.nonzero a) (E.nonzero b)
  obtain ⟨c,hc,img⟩ := E.image x y
  have h₁ := hU _ (nz x y)
  have h₂ := hL _ _ (nz x y) (img.symm ▸ smul_ne_zero hc (nz (x+y) (x-y))) (E.cert x y)
  rw [img, absHeight_smul _ hc, hs, hs] at h₁ h₂
  norm_num at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left U L, le_max_right U L]

end
end Bogomolov
