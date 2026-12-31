import Mathlib.Algebra.Algebra.Rat
import Bogomolov.FamilyBalance
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Transfer arbitrary real relations when a family has a rational
separating pairing. -/
namespace Bogomolov
open Module Set
noncomputable section
universe u
variable {I : Type u} [Fintype I]

theorem real_relation_of_dual (x y : I → ℝ)
    (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∑ i, (φ (x i) : ℝ) * y i = 0) :
    ∑ i, x i * y i = 0 := by
  let M := Submodule.span ℚ (Set.range x)
  have : Module.Finite ℚ M := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range x))
  let b := Module.finBasis ℚ M
  let z (i : I) : M := ⟨x i,Submodule.subset_span (mem_range_self _)⟩
  choose L hL using fun j => (b.coord j).exists_extend
  have he (i : I) : x i = ∑ j, (L j (x i) : ℝ) * (b j).val := by
    have hh (j) : L j (x i) = b.repr (z i) j := LinearMap.congr_fun (hL j) (z i)
    simp only [hh]
    have ha := congrArg M.subtype (b.sum_repr (z i))
    rw [map_sum] at ha
    simpa only [map_smul,Rat.smul_def,Submodule.subtype_apply,z] using ha.symm
  calc
    _ = ∑ i, (∑ j, (L j (x i) : ℝ) * (b j).val) * y i := by
      exact Finset.sum_congr rfl fun i _ => congrArg (· * y i) (he i)
    _ = ∑ j, (b j).val * (∑ i, (L j (x i):ℝ) * y i) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp only [h,mul_zero,Finset.sum_const_zero]

theorem rational_test (φ : ℝ →ₗ[ℚ] ℚ) {x v : I → ℝ}
    (hv : ∀ i, ∃ q : ℚ, v i = q) (he : ∑ i, x i * v i = 0) :
    ∑ i, (φ (x i):ℝ) * v i = 0 := by
  have h := congrArg φ he
  rw [map_sum,map_zero] at h
  have h' := congrArg (fun q : ℚ => (q:ℝ)) h
  simp only [Rat.cast_sum,Rat.cast_zero] at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h'
  obtain ⟨q,hq⟩ := hv i
  rw [hq,mul_comm (x i),← Rat.smul_def q (x i),map_smul,smul_eq_mul,Rat.cast_mul,mul_comm]

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

theorem functional_descend (f : N →ₗ[ℝ] M) (g : N →ₗ[ℝ] ℝ)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ L : M →ₗ[ℝ] ℝ, ∀ x, L (f x) = g x := by
  have he (x y) (hx : f x = f y) : g x = g y :=
    sub_eq_zero.mp ((map_sub g x y).symm.trans (h (x-y) (by rw [map_sub,hx,sub_self])))
  choose p hp using fun y : LinearMap.range f => y.property
  let l : LinearMap.range f →ₗ[ℝ] ℝ :=
    { toFun := fun y => g (p y)
      map_add' := fun x y => by
        rw [← map_add]
        apply he
        rw [hp,map_add,hp,hp]
        rfl
      map_smul' := fun c y => by
        rw [RingHom.id_apply,← map_smul]
        apply he
        rw [hp,map_smul,hp]
        rfl }
  obtain ⟨L,hL⟩ := l.exists_extend
  refine ⟨L,fun x => ?_⟩
  let y : LinearMap.range f := ⟨f x,x,rfl⟩
  exact (LinearMap.congr_fun hL y).trans (he _ _ (hp y))

theorem functional_on_family {T : Type u} (G : T → M) (h : T → ℝ)
    (he : ∀ {J : Type u} [Fintype J] (a : J → T) (x : J → ℝ),
      ∑ j, x j • G (a j) = 0 → ∑ j, x j * h (a j) = 0) :
    ∃ L : M →ₗ[ℝ] ℝ, ∀ t, L (G t) = h t := by
  let f := Finsupp.linearCombination ℝ G
  let g := Finsupp.linearCombination ℝ h
  have hw (x) (hx : f x = 0) : g x = 0 := by
    simp only [f,g,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul] at hx ⊢
    rw [← Finset.sum_attach] at hx ⊢
    exact he (fun t : x.support => t.val) (fun t => x t.val) hx
  obtain ⟨L,hL⟩ := functional_descend f g hw
  refine ⟨L,fun t => ?_⟩
  simpa only [f,g,Finsupp.linearCombination_single,one_smul] using hL (Finsupp.single t 1)

theorem FamilyBalance.functional {B : Type*} {T : Type u} [One T] {G : T → M} {h : T → ℝ}
    (b : FamilyBalance G h) (p : B → M →ₗ[ℝ] ℝ)
    (hq : ∀ t u, ∃ q : ℚ, p t (G u) = q)
    (hd : ∀ {J : Type u} [Fintype J] (a : J → T) (y : J → ℝ),
      (∀ t, p t (∑ j, y j • G (a j)) = 0) → ∑ j, y j • G (a j) = 0) :
    ∃ L : M →ₗ[ℝ] ℝ, ∀ z, L (G z) = h z := by
  refine functional_on_family G h ?_
  intro J _ a x hx
  apply real_relation_of_dual
  intro φ
  apply b.rational a (fun j => φ (x j))
  apply hd
  intro t
  have hv := congrArg (p t) hx
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hv ⊢
  exact rational_test φ (fun j => hq t (a j)) hv

end
end Bogomolov

