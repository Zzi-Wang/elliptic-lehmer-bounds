import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Clearing denominators over a simple transcendental coefficient
extension while keeping every coefficient in a prescribed subspace. -/
namespace Bogomolov
open Finset Module Polynomial
noncomputable section
variable {K F L D : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup L] [Module K L] [AddCommGroup D] [Module K D] [Module F D]
    [IsScalarTower K F D]

def pencilSeries (u : F) (f : L →ₗ[K] D) (V : Submodule K L) (n : ℕ) (z : D) : Prop :=
  ∃ w : ℕ → L, (∀ i, w i ∈ V) ∧ ∑ i ∈ range n, u^i • f (w i) = z

def pencilPolynomial (u : F) (f : L →ₗ[K] D) (V : Submodule K L) (z : D) : Prop :=
  ∃ n, pencilSeries u f V n z

variable {u : F} {f : L →ₗ[K] D} {V : Submodule K L} {n m : ℕ} {z y : D}

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilSeries.pad (h : pencilSeries u f V n z) (hn : n ≤ m) :
    pencilSeries u f V m z := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨fun i => if i < n then w i else 0,fun i => ?_,?_⟩
  · dsimp only
    split
    · exact hw i
    · exact V.zero_mem
  rw [← sum_subset (range_mono hn)]
  · exact sum_congr rfl fun i hi => by simp only [ite_eq_left (mem_range.mp hi)]
  · intro i _ hi
    simp only [ite_eq_right (mt mem_range.mpr hi),map_zero,smul_zero]

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilPolynomial.add (h : pencilPolynomial u f V z) (g : pencilPolynomial u f V y) :
    pencilPolynomial u f V (z+y) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  obtain ⟨a,ha,rfl⟩ := hn.pad (le_max_left n m)
  obtain ⟨b,hb,rfl⟩ := hm.pad (le_max_right n m)
  refine ⟨max n m,fun i => a i + b i,fun i => V.add_mem (ha i) (hb i),?_⟩
  simp only [map_add,smul_add,sum_add_distrib]

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilPolynomial.of_mem (u : F) (f : L →ₗ[K] D) {x : L} (hx : x ∈ V) :
    pencilPolynomial u f V (f x) := by
  exact ⟨1,fun _ => x,fun _ => hx,by simp⟩

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilPolynomial.shift (h : pencilPolynomial u f V z) :
    pencilPolynomial u f V (u • z) := by
  obtain ⟨n,w,hw,rfl⟩ := h
  refine ⟨n+1,fun i => if i = 0 then 0 else w (i-1),fun i => ?_,?_⟩
  · dsimp only
    split
    · exact V.zero_mem
    · exact hw _
  rw [sum_range_succ',smul_sum]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left,map_zero,smul_zero,
    add_zero,pow_succ',mul_smul]

theorem pencilPolynomial.smul (h : pencilPolynomial u f V z) (c : K) :
    pencilPolynomial u f V (c • z) := by
  obtain ⟨n,w,hw,rfl⟩ := h
  refine ⟨n,fun i => c • w i,fun i => V.smul_mem c (hw i),?_⟩
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,← IsScalarTower.algebraMap_smul F c,← IsScalarTower.algebraMap_smul F c,
    smul_comm]

theorem pencilPolynomial.aeval (h : pencilPolynomial u f V z) (p : K[X]) :
    pencilPolynomial u f V ((Polynomial.aeval u p) • z) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,IsScalarTower.algebraMap_smul]
    exact h.smul c
  | add p q hp hq =>
    rw [map_add,add_smul]
    exact hp.add hq
  | monomial n c ih =>
    rw [map_mul,aeval_C,map_pow,aeval_X] at ih ⊢
    rw [pow_succ',mul_left_comm,mul_smul]
    exact ih.shift


def PencilFractions (K : Type*) [Field K] [Algebra K F] (u : F) :=
  ∀ r : F, ∃ p q : K[X], aeval u q ≠ 0 ∧ r * aeval u q = aeval u p

theorem pencil_clear (hu : PencilFractions K u)
    (hz : z ∈ Submodule.span F (f '' (V : Set L))) :
    ∃ q : K[X], aeval u q ≠ 0 ∧ pencilPolynomial u f V (aeval u q • z) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨1,by simp,by rw [map_one,one_smul];exact pencilPolynomial.of_mem _ _ hx⟩
  | zero =>
    refine ⟨1,by simp,?_⟩
    rw [smul_zero,← map_zero f]
    exact pencilPolynomial.of_mem _ _ V.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,h₁⟩ := hx
    obtain ⟨q,hq,h₂⟩ := hy
    refine ⟨p*q,by rw [map_mul];exact mul_ne_zero hp hq,?_⟩
    rw [map_mul,smul_add,mul_smul,mul_smul,smul_comm (aeval u p) (aeval u q) x]
    exact (h₁.aeval q).add (h₂.aeval p)
  | smul r x _ hx =>
    obtain ⟨p,hp,h₁⟩ := hx
    obtain ⟨a,b,hb,h₀⟩ := hu r
    refine ⟨p*b,by rw [map_mul];exact mul_ne_zero hp hb,?_⟩
    rw [map_mul,mul_smul,smul_comm (aeval u b) r,← mul_smul r,h₀,smul_comm]
    exact h₁.aeval a

end
end Bogomolov
