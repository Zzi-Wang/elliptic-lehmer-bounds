import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! From equal sums in a geometric representation to arbitrary
rational relations in a family of scalar invariants. -/
namespace Bogomolov
noncomputable section
universe u
variable {T I J : Type u} {M : Type*} [One T] [AddCommGroup M] [Module ℝ M]
    {G : T → M} {h : T → ℝ}

def FamilyBalance (G : T → M) (h : T → ℝ) : Prop :=
  ∀ {I J : Type u} [Fintype I] [Fintype J] (u : I → T) (v : J → T),
    (∃ i, u i = 1) → (∃ j, v j = 1) →
      (∑ i, G (u i)) = ∑ j, G (v j) → (∑ i, h (u i)) = ∑ j, h (v j)

variable [Fintype I] [Fintype J]

omit [Module ℝ M] in
theorem FamilyBalance.sums (b : FamilyBalance G h) (a : I → T) (c : J → T)
    (he : ∑ i, G (a i) = ∑ j, G (c j)) : ∑ i, h (a i) = ∑ j, h (c j) := by
  let A : Option I → T := fun x => x.elim 1 a
  let C : Option J → T := fun x => x.elim 1 c
  have hx : ∑ i, G (A i) = ∑ j, G (C j) := by
    rw [Fintype.sum_option,Fintype.sum_option]
    exact congrArg (G 1 + ·) he
  have hh := b A C ⟨none,rfl⟩ ⟨none,rfl⟩ hx
  rw [Fintype.sum_option,Fintype.sum_option] at hh
  exact add_left_cancel hh

omit [Module ℝ M] in
theorem FamilyBalance.natural (b : FamilyBalance G h) (a : I → T) (m n : I → ℕ)
    (he : ∑ i, m i • G (a i) = ∑ i, n i • G (a i)) :
    ∑ i, m i • h (a i) = ∑ i, n i • h (a i) := by
  let A := fun x : Σ i, Fin (m i) => a x.1
  let C := fun x : Σ i, Fin (n i) => a x.1
  have hx : ∑ i, G (A i) = ∑ j, G (C j) := by
    simpa only [A,C,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin] using he
  simpa only [A,C,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    using b.sums A C hx

omit [Module ℝ M] in
private theorem count_split (U : I → M) (z : I → ℤ) :
    ∑ i, z i • U i =
      (∑ i, (z i).toNat • U i) - ∑ i, (-z i).toNat • U i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul,← natCast_zsmul,← sub_smul]
  exact congrArg (fun k : ℤ => k • U i) (by omega)

omit [Module ℝ M] in
theorem FamilyBalance.integral (b : FamilyBalance G h) (a : I → T) (z : I → ℤ)
    (he : ∑ i, z i • G (a i) = 0) : ∑ i, z i • h (a i) = 0 := by
  rw [count_split,sub_eq_zero] at he ⊢
  exact b.natural a _ _ he

theorem vector_denominator (q : I → ℚ) :
    ∃ (N : ℕ) (z : I → ℤ), 0 < N ∧ ∀ i, (z i : ℝ) = N * (q i : ℝ) := by
  let N := ∏ i, (q i).den
  have hp : 0 < N := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hd (i : I) : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using hd
  refine ⟨N,fun i => (q i).num * c i,hp,fun i => ?_⟩
  rw [hc i,Rat.cast_def]
  push_cast
  have hn : ((q i).den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
  field_simp

theorem vector_denominator_sum (q : I → ℚ) {N : ℕ} {z : I → ℤ}
    (hz : ∀ i, (z i:ℝ) = N * (q i : ℝ)) (U : I → M) :
    ∑ i, z i • U i = (N:ℝ) • ∑ i, (q i:ℝ) • U i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ,hz,mul_smul]

theorem FamilyBalance.rational (b : FamilyBalance G h) (a : I → T) (q : I → ℚ)
    (he : ∑ i, (q i:ℝ) • G (a i) = 0) : ∑ i, (q i:ℝ) * h (a i) = 0 := by
  obtain ⟨N,z,hN,hz⟩ := vector_denominator q
  have h₀ : ∑ i, z i • G (a i) = 0 := by rw [vector_denominator_sum q hz,he,smul_zero]
  have ht := b.integral a z h₀
  rw [vector_denominator_sum q hz] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by positivity)

end
end Bogomolov

