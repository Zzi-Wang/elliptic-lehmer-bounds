import Bogomolov.ArithDyadic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Counting a fundamental parallelepiped in a free integral module
using rational coordinates. No choice of a Euclidean measure enters
the successive-minima estimate. -/
namespace Bogomolov
open Module Set Finset
noncomputable section

variable {M J : Type*} [AddCommGroup M] [Fintype J] [DecidableEq J]
    (v : J → M) (c : J → M →ₗ[ℤ] ℚ)

def latticeLevel (c : J → M →ₗ[ℤ] ℚ) (k : ℕ) :=
  Submodule.span ℤ {x | ∀ i, |c i x| ≤ ((2:ℚ)^k)⁻¹}

theorem lattice_representative (hc : ∀ i j, c i (v j) = if i = j then 1 else 0)
    (z : M ⧸ Submodule.span ℤ (Set.range v)) :
    ∃ y : M, Submodule.Quotient.mk y = z ∧ ∀ i, 0 ≤ c i y ∧ c i y < 1 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let t := ∑ j, ⌊c j x⌋ • v j
  have ht : t ∈ Submodule.span ℤ (Set.range v) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self j))
  refine ⟨x-t,?_,fun i => ?_⟩
  · rw [Submodule.Quotient.eq,sub_right_comm,sub_self,zero_sub]
    exact Submodule.neg_mem _ ht
  · have h : c i t = (⌊c i x⌋:ℚ) := by
      unfold t
      simp only [map_sum,map_zsmul,hc,zsmul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,
        Finset.mem_univ,ite_true]
    rw [map_sub,h]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

omit [Fintype J] [DecidableEq J] in
theorem lattice_difference {x y : M} (hx : ∀ i, 0 ≤ c i x ∧ c i x < 1)
    (hy : ∀ i, 0 ≤ c i y ∧ c i y < 1) {k : ℕ} {z : M} (he : x-y = (2^k:ℕ) • z) :
    z ∈ latticeLevel c k := by
  apply Submodule.subset_span
  intro i
  have h : |c i x - c i y| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hx i).2,(hy i).1]⟩
  rw [← map_sub,he,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℚ)^k)] at h
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

variable [Module.Free ℤ M] [Module.Finite ℤ M]

theorem lattice_count (b : Basis J ℤ M) (hi : LinearIndependent ℤ v) (hb : b.det v ≠ 0)
    (hc : ∀ i j, c i (v j) = if i = j then 1 else 0) :
    ∃ n, (b.det v).natAbs ≤ 2^(∑ k ∈ Finset.range n, finrank ℤ (latticeLevel c k)) := by
  let N := Submodule.span ℤ (Set.range v)
  have he : (b.det v).natAbs = Nat.card (M ⧸ N) := by
    have h₀ := Submodule.natAbs_det_basis_change b N (Basis.span hi)
    have h₁ : (fun x : N => x.val) ∘ (Basis.span hi) = v := funext (Basis.coe_span_apply hi)
    exact (congrArg (fun w => (b.det w).natAbs) h₁.symm).trans h₀
  have : Finite (M ⧸ N) := Nat.finite_of_card_ne_zero
    (he ▸ (Int.natAbs_pos.mpr hb).ne')
  choose w hw hw' using lattice_representative v c hc
  have hw₀ : Function.Injective w := by
    intro x y h
    exact (hw x).symm.trans ((congrArg Submodule.Quotient.mk h).trans (hw y))
  rw [he]
  exact dyadic_lattice_count w hw₀ (latticeLevel c)
    (fun _ x y _ h => lattice_difference c (hw' x) (hw' y) h)

end
end Bogomolov
