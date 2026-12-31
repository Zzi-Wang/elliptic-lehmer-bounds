import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-! A lattice counting argument for successive maxima. At a fixed
dyadic scale all differences in a coset come from a prescribed smaller
submodule. The number of refinements is bounded by its rank. -/
namespace Bogomolov
open Module Filter Finset
noncomputable section
variable {S M : Type*} [AddCommGroup M]

abbrev modLattice (M : Type*) [AddCommGroup M] (n : ℕ) :=
  M ⧸ (nsmulAddMonoidHom (α := M) n).range

def latticeResidue (n : ℕ) (x : M) : modLattice M n := QuotientAddGroup.mk x

theorem latticeResidue_eq {n : ℕ} {x y : M} :
    latticeResidue n x = latticeResidue n y ↔ ∃ z : M, x-y = n • z := by
  rw [eq_comm,latticeResidue,latticeResidue,QuotientAddGroup.eq,AddMonoidHom.mem_range]
  exact exists_congr fun z => by rw [nsmulAddMonoidHom_apply,sub_eq_add_neg,add_comm x,eq_comm]

theorem latticeResidue_card (M : Type*) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (n : ℕ) :
    Nat.card (modLattice M n) = n^finrank ℤ M := AddSubgroup.index_range_nsmul M n

theorem dyadic_label (v : S → M) (U : Submodule ℤ M) (k : ℕ)
    (h : ∀ a b z, v a - v b = (2^k:ℕ) • z → z ∈ U) :
    ∃ g : S → modLattice U 2, ∀ a b,
      latticeResidue (2^k) (v a) = latticeResidue (2^k) (v b) → g a = g b →
      latticeResidue (2^(k+1)) (v a) = latticeResidue (2^(k+1)) (v b) := by
  let r := latticeResidue (2^k) ∘ v
  choose rep hrep using fun x : Set.range r => x.prop
  let c (a : S) := rep ⟨r a,Set.mem_range_self _⟩
  have hc (a : S) : r a = r (c a) := (hrep ⟨r a,Set.mem_range_self _⟩).symm
  have h₁ (a : S) : ∃ z : U, v a - v (c a) = (2^k:ℕ) • z.val := by
    obtain ⟨z,hz⟩ := latticeResidue_eq.mp
      (show latticeResidue (2^k) (v a) = latticeResidue (2^k) (v (c a)) from hc a)
    exact ⟨⟨z,h a (c a) z hz⟩,hz⟩
  choose z hz using h₁
  refine ⟨fun a => latticeResidue 2 (z a),?_⟩
  intro a b h' he
  have ec : c a = c b := congrArg rep (Subtype.ext h')
  obtain ⟨w,hw⟩ := latticeResidue_eq.mp he
  apply latticeResidue_eq.mpr
  refine ⟨w.val,?_⟩
  have hh : (z a).val - (z b).val = (2:ℕ) • w.val := congrArg Subtype.val hw
  rw [pow_succ,mul_smul,← hh,smul_sub,← hz,← hz,ec,sub_sub_sub_cancel_right]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

theorem dyadic_distinct (x y : M) :
    ∀ᶠ k : ℕ in atTop, latticeResidue (2^k) x = latticeResidue (2^k) y → x = y := by
  by_cases he : x = y
  · exact Eventually.of_forall fun _ _ => he
  let b := finBasis ℤ M
  obtain ⟨i,hi⟩ := not_forall.mp (mt (b.ext_elem_iff).mpr he)
  let z := b.coord i x - b.coord i y
  have hn : z ≠ 0 := sub_ne_zero.mpr hi
  filter_upwards [eventually_ge_atTop z.natAbs] with k hk h
  obtain ⟨v,hv⟩ := latticeResidue_eq.mp h
  have h₀ : ((2^k:ℕ):ℤ) ∣ z := by
    refine ⟨b.coord i v,?_⟩
    have h' := congrArg (b.coord i) hv
    rw [map_sub,map_nsmul,nsmul_eq_mul] at h'
    exact h'
  have hlt := Int.natAbs_le_of_dvd_ne_zero h₀ hn
  rw [Int.natAbs_natCast] at hlt
  exact (Nat.lt_two_pow_self.not_ge (hlt.trans hk)).elim


theorem dyadic_lattice_count [Finite S] (v : S → M) (hi : Function.Injective v)
    (U : ℕ → Submodule ℤ M)
    (h : ∀ k a b z, v a - v b = (2^k:ℕ) • z → z ∈ U k) :
    ∃ n, Nat.card S ≤ 2^(∑ k ∈ range n, finrank ℤ (U k)) := by
  have hd : ∀ᶠ k : ℕ in atTop, ∀ a b, latticeResidue (2^k) (v a) =
      latticeResidue (2^k) (v b) → v a = v b :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => dyadic_distinct _ _
  obtain ⟨n,hn⟩ := hd.exists
  choose g hg using fun k => dyadic_label v (U k) k (h k)
  let f (a : S) (i : Fin n) := g i.val a
  have hf : Function.Injective f := by
    intro a b hab
    apply hi
    apply hn
    have he (k : ℕ) (hk : k ≤ n) :
        latticeResidue (2^k) (v a) = latticeResidue (2^k) (v b) := by
      induction k with
      | zero => exact latticeResidue_eq.mpr ⟨v a-v b,by simp⟩
      | succ k ih =>
        exact hg k a b (ih (by omega)) (congrFun hab ⟨k,hk⟩)
    exact he n le_rfl
  have hu (k : ℕ) : Nat.card (modLattice (U k) 2) = 2^(finrank ℤ (U k)) :=
    latticeResidue_card _ _
  have : ∀ i : Fin n, Finite (modLattice (U i.val) 2) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [hu];exact pow_ne_zero _ (by decide))
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨n,?_⟩
  rw [Nat.card_pi] at hc
  simp_rw [hu] at hc
  rwa [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => finrank ℤ (U i))] at hc

end
end Bogomolov
