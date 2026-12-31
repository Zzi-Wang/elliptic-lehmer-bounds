import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finset.Max

/-! A block of monomial multipliers over a graded subring. We keep
the module generators as actual monomials, to control the arithmetic
cost. -/
namespace Bogomolov
open Module Finset Set
noncomputable section
variable {F R T : Type*} [Field F] [CommRing R] [Algebra F R]

def multiplierSpace (w : T → R) (s : Finset T) := Submodule.span F (w '' (s : Set T))

def multiplierMap (w : T → R) (s : Finset T) (W : Submodule F R) :
    (s → W) →ₗ[F] R where
  toFun x := ∑ i : s, w i.val * (x i).val
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

def FreeBlock (U : Submodule F R) (w : T → R) (s : Finset T) :=
  ∀ n : ℕ, ∀ a : T → R, (∀ i ∈ s, a i ∈ U^n) →
    (∑ i ∈ s, w i * a i) = 0 → ∀ i ∈ s, a i = 0

variable {U W : Submodule F R} {w : T → R} {s : Finset T}

theorem multiplier_mem (F : Type*) [Field F] [Algebra F R] {i : T} (h : i ∈ s) :
    w i ∈ multiplierSpace (F := F) w s :=
  Submodule.subset_span ⟨i,h,rfl⟩

theorem multiplierMap_range (w : T → R) (s : Finset T) (W : Submodule F R) :
    LinearMap.range (multiplierMap w s W) = multiplierSpace w s * W := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul
      (multiplier_mem F i.prop) (x i).prop
  · apply Submodule.mul_le.mpr
    intro t ht y hy
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨i,hi,rfl⟩ := h
      let a : s → W := Pi.single (⟨i,hi⟩ : s) (⟨y,hy⟩ : W)
      refine ⟨a,?_⟩
      change ∑ j : s, w j.val * (a j).val = _
      unfold a
      rw [sum_eq_single_of_mem (⟨i,hi⟩ : s) (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj]
        simp
    | zero => rw [zero_mul];exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [add_mul];exact Submodule.add_mem _ h₁ h₂
    | smul a _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ a h

theorem FreeBlock.injective (h : FreeBlock U w s) {n : ℕ} (hw : W ≤ U^n) :
    Function.Injective (multiplierMap w s W) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let a (i : T) := if hi : i ∈ s then (x ⟨i,hi⟩).val else 0
  have ha (i) (hi : i ∈ s) : a i ∈ U^n := by
    rw [show a i = _ from dite_eq_left hi]
    exact hw (x _).prop
  have he : ∑ i ∈ s, w i * a i = 0 := by
    rw [← Finset.sum_attach]
    have h₀ : ∑ i : s, w i.val * (x i).val = 0 := hx
    refine Eq.trans ?_ h₀
    apply Finset.sum_congr rfl
    intro i _
    simp [a]
  funext i
  apply Subtype.ext
  have hh := h n a ha he i i.prop
  simpa [a] using hh

theorem multiplierSpace_rank_le (w : T → R) (s : Finset T) (W : Submodule F R)
    [Module.Finite F W] :
    finrank F ↥(multiplierSpace w s * W : Submodule F R) ≤ s.card * finrank F W := by
  have h := LinearMap.finrank_range_le (multiplierMap w s W)
  rw [multiplierMap_range,finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul] at h
  exact h

theorem FreeBlock.rank (h : FreeBlock U w s) {n : ℕ} (hw : W ≤ U^n) [Module.Finite F W] :
    finrank F ↥(multiplierSpace w s * W : Submodule F R) = s.card * finrank F W := by
  have he := LinearMap.finrank_range_of_inj (h.injective hw)
  rw [multiplierMap_range,finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul] at he
  exact he


theorem FreeBlock.relation [DecidableEq T] (h : FreeBlock U w s) {i : T} (hi : i ∉ s)
    (hn : ¬ FreeBlock U w (insert i s)) :
    ∃ n, ∃ z ∈ U^n, z ≠ 0 ∧ w i*z ∈ multiplierSpace w s * U^n := by
  unfold FreeBlock at hn
  push Not at hn
  obtain ⟨n,a,ha,he,j,hj,hj'⟩ := hn
  rw [sum_insert hi] at he
  have h₁ (l) (hl : l ∈ s) := ha l (mem_insert_of_mem hl)
  have hz : a i ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero,zero_add] at he
    exact hj' ((mem_insert.mp hj).elim (fun e => e.symm ▸ hzero) (h n a h₁ he j))
  refine ⟨n,a i,ha _ (mem_insert_self ..),hz,?_⟩
  rw [add_eq_zero_iff_eq_neg.mp he]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl =>
    Submodule.mul_mem_mul (multiplier_mem F hl) (h₁ l hl))

theorem freeBlock_maximal [Fintype T] [Nontrivial R] (U : Submodule F R) (w : T → R) :
    ∃ s, FreeBlock U w s ∧
      ∀ i, ∃ n, ∃ z ∈ U^n, z ≠ 0 ∧ w i*z ∈ multiplierSpace w s * U^n := by
  classical
  let A := Finset.univ.filter (FreeBlock U w)
  have h₀ : A.Nonempty := ⟨∅,mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ _ _ i hi => (Finset.notMem_empty i hi).elim⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image A Finset.card h₀
  have h := (mem_filter.mp hs).2
  refine ⟨s,h,fun i => ?_⟩
  by_cases hi : i ∈ s
  · refine ⟨0,1,?_,one_ne_zero,?_⟩
    · rw [pow_zero,← Submodule.one_le]
    · rw [mul_one,pow_zero,mul_one]
      exact multiplier_mem F hi
  · apply h.relation hi
    intro h'
    have he := hm _ (mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    rw [card_insert_of_notMem hi] at he
    omega

end
end Bogomolov
