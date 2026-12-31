import Mathlib.RingTheory.Lasker
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Algebra.Operations

/-! A linear element regular in sufficiently large degrees, obtained
by avoiding the relevant primary components. -/
namespace Bogomolov
open Set Filter
noncomputable section
variable {K R I : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]

omit [Infinite K] in
theorem arith_line_avoid (W : Submodule K R) (x y : R)
    (h : x ∉ W ∨ y ∉ W) : ∀ᶠ a : K in cofinite, x + a • y ∉ W := by
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro a ha b hb
  have ha' : x + a • y ∈ W := not_not.mp ha
  have hb' : x + b • y ∈ W := not_not.mp hb
  by_contra hne
  have hy : y ∈ W := by
    apply (W.smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using W.sub_mem ha' hb'
  have hx : x ∈ W := by
    simpa using W.sub_mem ha' (W.smul_mem a hy)
  exact h.elim (fun h => h hx) (fun h => h hy)

theorem arith_finite_avoid (V : Submodule K R) (s : Finset I) (W : I → Submodule K R) :
    ∃ x ∈ V, ∀ i ∈ s, V ≤ W i ∨ x ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,V.zero_mem,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases hi : V ≤ W i
    · exact ⟨x,hx,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => Or.inl (e.symm ▸ hi)) (h j)⟩
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hi
    have hv : ∀ᶠ a : K in cofinite, ∀ j ∈ s, V ≤ W j ∨ x + a • y ∉ W j := by
      apply (eventually_all_finset s).mpr
      intro j hj
      rcases h j hj with h'|h'
      · exact Eventually.of_forall fun _ => Or.inl h'
      · exact (arith_line_avoid (W j) x y (Or.inl h')).mono fun _ ha => Or.inr ha
    obtain ⟨a,ha,ha'⟩ := (hv.and (arith_line_avoid (W i) x y (Or.inr hy'))).exists
    refine ⟨_,V.add_mem hx (V.smul_mem a hy),fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr ha'
    · exact ha j hj

variable [IsNoetherianRing R]

omit [Infinite K] in
theorem arith_ideal_power {V : Submodule K R} {J : Ideal R}
    (h : V ≤ J.radical.restrictScalars K) :
    ∀ᶠ n in atTop, V^n ≤ J.restrictScalars K := by
  let L := Ideal.span (V : Set R)
  have hl : L ≤ J.radical := Ideal.span_le.mpr h
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hl (IsNoetherian.noetherian L)
  have h₁ : V ≤ L.restrictScalars K := fun _ hx => Ideal.subset_span hx
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  apply le_trans (pow_le_pow_left h₁ n)
  rw [← Submodule.restrictScalars_pow hn'.ne']
  exact Submodule.restrictScalars_mono K ((Ideal.pow_le_pow_right hn).trans hN)

theorem arith_filter_regular (V : Submodule K R) (U : Ideal R) :
    ∃ y ∈ V, ∀ᶠ n in atTop, ∀ W : Submodule K R,
      ∀ x ∈ W * V^n, x*y ∈ U → x ∈ U := by
  obtain ⟨s,hs,hp⟩ := Submodule.isLasker R R U
  obtain ⟨y,hy,h⟩ := arith_finite_avoid V s (fun J : Ideal R => J.radical.restrictScalars K)
  refine ⟨y,hy,?_⟩
  have he : ∀ᶠ n in atTop, ∀ J ∈ s, V^n ≤ (J : Ideal R).restrictScalars K ∨
      y ∉ Ideal.radical J := by
    apply (eventually_all_finset _).mpr
    intro J hJ
    rcases h J hJ with h₁|h₁
    · exact (arith_ideal_power h₁).mono fun _ hn => Or.inl hn
    · exact Eventually.of_forall fun _ => Or.inr h₁
  filter_upwards [he] with n hn
  intro W x hx hx'
  rw [← hs,Submodule.mem_finsetInf] at hx' ⊢
  intro J hJ
  rcases hn J hJ with hv|hj
  · have hm : W * V^n ≤ Submodule.restrictScalars K J :=
      Submodule.mul_le.mpr (fun a _ _ hb => Ideal.mul_mem_left J a (hv hb))
    exact hm hx
  · exact ((Ideal.isPrimary_iff.mp (hp hJ)).2 (hx' J hJ)).resolve_right hj

end
end Bogomolov
