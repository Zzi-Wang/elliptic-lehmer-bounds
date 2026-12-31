import Bogomolov.DiagonalForms
import Mathlib.Data.Set.Card

/-! Point counting on a reduced zero-dimensional section.
For a finite tuple, products of separating linear forms interpolate
arbitrary values in all sufficiently large homogeneous degrees. -/
namespace Bogomolov
open MvPolynomial Set Module Filter
noncomputable section
variable {I A F : Type*} [Field F] {P : A → I → F}
    (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)

include hn hs

theorem separating_linear (x y : A) (hne : x ≠ y) :
    ∃ f : MvPolynomial I F, f.IsHomogeneous 1 ∧ eval (P x) f ≠ 0 ∧ eval (P y) f = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn y)
  change P y i ≠ 0 at hi
  have he : P x ≠ (P x i / P y i) • P y := by
    intro h
    apply hne
    refine hs _ _ _ (fun h0 => hn x ?_) h
    rw [h,h0,zero_smul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  refine ⟨C (P y i) * X j - C (P y j) * X i,
    (isHomogeneous_C_mul_X ..).sub (isHomogeneous_C_mul_X ..),?_,?_⟩
  · rw [map_sub,map_mul,map_mul,eval_C,eval_C,eval_X,eval_X,sub_ne_zero]
    intro h
    exact hj (by rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,
      mul_comm (P x j),h,mul_comm])
  · simp [mul_comm]

theorem interpolate_unit {T : Set A} [Fintype T] (a : T) (d : ℕ) :
    ∃ f : MvPolynomial I F, f.IsHomogeneous (Fintype.card T + d) ∧
      eval (P a) f = 1 ∧ ∀ b : T, b ≠ a → eval (P b) f = 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn a)
  have hl (b : T) : ∃ f : MvPolynomial I F, f.IsHomogeneous 1 ∧
      eval (P a) f ≠ 0 ∧ (b ≠ a → eval (P b) f = 0) := by
    by_cases h : b = a
    · exact ⟨X i,isHomogeneous_X ..,by rw [eval_X]; exact hi,fun h' => (h' h).elim⟩
    obtain ⟨f,hf,ha,hb⟩ := separating_linear hn hs a b
      (fun he => h (Subtype.ext he.symm))
    exact ⟨f,hf,ha,fun _ => hb⟩
  choose l hl1 hl2 hl3 using hl
  let p := (∏ b, l b) * X i ^ d
  have hp : p.IsHomogeneous (Fintype.card T + d) := by
    apply IsHomogeneous.mul _ (isHomogeneous_X_pow i d)
    simpa using IsHomogeneous.prod Finset.univ l (fun _ => 1) (fun b _ => hl1 b)
  have hv : eval (P a) p ≠ 0 := by
    unfold p
    rw [map_mul,map_prod,map_pow,eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ => hl2 b) (pow_ne_zero _ hi)
  refine ⟨C ((eval (P a) p)⁻¹) * p,hp.C_mul _,by rw [map_mul,eval_C,inv_mul_cancel₀ hv],?_⟩
  intro b hb
  have hh : eval (P b) (∏ c, l c) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (hl3 b hb)
  rw [map_mul]
  apply mul_eq_zero_of_right
  unfold p
  rw [map_mul,hh,zero_mul]

variable [Fintype I]

theorem hilbert_finite (T : Set A) (hT : T.Finite) :
    ∀ᶠ n in atTop, hilbert (locusIdeal P T) n = (T.ncard : ℤ) := by
  classical
  let _ := hT.fintype
  filter_upwards [eventually_ge_atTop (Fintype.card T)] with n hn'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn'
  choose p hp hv hz using fun a : T => interpolate_unit hn hs a d
  have hh : Function.Surjective (restrictForms P T (Fintype.card T+d)) := by
    intro v
    refine ⟨⟨∑ a : T, C (v a)*p a,IsHomogeneous.sum _ _ _
      (fun a _ => (hp a).C_mul _)⟩,?_⟩
    funext b
    rw [restrictForms_apply]
    simp only [map_sum,map_mul,eval_C]
    rw [Finset.sum_eq_single b, hv,mul_one]
    · exact fun a _ ha => by rw [hz a b (Ne.symm ha),mul_zero]
    · simp
  rw [hilbert_restriction,LinearMap.range_eq_top.mpr hh,finrank_top,finrank_pi,
    fintypeCard_eq_ncard]

theorem zeroDim_card (S : Set A) (h0 : dimension P S = 0) :
    S.Finite ∧ projectiveDegree P S = (S.ncard : ℤ) := by
  have h : ∀ᶠ n in atTop, hilbert (locusIdeal P S) n = projectiveDegree P S := by
    have he := (hilbert_numerical (locus_homogeneous P S)).degree
    unfold dimension at h0
    rwa [h0,diff_zero] at he
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T,hT,hft,ht⟩ := Set.Infinite.exists_subset_ncard_eq hinf
      ((projectiveDegree P S).toNat+1)
    obtain ⟨n,h1,h2⟩ := (h.and (hilbert_finite hn hs T hft)).exists
    have he := hilbert_antitone (locus_antitone P hT) n
    rw [h1,h2,ht] at he
    omega
  exact ⟨hfin,by
    obtain ⟨_,h1,h2⟩ := (h.and (hilbert_finite hn hs S hfin)).exists
    exact h1.symm.trans h2⟩

end
end Bogomolov
