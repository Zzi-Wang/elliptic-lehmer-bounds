import Bogomolov.ArithSeriesGrowth

/-! Linear Dyson transformation over a possibly non-algebraically
closed coefficient field. The dimension loss is bounded by the
degree of the containing curve, independently of tensor powers. -/
namespace Bogomolov
open Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V A B W : Submodule K L} {a b : L}

def dysonLeft (A B : Submodule K L) (a b : L) :=
  translatedSpace b A ⊔ translatedSpace a B

def dysonRight (A B : Submodule K L) (a b : L) :=
  B ⊓ (translatedSpace b A).comap (LinearMap.mulLeft K a)

theorem dysonRight_mem (ha : a ∈ A) (hb : b ∈ B) : b ∈ dysonRight A B a b :=
  ⟨hb,show a*b ∈ translatedSpace b A by rw [mul_comm];exact translated_mem ha⟩

theorem dysonRight_map (A B : Submodule K L) (a b : L) :
    translatedSpace a (dysonRight A B a b) =
      translatedSpace b A ⊓ translatedSpace a B := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.2,translated_mem hx.1⟩
  · rintro ⟨h₁,x,hx,rfl⟩
    exact ⟨x,⟨hx,h₁⟩,rfl⟩

theorem dyson_rank (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    (ha : a ≠ 0) (hb : b ≠ 0) :
    finrank K (dysonLeft A B a b) + finrank K (dysonRight A B a b) =
      finrank K A + finrank K B := by
  have := translated_finite (A := A) b
  have := translated_finite (A := B) a
  have h := Submodule.finrank_sup_add_finrank_inf_eq (translatedSpace b A) (translatedSpace a B)
  rw [← dysonRight_map,translated_rank _ ha,translated_rank _ ha,translated_rank _ hb] at h
  exact h

theorem dyson_product (A B : Submodule K L) (a b : L) :
    dysonLeft A B a b * dysonRight A B a b ≤ translatedSpace b (A*B) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,hr,he⟩ := (show a*y ∈ translatedSpace b A from hy.2)
  change b*r = a*y at he
  rw [LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,add_mul,mul_assoc b,
    mul_right_comm a t y,← he,mul_assoc b]
  exact Submodule.add_mem _ (translated_mem (Submodule.mul_mem_mul hs hy.1))
    (translated_mem (Submodule.mul_mem_mul hr ht))

theorem dysonLeft_le {m n : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (hA : A ≤ U*V^m) (hB : B ≤ V^n) : dysonLeft A B a b ≤ U*V^(m+n) := by
  rw [dysonLeft,pow_add,← mul_assoc]
  apply sup_le
  · exact (translated_le hA _).trans (translated_subset_mul _ (hB hb))
  · rw [mul_comm (U * _)]
    exact (translated_le hB _).trans (translated_subset_mul _ (hA ha))


theorem dyson_growth_bound {d m n : ℕ} (h : LinearGrowth U V d) (hd : 0 < d)
    (hu : U.FG) (hv : V.FG) (hV : V ≠ ⊥)
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (hA : A ≤ U*V^m) (hB : B ≤ V^n) :
    finrank K A + finrank K B ≤ finrank K ↥(A*B : Submodule K L) + d := by
  have : Module.Finite K ↥(V^n : Submodule K L) := Module.Finite.iff_fg.mpr (hv.pow _)
  generalize he : finrank K B = r at *
  induction r using Nat.strong_induction_on generalizing m A B with
  | ind r ih =>
    have : Module.Finite K ↥(U*V^m : Submodule K L) :=
      Module.Finite.iff_fg.mpr (hu.mul (hv.pow _))
    have hfa := Submodule.finiteDimensional_of_le hA
    have hfb := Submodule.finiteDimensional_of_le hB
    have hf : Module.Finite K ↥(A*B : Submodule K L) :=
      Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hfa).mul (Module.Finite.iff_fg.mp hfb))
    obtain ⟨b,hb₁,hb₂⟩ := B.ne_bot_iff.mp hb
    by_cases hs : A*B ≤ translatedSpace b A
    · have ht := h.stabilizer hd hu hv hV (Module.Finite.iff_fg.mp hfa) ha hA hb₂ hs
      have hz := Submodule.finrank_mono (translated_subset_mul A hb₁)
      rw [translated_rank _ hb₂] at hz
      rw [← he]
      exact Nat.add_le_add hz ht
    rw [Submodule.mul_le] at hs
    push Not at hs
    obtain ⟨a,ha₁,c,hc,hac⟩ := hs
    have ha₂ : a ≠ 0 := by
      intro h'
      rw [h',zero_mul] at hac
      exact hac (Submodule.zero_mem _)
    have h₁ : dysonLeft A B a b ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨b*a,(le_sup_left : translatedSpace b A ≤ dysonLeft A B a b)
        (translated_mem ha₁),mul_ne_zero hb₂ ha₂⟩
    have h₂ : dysonRight A B a b ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨b,dysonRight_mem ha₁ hb₁,hb₂⟩
    have h₃ : dysonRight A B a b < B :=
      lt_of_le_not_ge inf_le_left (fun h' => hac (h' hc).2)
    have h₄ := Submodule.finrank_lt_finrank_of_lt h₃
    have h₅ := ih _ (h₄.trans_eq he) h₁ h₂ (dysonLeft_le ha₁ hb₁ hA hB)
      (h₃.le.trans hB) rfl
    have := translated_finite (A := A*B) b
    have h₆ := Submodule.finrank_mono (dyson_product A B a b)
    rw [translated_rank _ hb₂] at h₆
    rw [dyson_rank _ _ ha₂ hb₂,he] at h₅
    exact h₅.trans (Nat.add_le_add_right h₆ _)

end
end Bogomolov
