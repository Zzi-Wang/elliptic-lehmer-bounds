import Bogomolov.ArithDyson

/-! Product bounds on a restricted linear series whose two degrees
are both large. Mixed auxiliary powers ensure that both original
maps can have positive generic degree. -/
namespace Bogomolov
open Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V A B : Submodule K L} {a b : L}

theorem dysonLeft_bi_le {m n : Grid} (ha : a ∈ A) (hb : b ∈ B)
    (hA : A ≤ biSpace U V m) (hB : B ≤ biSpace U V n) :
    dysonLeft A B a b ≤ biSpace U V (m+n) := by
  rw [dysonLeft,biSpace_add]
  apply sup_le
  · exact (translated_le hA _).trans (translated_subset_mul _ (hB hb))
  · rw [mul_comm]
    exact (translated_le hB _).trans (translated_subset_mul _ (hA ha))

theorem dyson_bigrowth_bound {d k : ℕ} {m n : Grid}
    (h : ∀ l ≥ k, LinearGrowth (U^l) V d) (hd : 0 < d) (hkm : k ≤ m.1)
    (hu : U.FG) (hv : V.FG) (hV : V ≠ ⊥)
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (hA : A ≤ biSpace U V m) (hB : B ≤ biSpace U V n) :
    finrank K A + finrank K B ≤ finrank K ↥(A*B : Submodule K L) + d := by
  have := biSpace_finite hu hv n
  generalize he : finrank K B = r at *
  induction r using Nat.strong_induction_on generalizing m A B with
  | ind r ih =>
    have := biSpace_finite hu hv m
    have hfa := Submodule.finiteDimensional_of_le hA
    have hfb := Submodule.finiteDimensional_of_le hB
    have hf : Module.Finite K ↥(A*B : Submodule K L) :=
      Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hfa).mul (Module.Finite.iff_fg.mp hfb))
    obtain ⟨b,hb₁,hb₂⟩ := B.ne_bot_iff.mp hb
    by_cases hs : A*B ≤ translatedSpace b A
    · have ht := (h m.1 hkm).stabilizer hd (hu.pow m.1) hv hV (Module.Finite.iff_fg.mp hfa) ha (n := m.2) hA hb₂ hs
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
    have h₅ := ih _ (h₄.trans_eq he) (hkm.trans (Nat.le_add_right _ _)) h₁ h₂
      (dysonLeft_bi_le ha₁ hb₁ hA hB)
      (h₃.le.trans hB) rfl
    have := translated_finite (A := A*B) b
    have h₆ := Submodule.finrank_mono (dyson_product A B a b)
    rw [translated_rank _ hb₂] at h₆
    rw [dyson_rank _ _ ha₂ hb₂,he] at h₅
    exact h₅.trans (Nat.add_le_add_right h₆ _)

end
end Bogomolov
