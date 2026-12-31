import Bogomolov.ArithPencilRank

/-! Multiplication by a field element on spaces of sections. -/
namespace Bogomolov
open Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A B C : Submodule K L} {x y z : L}

def translatedSpace (x : L) (A : Submodule K L) := A.map (LinearMap.mulLeft K x)

theorem translated_mem {x y : L} (hy : y ∈ A) : x*y ∈ translatedSpace x A :=
  ⟨y,hy,rfl⟩

theorem translated_iff (hx : x ≠ 0) : x*y ∈ translatedSpace x A ↔ y ∈ A := by
  refine ⟨?_,translated_mem⟩
  rintro ⟨z,hz,he⟩
  exact (mul_left_cancel₀ hx (show x*z = x*y from he)) ▸ hz

theorem translated_le (h : A ≤ B) (x : L) : translatedSpace x A ≤ translatedSpace x B :=
  Submodule.map_mono h

theorem translated_rank (A : Submodule K L) (hx : x ≠ 0) :
    finrank K (translatedSpace x A) = finrank K A :=
  arith_map_rank_eq _ _ (fun _ _ h => mul_left_cancel₀ hx h)

theorem translated_finite [Module.Finite K A] (x : L) :
    Module.Finite K (translatedSpace x A) := by unfold translatedSpace;infer_instance

theorem translated_mul (A B : Submodule K L) (x : L) :
    translatedSpace x A * B = translatedSpace x (A*B) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨a,ha,rfl⟩ b hb
    rw [LinearMap.mulLeft_apply,mul_assoc]
    exact translated_mem (Submodule.mul_mem_mul ha hb)
  · rintro _ ⟨w,hw,rfl⟩
    change x*w ∈ translatedSpace x A * B
    refine Submodule.mul_induction_on (C := fun t => x*t ∈ translatedSpace x A * B) hw ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (translated_mem ha) hb
    · intro _ _ h₁ h₂
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂

theorem translated_comp (A : Submodule K L) (x y : L) :
    translatedSpace x (translatedSpace y A) = translatedSpace (x*y) A := by
  unfold translatedSpace
  rw [← Submodule.map_comp]
  congr 1
  ext z
  exact (mul_assoc x y z).symm

theorem translated_comm (A : Submodule K L) (x y : L) :
    translatedSpace x (translatedSpace y A) = translatedSpace y (translatedSpace x A) := by
  rw [translated_comp,translated_comp,mul_comm]

theorem translated_subset_mul (A : Submodule K L) (hx : x ∈ B) :
    translatedSpace x A ≤ A*B := by
  rintro _ ⟨a,ha,rfl⟩
  rw [LinearMap.mulLeft_apply,mul_comm x a]
  exact Submodule.mul_mem_mul ha hx

theorem translated_product_le (h : A*B ≤ translatedSpace y A) (hx : x ∈ B) :
    translatedSpace x A ≤ translatedSpace y A :=
  (translated_subset_mul A hx).trans h

theorem translated_product_eq [Module.Finite K A] (h : A*B ≤ translatedSpace y A)
    (hx : x ∈ B) (hx' : x ≠ 0) (hy : y ≠ 0) :
    translatedSpace x A = translatedSpace y A := by
  have := translated_finite (A := A) y
  exact Submodule.eq_of_le_of_finrank_eq (translated_product_le h hx)
    ((translated_rank A hx').trans (translated_rank A hy).symm)

theorem translated_disjoint [Module.Finite K A] (h : A*B ≤ translatedSpace y A)
    (hy : y ≠ 0) (hz : z ∉ A) : Disjoint (translatedSpace z B) (translatedSpace y A) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨b,hb,rfl⟩ hk
  rw [LinearMap.mulLeft_apply,mul_comm] at hk
  by_cases hb' : b = 0
  · rw [LinearMap.mulLeft_apply,hb',mul_zero]
  rw [← translated_product_eq h hb hb' hy,translated_iff hb'] at hk
  exact (hz hk).elim

theorem translated_rank_increase [Module.Finite K A] [Module.Finite K C]
    (hA : A*B ≤ translatedSpace y A) (hC : C*B ≤ translatedSpace y C)
    (hy : y ≠ 0) (hac : A < C) : finrank K A + finrank K B ≤ finrank K C := by
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hac.not_ge
  have hn : z ≠ 0 := by rintro rfl;exact hz' A.zero_mem
  have hl : translatedSpace z B ≤ translatedSpace y C := by
    rw [mul_comm] at hC
    exact (translated_subset_mul B hz).trans hC
  have := translated_finite (A := C) y
  have := translated_finite (A := A) y
  have := Submodule.finiteDimensional_of_le hl
  have hi := Submodule.finrank_mono (sup_le (translated_le hac.le y) hl)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (translatedSpace y A)
    (translatedSpace z B)
  rw [(translated_disjoint hA hy hz').symm.eq_bot,finrank_bot,add_zero,
    translated_rank _ hy,translated_rank _ hn] at he
  rw [he,translated_rank _ hy] at hi
  exact hi

end
end Bogomolov
