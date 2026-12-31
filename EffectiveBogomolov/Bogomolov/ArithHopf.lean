import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Bilinear

/-! Hopf's inequality for multiplication of spaces of functions.
Cutting by one nonzero evaluation removes exactly one dimension. -/
namespace Bogomolov
open Module
noncomputable section
variable {F X : Type*} [Field F]

def vanishAt (U : Submodule F (X → F)) (x : X) :=
  U ⊓ LinearMap.ker (LinearMap.proj x : (X → F) →ₗ[F] F)

theorem vanishAt_mem {U : Submodule F (X → F)} {x : X} {s : X → F} :
    s ∈ vanishAt U x ↔ s ∈ U ∧ s x = 0 := by
  rw [vanishAt,Submodule.mem_inf,LinearMap.mem_ker]
  rfl

theorem vanishAt_rank {U : Submodule F (X → F)} [Module.Finite F U]
    {x : X} {s : X → F} (hs : s ∈ U) (hx : s x ≠ 0) :
    finrank F (vanishAt U x) + 1 = finrank F U := by
  let f := (LinearMap.proj x : (X → F) →ₗ[F] F).domRestrict U
  have he : (LinearMap.ker f).map U.subtype = vanishAt U x := by
    ext v
    rw [vanishAt_mem]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.prop,LinearMap.mem_ker.mp ha⟩
    · rintro ⟨hv,h⟩
      exact ⟨⟨v,hv⟩,LinearMap.mem_ker.mpr h,rfl⟩
  have hr : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨(a/s x) • (⟨s,hs⟩ : U),?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ a hx
  rw [← he,Submodule.finrank_map_subtype_eq,add_comm]
  have h := f.finrank_range_add_finrank_ker
  rwa [hr,finrank_top,finrank_self] at h

theorem space_rank_nonzero {U : Submodule F (X → F)} (hU : 0 < finrank F U) :
    ∃ s ∈ U, s ≠ 0 := by
  apply U.ne_bot_iff.mp
  rintro rfl
  simp at hU

theorem hopf_dimension (U V W : Submodule F (X → F))
    [Module.Finite F U] [Module.Finite F W]
    (hU : 0 < finrank F U) (hV : 0 < finrank F V)
    (hm : ∀ s ∈ U, ∀ t ∈ V, s*t ∈ W)
    (hn : ∀ s ∈ U, ∀ t ∈ V, s ≠ 0 → t ≠ 0 → s*t ≠ 0) :
    finrank F U + finrank F V ≤ finrank F W + 1 := by
  generalize hr : finrank F U = n at hU ⊢
  induction n using Nat.strong_induction_on generalizing U W with
  | ind n ih =>
    obtain ⟨s,hs,hs₀⟩ := space_rank_nonzero (U := U) (by omega)
    by_cases hn' : n = 1
    · let f := LinearMap.codRestrict W ((LinearMap.mulLeft F s).domRestrict V)
        (fun y => hm s hs y y.prop)
      have hf : Function.Injective f := by
        apply LinearMap.ker_eq_bot.mp
        apply LinearMap.ker_eq_bot'.mpr
        intro y hy
        apply Subtype.ext
        by_contra h
        exact hn s hs y y.prop hs₀ h (congrArg Subtype.val hy)
      have h := LinearMap.finrank_le_finrank_of_injective hf
      omega
    obtain ⟨t,ht,ht₀⟩ := space_rank_nonzero hV
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (hn s hs t ht hs₀ ht₀)
    change s x * t x ≠ 0 at hx
    have h₁ := vanishAt_rank hs (left_ne_zero_of_mul hx)
    have h₂ := vanishAt_rank (hm s hs t ht) (x := x) hx
    have : Module.Finite F (vanishAt U x) :=
      Submodule.finiteDimensional_of_le (show vanishAt U x ≤ U from inf_le_left)
    have : Module.Finite F (vanishAt W x) :=
      Submodule.finiteDimensional_of_le (show vanishAt W x ≤ W from inf_le_left)
    have hmn (a) (ha : a ∈ vanishAt U x) (b) (hb : b ∈ V) : a*b ∈ vanishAt W x :=
      vanishAt_mem.mpr ⟨hm a ha.1 b hb,by rw [Pi.mul_apply,(vanishAt_mem.mp ha).2,zero_mul]⟩
    have h := ih (finrank F (vanishAt U x)) (by omega) (vanishAt U x) (vanishAt W x)
      hmn (fun a ha b hb => hn a ha.1 b hb) rfl (by omega)
    omega

end
end Bogomolov
