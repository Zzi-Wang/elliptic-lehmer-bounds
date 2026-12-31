import Bogomolov.ArithPencilRank

/-! Negative twists of finite-dimensional series in a field, expressed
as spaces of multipliers. -/
namespace Bogomolov
open Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V W B : Submodule K L} {x y : L} {m s n : ℕ}

def seriesColon (W B : Submodule K L) : Submodule K L where
  carrier := {x | ∀ b ∈ B, x * b ∈ W}
  zero_mem' := fun _ _ => by rw [zero_mul]; exact W.zero_mem
  add_mem' := fun hx hy b hb => by rw [add_mul];exact W.add_mem (hx b hb) (hy b hb)
  smul_mem' := fun c _ hx b hb => by rw [smul_mul_assoc];exact W.smul_mem _ (hx b hb)

theorem seriesColon_mem :
    x ∈ seriesColon W B ↔ ∀ b ∈ B, x*b ∈ W := Iff.rfl

theorem seriesColon_mul {x : L} (hx : x ∈ seriesColon W B) {b : L} (hb : b ∈ B) :
    x*b ∈ W := hx b hb

theorem seriesColon_finite [Module.Finite K W] (hb : B ≠ ⊥) :
    Module.Finite K (seriesColon W B) := by
  obtain ⟨b,hb,hb'⟩ := B.ne_bot_iff.mp hb
  let f := LinearMap.codRestrict W ((LinearMap.mulRight K b).domRestrict (seriesColon W B))
    (fun z => seriesColon_mul z.prop hb)
  exact Module.Finite.of_injective f (fun _ _ h =>
    Subtype.ext (mul_right_cancel₀ hb' (congrArg Subtype.val h)))

theorem seriesColon_rank_le [Module.Finite K W] (hb : B ≠ ⊥) :
    finrank K (seriesColon W B) ≤ finrank K W := by
  obtain ⟨b,hb,hb'⟩ := B.ne_bot_iff.mp hb
  let f := LinearMap.codRestrict W ((LinearMap.mulRight K b).domRestrict (seriesColon W B))
    (fun z => seriesColon_mul z.prop hb)
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun _ _ h => Subtype.ext (mul_right_cancel₀ hb' (congrArg Subtype.val h)))

theorem seriesColon_bot [Module.Finite K W] (h : finrank K W < finrank K B) :
    seriesColon W B = ⊥ := by
  apply bot_unique
  intro a ha
  change a = 0
  by_contra hn
  have hle : B.map (LinearMap.mulLeft K a) ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact seriesColon_mul ha hx
  have hr := Submodule.finrank_mono hle
  rw [arith_map_rank_eq _ _ (show Function.Injective (LinearMap.mulLeft K a) from
    fun _ _ he => mul_left_cancel₀ hn he)] at hr
  exact h.not_ge hr

theorem seriesColon_curry :
    x ∈ seriesColon W (B*V) ↔ ∀ y ∈ V, x*y ∈ seriesColon W B := by
  constructor
  · intro h y hy b hb
    rw [mul_assoc,mul_comm y b]
    exact seriesColon_mul h (Submodule.mul_mem_mul hb hy)
  · intro h z hz
    refine Submodule.mul_induction_on (C := fun z => x*z ∈ W) hz ?_ ?_
    · intro a ha b hb
      rw [mul_comm a b,← mul_assoc]
      exact seriesColon_mul (h b hb) ha
    · intro a b ha hb
      rw [mul_add]
      exact W.add_mem ha hb

theorem biSpace_succ (U V : Submodule K L) (m n : ℕ) :
    biSpace U V (m,n+1) = biSpace U V (m,n) * V := by
  change U^m * V^(n+1) = U^m * V^n * V
  rw [pow_succ,mul_assoc]

theorem seriesColon_step (hx : x ∈ seriesColon W (biSpace U V (s,n+1))) (hy : y ∈ V) :
    x*y ∈ seriesColon W (biSpace U V (s,n)) := by
  rw [biSpace_succ,seriesColon_curry] at hx
  exact hx y hy

theorem seriesColon_start (U V : Submodule K L) (m s : ℕ) :
    biSpace U V (m,s) ≤ seriesColon (biSpace U V (m+s,s)) (biSpace U V (s,0)) := by
  intro a ha b hb
  have hh := biSpace_mul_mem (U := U) (V := V) (k := (m,s)) (l := (s,0)) ha hb
  rw [show (m,s)+(s,0) = ((m+s,s) : Grid) by simp] at hh
  exact hh

end
end Bogomolov

