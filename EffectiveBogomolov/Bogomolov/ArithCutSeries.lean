import Bogomolov.ArithGrowthProduct

/-! Filtration of arbitrary spaces of sections by divisibility after
multiplication by an auxiliary series. The successive residual spaces
are subspaces over the coefficient field of the hyperplane section. -/
namespace Bogomolov
open Module
noncomputable section
variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    {A B W V : Submodule K R} {g a b : R} {j k : ℕ}

def vanishingSpace (A B W V : Submodule K R) (g : R) (j k : ℕ) : Submodule K R where
  carrier := {a | a ∈ A ∧ ∀ b ∈ B, a*b ∈
    (W * V^k : Submodule K R).map (LinearMap.mulRight K (g^j))}
  zero_mem' := ⟨A.zero_mem,fun _ _ => by rw [zero_mul];exact Submodule.zero_mem _⟩
  add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1,fun z hz => by
    rw [add_mul];exact Submodule.add_mem _ (ha.2 _ hz) (hb.2 _ hz)⟩
  smul_mem' := fun c _ ha => ⟨A.smul_mem c ha.1,fun z hz => by
    rw [smul_mul_assoc];exact Submodule.smul_mem _ _ (ha.2 _ hz)⟩

theorem vanishingSpace_le (A B W V : Submodule K R) (g : R) (j k : ℕ) :
    vanishingSpace A B W V g j k ≤ A := fun _ h => h.1

theorem vanishingSpace_zero (h : A*B ≤ W*V^k) (g : R) :
    vanishingSpace A B W V g 0 k = A := by
  refine le_antisymm (vanishingSpace_le ..) (fun a ha => ⟨ha,fun b hb => ?_⟩)
  exact ⟨a*b,h (Submodule.mul_mem_mul ha hb),by rw [LinearMap.mulRight_apply,pow_zero,mul_one]⟩

theorem vanishingSpace_step (hg : g ∈ V) :
    vanishingSpace A B W V g (j+1) k ≤ vanishingSpace A B W V g j (k+1) := by
  intro a ha
  refine ⟨ha.1,fun b hb => ?_⟩
  obtain ⟨r,hr,he⟩ := ha.2 b hb
  refine ⟨r*g,?_,?_⟩
  · rw [pow_succ,← mul_assoc]
    exact Submodule.mul_mem_mul hr hg
  · rw [LinearMap.mulRight_apply,pow_succ'] at he
    rw [LinearMap.mulRight_apply,mul_assoc,he]

variable [IsDomain R]

theorem vanishingSpace_last [Module.Finite K W] (h : finrank K W < finrank K B)
    (g : R) (n : ℕ) : vanishingSpace A B W V g n 0 = ⊥ := by
  apply bot_unique
  intro a ha
  change a = 0
  by_contra hn
  have h₁ : B.map (LinearMap.mulLeft K a) ≤ W.map (LinearMap.mulRight K (g^n)) := by
    rintro _ ⟨b,hb,rfl⟩
    have he := ha.2 b hb
    rw [pow_zero,mul_one] at he
    exact he
  have hl := (Submodule.finrank_mono h₁).trans (Submodule.finrank_map_le _ _)
  rw [arith_map_rank_eq _ _ (show Function.Injective (LinearMap.mulLeft K a) from
    fun _ _ he => mul_left_cancel₀ hn he)] at hl
  exact h.not_ge hl

def divideLinear (K : Type*) [Field K] [Algebra K R] {g : R} (hg : g ≠ 0) : R →ₗ[K] R :=
  (LinearMap.exists_leftInverse_of_injective (LinearMap.mulRight K g)
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_right_cancel₀ hg h))).choose

theorem divideLinear_mul (K : Type*) [Field K] [Algebra K R] (hg : g ≠ 0) (r : R) :
    divideLinear K hg (r*g) = r :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (LinearMap.mulRight K g)
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_right_cancel₀ hg h))).choose_spec r

theorem vanishingSpace_coeff (hg : g ≠ 0) (ha : a ∈ vanishingSpace A B W V g j k)
    (hb : b ∈ B) :
    divideLinear K (pow_ne_zero j hg) (a*b) ∈ W*V^k ∧
      divideLinear K (pow_ne_zero j hg) (a*b) * g^j = a*b := by
  obtain ⟨r,hr,he⟩ := ha.2 _ hb
  rw [LinearMap.mulRight_apply] at he
  rw [← he,divideLinear_mul]
  exact ⟨hr,rfl⟩

def pencilResidue (e : R →ₐ[K] L) (hg : g ≠ 0) (j : ℕ) (b : R) : R →ₗ[K] L :=
  e.toLinearMap.comp ((divideLinear K (pow_ne_zero j hg)).comp (LinearMap.mulRight K b))

theorem pencilResidue_apply (e : R →ₐ[K] L) (hg : g ≠ 0) (j : ℕ) (b a : R) :
    pencilResidue e hg j b a = e (divideLinear K (pow_ne_zero j hg) (a*b)) := rfl

theorem pencilResidue_image (e : R →ₐ[K] L) (hg : g ≠ 0) (hb : b ∈ B) :
    (vanishingSpace A B W V g j k).map (pencilResidue e hg j b) ≤
      (W * V^k : Submodule K R).map e.toLinearMap := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,(vanishingSpace_coeff hg ha hb).1,rfl⟩

theorem pencilResidue_exchange (e : R →ₐ[K] L) (hg : g ≠ 0)
    (ha : a ∈ vanishingSpace A B W V g j k) {c : R} (hb : b ∈ B) (hc : c ∈ B) :
    pencilResidue e hg j b a * e c = pencilResidue e hg j c a * e b := by
  rw [pencilResidue_apply,pencilResidue_apply,← map_mul,← map_mul]
  congr 1
  apply mul_right_cancel₀ (pow_ne_zero j hg)
  rw [mul_right_comm _ c,mul_right_comm _ b,(vanishingSpace_coeff hg ha hb).2,
    (vanishingSpace_coeff hg ha hc).2,mul_right_comm]


theorem pencilResidue_kernel {e : R →ₐ[K] L} (hg : g ≠ 0)
    (hv : g ∈ V) (he : e g = 0) (hb : b ∈ B) (hb' : e b ≠ 0)
    (hc : (W*V^(k+1) : Submodule K R) ⊓ LinearMap.ker e.toLinearMap =
      (W*V^k : Submodule K R).map (LinearMap.mulRight K g)) :
    vanishingSpace A B W V g j (k+1) ⊓ LinearMap.ker (pencilResidue e hg j b) =
      vanishingSpace A B W V g (j+1) k := by
  apply le_antisymm
  · rintro a ⟨ha,hz⟩
    refine ⟨ha.1,fun c hc' => ?_⟩
    have h₀ : pencilResidue e hg j c a = 0 := by
      apply mul_right_cancel₀ hb'
      rw [← pencilResidue_exchange e hg ha hb hc',LinearMap.mem_ker.mp hz,zero_mul,zero_mul]
    have hm : divideLinear K (pow_ne_zero j hg) (a*c) ∈
        (W*V^(k+1) : Submodule K R) ⊓ LinearMap.ker e.toLinearMap :=
      ⟨(vanishingSpace_coeff hg ha hc').1,LinearMap.mem_ker.mpr h₀⟩
    rw [hc] at hm
    obtain ⟨r,hr,hr'⟩ := hm
    rw [LinearMap.mulRight_apply] at hr'
    refine ⟨r,hr,?_⟩
    rw [LinearMap.mulRight_apply,pow_succ',← mul_assoc,hr']
    exact (vanishingSpace_coeff hg ha hc').2
  · intro a ha
    refine ⟨vanishingSpace_step hv ha,LinearMap.mem_ker.mpr ?_⟩
    obtain ⟨r,_,hr⟩ := ha.2 b hb
    rw [LinearMap.mulRight_apply,pow_succ',← mul_assoc] at hr
    rw [pencilResidue_apply,← hr,divideLinear_mul,map_mul,he,mul_zero]

theorem pencilResidue_product (e : R →ₐ[K] L) (hg : g ≠ 0) (hb : b ∈ B) :
    (vanishingSpace A B W V g j k).map (pencilResidue e hg j b) * B.map e.toLinearMap ≤
      translatedSpace (e b) ((W * V^k : Submodule K R).map e.toLinearMap) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩
  rw [AlgHom.toLinearMap_apply,pencilResidue_exchange e hg ha hb hc,
    mul_comm (pencilResidue e hg j c a)]
  exact translated_mem (pencilResidue_image e hg hc ⟨a,ha,rfl⟩)

end
end Bogomolov
