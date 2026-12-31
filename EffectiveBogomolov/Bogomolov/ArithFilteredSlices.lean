import Bogomolov.ArithPowerOrder

/-! A filtration by the generic pencil on an arbitrary subspace of
a homogeneous component. The terminal loss is bounded by the rank
of a single component, independent of the varying degree. -/
namespace Bogomolov
open Module Finset
noncomputable section
variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    {M U : Submodule K R} {e : R →ₐ[K] L} {g : R} {N n j : ℕ}

def slices (M U : Submodule K R) (g : R) (n j : ℕ) :=
  (U^(n-j) : Submodule K R) ⊓ M.comap (LinearMap.mulRight K (g^j))

theorem slices_mem {z : R} :
    z ∈ slices M U g n j ↔ z ∈ U^(n-j) ∧ z*g^j ∈ M := Iff.rfl

theorem slices_zero (g : R) (hm : M ≤ U^n) : slices M U g n 0 = M := by
  ext z
  rw [slices_mem,Nat.sub_zero,pow_zero,mul_one]
  exact and_iff_right_of_imp (fun h => hm h)

theorem slices_le (M U : Submodule K R) (g : R) (n j : ℕ) :
    slices M U g n j ≤ U^(n-j) := inf_le_left

def SliceKernel (U : Submodule K R) (e : R →ₐ[K] L) (g : R) (N : ℕ) : Prop :=
  ∀ k ≥ N, (U^(k+1) : Submodule K R) ⊓ LinearMap.ker e.toLinearMap =
    (U^k : Submodule K R).map (LinearMap.mulRight K g)

theorem SliceKernel.step (h : SliceKernel U e g N) (M : Submodule K R)
    (hg : g ∈ U) (he : e g = 0) (hj : j < n-N) :
    slices M U g n j ⊓ LinearMap.ker e.toLinearMap =
      (slices M U g n (j+1)).map (LinearMap.mulRight K g) := by
  have h₀ : n-j = n-(j+1)+1 := by omega
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    obtain ⟨hu,hm⟩ := slices_mem.mp hz
    rw [h₀] at hu
    have h₁ : z ∈ (U^(n-(j+1)) : Submodule K R).map (LinearMap.mulRight K g) := by
      rw [← h _ (by omega)]
      exact ⟨hu,hz'⟩
    obtain ⟨y,hy,rfl⟩ := h₁
    refine ⟨y,slices_mem.mpr ⟨hy,?_⟩,rfl⟩
    rw [pow_succ',← mul_assoc]
    exact hm
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hu,hm⟩ := slices_mem.mp hy
    rw [LinearMap.mulRight_apply]
    refine ⟨slices_mem.mpr ⟨?_,?_⟩,?_⟩
    · rw [h₀,pow_succ]
      exact Submodule.mul_mem_mul hu hg
    · rw [mul_assoc,← pow_succ']
      exact hm
    · change e (y*g) = 0
      rw [map_mul,he,mul_zero]

theorem slice_finite (hu : U.FG) (M : Submodule K R) (g : R) (n j : ℕ) :
    Module.Finite K (slices M U g n j) := by
  have : Module.Finite K ↥(U^(n-j) : Submodule K R) := Module.Finite.iff_fg.mpr (hu.pow _)
  exact Submodule.finiteDimensional_of_le (slices_le _ _ _ _ _)

variable [IsDomain R]

theorem power_rank_monotone (hu : U.FG) (hg : g ∈ U) (hg' : g ≠ 0) :
    Monotone (fun n : ℕ => finrank K ↥(U^n : Submodule K R)) := by
  apply monotone_nat_of_le_succ
  intro m
  have : Module.Finite K ↥(U^(m+1) : Submodule K R) := Module.Finite.iff_fg.mpr (hu.pow _)
  have hi : Function.Injective (LinearMap.mulRight K g) := fun _ _ h => mul_right_cancel₀ hg' h
  have hl : (U^m : Submodule K R).map (LinearMap.mulRight K g) ≤ U^(m+1) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pow_succ]
    exact Submodule.mul_mem_mul hx hg
  have hr := Submodule.finrank_mono hl
  rwa [arith_map_rank_eq _ _ hi] at hr

theorem SliceKernel.rank_estimate (h : SliceKernel U e g N)
    (hu : U.FG) (hg : g ∈ U) (hg' : g ≠ 0) (he : e g = 0) (hm : M ≤ U^n) :
    finrank K M ≤ (∑ j ∈ range (n-N), finrank K ((slices M U g n j).map e.toLinearMap)) +
      finrank K ↥(U^N : Submodule K R) := by
  have hi : Function.Injective (LinearMap.mulRight K g) := fun _ _ h => mul_right_cancel₀ hg' h
  have h₁ (l : ℕ) (hl : l ≤ n-N) :
      finrank K M = (∑ j ∈ range l, finrank K ((slices M U g n j).map e.toLinearMap)) +
        finrank K (slices M U g n l) := by
    induction l with
    | zero => rw [slices_zero g hm,sum_range_zero,zero_add]
    | succ l ih =>
      have := slice_finite hu M g n l
      have hr := arith_map_rank e.toLinearMap (slices M U g n l)
      rw [h.step M hg he hl,arith_map_rank_eq _ _ hi] at hr
      rw [sum_range_succ,add_assoc,hr,← ih (by omega)]
  have : Module.Finite K ↥(U^(n-(n-N)) : Submodule K R) :=
    Module.Finite.iff_fg.mpr (hu.pow _)
  rw [h₁ _ le_rfl]
  exact Nat.add_le_add_left (Submodule.finrank_mono (slices_le ..) |>.trans
    (power_rank_monotone hu hg hg' (by omega))) _

end
end Bogomolov
