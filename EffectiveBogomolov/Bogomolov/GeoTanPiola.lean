import Bogomolov.GeoTanRows

/-! Algebraic cancellation in the Piola identity. Terms involving a
second derivative cancel in pairs under the transposition of the
two derivative directions. -/
namespace Bogomolov
open Set Matrix Equiv
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)

def geoPiolaTail (M : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ) (j : ι) (σ : Perm ι) :=
  ((σ.sign:ℤ):ℝ) * ((∏ k ∈ (Finset.univ.erase i).erase j, M k (σ k)) * H j (σ i) (σ j))

theorem geo_piola_cancel (M : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ)
    (hs : ∀ j a b, H j a b = H j b a) (j : ι) (hj : j ≠ i) :
    ∑ σ, geoPiolaTail i M H j σ = 0 := by
  let p := Equiv.mulRight (swap i j)
  have hp (σ) : geoPiolaTail i M H j (p σ) = -geoPiolaTail i M H j σ := by
    have he : (∏ k ∈ (Finset.univ.erase i).erase j, M k ((p σ) k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, M k (σ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      obtain ⟨hj',hi'⟩ := Finset.mem_erase.mp hk
      change M k (σ (swap i j k)) = _
      rw [swap_apply_of_ne_of_ne (Finset.mem_erase.mp hi').1 hj']
    rw [geoPiolaTail,geoPiolaTail,he]
    rw [show p σ = σ * swap i j from rfl,Perm.sign_mul,Perm.sign_swap hj.symm,
      Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right,hs j (σ j) (σ i)]
    simp
  have h := Equiv.sum_comp p (geoPiolaTail i M H j)
  simp only [hp,Finset.sum_neg_distrib] at h
  linarith

theorem geo_piola_algebra (M : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ)
    (hs : ∀ j a b, H j a b = H j b a) (u : ι → ℝ) (c : ℝ) :
    (∑ σ : Perm ι, ((σ.sign:ℤ):ℝ) *
      (u (σ i) * (∏ k ∈ Finset.univ.erase i, M k (σ k)) +
        c * ∑ j ∈ Finset.univ.erase i, (∏ k ∈ (Finset.univ.erase i).erase j, M k (σ k)) *
          H j (σ i) (σ j))) = (M.updateRow i u).det := by
  simp only [mul_add,Finset.sum_add_distrib]
  have h₁ (σ : Perm ι) :
      ∏ k, (M.updateRow i u) k (σ k) = u (σ i) * ∏ k ∈ Finset.univ.erase i, M k (σ k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Matrix.updateRow_self]
    exact congrArg (u (σ i) * ·) (Finset.prod_congr rfl fun k hk => by
      rw [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1])
  have h₂ : ∑ σ : Perm ι, c * ∑ j ∈ Finset.univ.erase i, geoPiolaTail i M H j σ = 0 := by
    rw [← Finset.mul_sum,Finset.sum_comm]
    have h₃ : (∑ j ∈ Finset.univ.erase i, ∑ σ, geoPiolaTail i M H j σ) = 0 :=
      Finset.sum_eq_zero fun j hj => geo_piola_cancel _ M H hs j (Finset.mem_erase.mp hj).1
    rw [h₃,mul_zero]
  rw [← Matrix.det_transpose,Matrix.det_apply']
  simp only [Matrix.transpose_apply,h₁,add_eq_left]
  refine Eq.trans ?_ h₂
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [geoPiolaTail,← Finset.mul_sum]
    ring

end
end Bogomolov