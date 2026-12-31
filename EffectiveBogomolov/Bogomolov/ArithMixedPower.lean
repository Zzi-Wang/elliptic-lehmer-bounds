import Bogomolov.ArithGridPerturb
import Bogomolov.MixedDegree

/-! Strict positivity is removed by explicit binomial perturbation. -/
namespace Bogomolov
open Finset Filter Topology Real
noncomputable section

def normalizedPerturb (d : ℕ → ℤ) (a i : ℕ) :=
  (mixedPerturb d a i:ℝ) / (a:ℝ)^i

theorem normalizedPerturb_pos {d : ℕ → ℤ} (hn : ∀ i, 0 ≤ d i) (h₀ : 0 < d 0)
    {a : ℕ} (ha : 0 < a) (i : ℕ) : 0 < normalizedPerturb d a i := by
  have h : 0 < mixedPerturb d a i := by
    apply sum_pos'
    · intro k _
      exact mul_nonneg (by positivity) (hn k)
    · exact ⟨0,mem_range.mpr (by omega),by simpa using h₀⟩
  unfold normalizedPerturb
  positivity

theorem normalizedPerturb_logConcave {d : ℕ → ℤ} {a : ℕ} (ha : 0 < a) (i : ℕ)
    (hl : mixedPerturb d a i * mixedPerturb d a (i+2) ≤ mixedPerturb d a (i+1)^2) :
    normalizedPerturb d a i * normalizedPerturb d a (i+2) ≤
      normalizedPerturb d a (i+1)^2 := by
  unfold normalizedPerturb
  rw [div_mul_div_comm,div_pow,← pow_add,← pow_mul,show i+(i+2) = (i+1)*2 by omega]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem normalizedPerturb_eq (d : ℕ → ℤ) {a : ℕ} (ha : 0 < a) (i : ℕ) :
    normalizedPerturb d a i =
      ∑ k ∈ range (i+1), (i.choose k:ℝ)*(d k:ℝ)*((a:ℝ)⁻¹)^(i-k) := by
  rw [normalizedPerturb,mixedPerturb,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (a:ℝ)^i = (a:ℝ)^k * a^(i-k) := by rw [← pow_add,Nat.add_sub_of_le hki]
  push_cast
  rw [he,inv_pow]
  field_simp

theorem normalizedPerturb_limit (d : ℕ → ℤ) (i : ℕ) :
    Tendsto (fun a => normalizedPerturb d a i) atTop (𝓝 (d i:ℝ)) := by
  have h : Tendsto (fun a : ℕ => (a:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : (∑ k ∈ range (i+1), (i.choose k:ℝ)*(d k:ℝ)*0^(i-k)) = d i := by
    rw [sum_eq_single i]
    · simp
    · intro k hk hne
      rw [zero_pow (show i-k ≠ 0 by rw [mem_range] at hk;omega),mul_zero]
    · simp
  rw [← he]
  refine (tendsto_finsetSum _ (fun k _ => (h.pow (i-k)).const_mul
    ((i.choose k:ℝ) * (d k:ℝ)))).congr' ?_
  exact (eventually_gt_atTop 0).mono fun _ ha => (normalizedPerturb_eq d ha i).symm

theorem mixedPower_of_perturb {r : ℕ} {d : ℕ → ℤ} (hn : ∀ i, 0 ≤ d i) (h₀ : 0 < d 0)
    (hc : ∀ a : ℕ, 0 < a → ∀ j, j+2 ≤ r →
      mixedPerturb d a j * mixedPerturb d a (j+2) ≤ mixedPerturb d a (j+1)^2)
    (i : ℕ) (hi : i ≤ r) :
    (d i:ℝ) ≤ ((d 1:ℝ) / d 0)^i * d 0 := by
  have h₁ := (normalizedPerturb_limit d 1).div (normalizedPerturb_limit d 0)
    (show (d 0:ℝ) ≠ 0 by exact_mod_cast h₀.ne')
  apply le_of_tendsto_of_tendsto (normalizedPerturb_limit d i)
    ((h₁.pow i).mul (normalizedPerturb_limit d 0))
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact mixed_ratio_pow (normalizedPerturb d a)
    (fun j _ => normalizedPerturb_pos hn h₀ ha j)
    (fun j hj => normalizedPerturb_logConcave ha j (hc a ha j hj)) i hi

end
end Bogomolov
