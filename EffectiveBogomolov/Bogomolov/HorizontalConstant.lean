import Bogomolov.HorizontalLimit
import Bogomolov.SpectralBlock

/-! Constants for the horizontal estimate. The curve case uses the
direct surface bound, without a preliminary hyperplane slice. -/
namespace Bogomolov
noncomputable section

theorem horizontal_numeric (g : ℝ) (r : ℕ) (hr : 0 < r) (hg : 2 ≤ g)
    (hrg : (r:ℝ)+1 ≤ g) :
    (if r-1 = 0 then (24:ℝ) else 12*(7+5*g)) * (5*g+1)^2 ≤ 432*g^4*(r:ℝ)^2 := by
  have hg' : 0 < g := by linarith
  have hb : 5*g+1 ≤ 6*g := by linarith
  split
  · rename_i h
    rw [show r = 1 by omega,Nat.cast_one,one_pow,mul_one]
    calc
      _ ≤ 24*(6*g)^2 := by gcongr
      _ = 432*2*g^2 := by ring
      _ ≤ 432*g^2*g^2 := by
        have : (2:ℝ) ≤ g^2 := by nlinarith
        gcongr
      _ = _ := by ring
  · rename_i h
    have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
    have hc : 7+5*g ≤ 8*g := by linarith
    have hd : 8 ≤ g*(r:ℝ)^2 :=
      (show (8:ℝ) = 2*2^2 by norm_num).trans_le (by gcongr)
    calc
      _ ≤ 12*(8*g)*(6*g)^2 := by gcongr
      _ = 432*g^3*8 := by ring
      _ ≤ 432*g^3*(g*(r:ℝ)^2) := by gcongr
      _ = _ := by ring

theorem horizontal_cost_coefficient (r : ℕ) {D E h g q : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hh : 0 ≤ h) (hq' : q ≤ 1)
    (h₁ : h*q ≤ 6) (h₂ : (r:ℝ)*E ≤ (5*g+1)*D) :
    0 ≤ (if r-1 = 0 then 4*h else 12*(h+(r:ℝ)*E/D)) ∧
    (if r-1 = 0 then 4*h else 12*(h+(r:ℝ)*E/D))*q ≤
      (if r-1 = 0 then (24:ℝ) else 12*(7+5*g)) := by
  split
  · exact ⟨by positivity,by linarith⟩
  · have hb := (div_le_iff₀ hD).mpr h₂
    have he := mul_le_of_le_one_right (by positivity : 0 ≤ (r:ℝ)*E/D) hq'
    exact ⟨by positivity,by linarith⟩

theorem horizontal_leading_bound (r : ℕ) {D E h t g q : ℝ}
    (hr : 0 < r) (hg : 2 ≤ g) (hrg : (r:ℝ)+1 ≤ g)
    (hD : 0 < D) (hE : 0 ≤ E) (hh : 0 ≤ h) (ht : 0 ≤ t) (hq : 0 < q) (hq' : q ≤ 1)
    (h₁ : h*q ≤ 6) (h₂ : (r:ℝ)*E ≤ (5*g+1)*D) :
    horizontalLeading r D E h t * q ≤ 432*g^4*D^2*t := by
  have hg' : 0 < g := by linarith
  obtain ⟨hp,hc⟩ := horizontal_cost_coefficient r hD hE hh hq' h₁ h₂
  let c := if r-1 = 0 then 4*h else 12*(h+(r:ℝ)*E/D)
  have hp' : 0 ≤ c*q := mul_nonneg hp hq.le
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  rw [horizontalLeading_formula]
  calc
    _ = c*q*((r:ℝ)*E)^2*t := by unfold c; ring
    _ ≤ c*q*((5*g+1)*D)^2*t := by gcongr
    _ ≤ (if r-1 = 0 then (24:ℝ) else 12*(7+5*g))*((5*g+1)*D)^2*t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ht
    _ ≤ 432*g^4*(r:ℝ)^2*D^2*t := by
      rw [mul_pow (5*g+1),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (horizontal_numeric g r hr hg hrg) (sq_nonneg _)) ht
    _ = _ := by ring

end
end Bogomolov

