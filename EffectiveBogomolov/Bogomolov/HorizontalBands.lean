import Bogomolov.HorizontalConstant

/-! Keeping the small eigenvalue factors in the horizontal cost. -/
namespace Bogomolov
noncomputable section
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {g D t : ℝ}
    {i j : ι} {r : ℕ}

def bandMass (q : ι → ℝ) (i j : ι) (r : ℕ) (D z : ℝ) :=
  3*(q i)⁻¹ * bandDegree q D r i + 2*(q j)⁻¹ * bandDegree q D r j + z*D

def bandCostRate (q : ι → ℝ) (i j : ι) (z : ℝ) := 3*(q i)⁻¹ + 2*(q j)⁻¹ + z

omit [Fintype ι] in
theorem band_rate_le (hq : ∀ i, 0 < q i) (h₁ : q i ≤ 1) (hij : q i ≤ q j)
    {z : ℝ} (hz : z ≤ 1) : bandCostRate q i j z * q i ≤ 6 := by
  have hi := hq i
  have hj := hq j
  have h₂ : (q j)⁻¹ * q i ≤ 1 := by rw [inv_mul_le_iff₀ hj,mul_one];exact hij
  have h₃ : z * q i ≤ 1 := (mul_le_of_le_one_left hi.le hz).trans h₁
  unfold bandCostRate
  rw [add_mul,add_mul,mul_assoc,mul_assoc,inv_mul_cancel₀ hi.ne']
  linarith

theorem band_ratio_le (hq : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g)
    (hD : 0 < D) (hr : 0 < r) (i : ι) :
    (r:ℝ) * ((q i)⁻¹ * bandDegree q D r i) ≤ g*D := by
  have hi := hq i
  have hr' : 0 < (r:ℝ) := by positivity
  unfold bandDegree
  field_simp
  exact band_card q hn i

theorem band_mass_le (hq : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g)
    (hD : 0 < D) (hr : 0 < r) (i j : ι) {z : ℝ} (hz : (r:ℝ)*z ≤ 1) :
    (r:ℝ)*bandMass q i j r D z ≤ (5*g+1)*D := by
  unfold bandMass
  linarith only [band_ratio_le hq hn hD hr i,band_ratio_le hq hn hD hr j,
    mul_le_mul_of_nonneg_right hz hD.le]

theorem band_horizontal_bound (hq : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g)
    (h₁ : q i ≤ 1) (hij : q i ≤ q j) (hD : 0 < D)
    (hr : 0 < r) (hg : 2 ≤ g) (hrg : (r:ℝ)+1 ≤ g)
    {z : ℝ} (hz : 0 ≤ z) (hz' : (r:ℝ)*z ≤ 1) (ht : 0 ≤ t) :
    horizontalLeading r D (bandMass q i j r D z) (bandCostRate q i j z) t /
        ((q i)⁻¹^2 * (q j)⁻¹) ≤ 432*g^4*q i*q j*D^2*t := by
  have hi := hq i
  have hj := hq j
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr' : 0 < (r:ℝ) := by linarith
  have h₀ := bandDegree_pos q D _ hq hr' hD i
  have h₀' := bandDegree_pos q D _ hq hr' hD j
  have he : 0 ≤ bandMass q i j r D z := by unfold bandMass; positivity
  have hh : 0 ≤ bandCostRate q i j z := by unfold bandCostRate; positivity
  have h := horizontal_leading_bound r hr hg hrg hD he hh ht hi h₁
    (band_rate_le hq h₁ hij ((le_mul_of_one_le_left hz hr₁).trans hz'))
    (band_mass_le hq hn hD hr i j hz')
  rw [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow,inv_inv]
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos hi hj).le]

end
end Bogomolov

