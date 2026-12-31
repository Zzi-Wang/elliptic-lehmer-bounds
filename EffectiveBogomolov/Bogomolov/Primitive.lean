import Bogomolov.Geometry

/-! Limiting and primitive steps in §§3 and 8.
The rational arithmetic Hodge inequality is an explicit input. -/
open Filter Topology
namespace Bogomolov
noncomputable section

theorem primitive_correction {x d : ℚ} (hd : d ≠ 0) :
    x + (-x / d) * d = 0 := by rw [div_mul_cancel₀ _ hd]; ring

/-- Rational primitive tests suffice even when the limiting polarization
is only nef. P is the parameter space of all varying coefficients, and
F evaluates the intersection at coefficients (p, correction, test). -/
theorem primitive_limit {P : Type*} [TopologicalSpace P]
    (F : P → ℝ → ℝ → ℝ) (p : ℕ → P) (p₀ : P) (hp : Tendsto p atTop (𝓝 p₀))
    (hc : Continuous (fun z : P × ℝ × ℝ => F z.1 z.2.1 z.2.2))
    (x d : ℕ → ℚ) (x₀ d₀ : ℝ)
    (hx : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 x₀))
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 d₀)) (h₀ : d₀ ≠ 0)
    (primitive : ∀ n, ∀ b t : ℚ, x n + b * d n = 0 → F (p n) b t ≤ 0)
    (t : ℝ) : F p₀ (-x₀/d₀) t ≤ 0 := by
  have hc' : Continuous (fun y : ℝ => F p₀ (-x₀/d₀) y) :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine Rat.denseRange_cast.induction_on
    (p := fun y : ℝ => F p₀ (-x₀/d₀) y ≤ 0) t (isClosed_le hc' continuous_const) ?_
  intro r
  have hb : Tendsto (fun n => ((-x n / d n : ℚ) : ℝ)) atTop (𝓝 (-x₀/d₀)) := by
    simp only [Rat.cast_div, Rat.cast_neg]
    exact hx.neg.div hd h₀
  have ht : Tendsto (fun n => (p n, ((-x n / d n : ℚ) : ℝ), (r : ℝ)))
      atTop (𝓝 (p₀,-x₀/d₀,(r:ℝ))) := hp.prodMk_nhds (hb.prodMk_nhds tendsto_const_nhds)
  apply le_of_tendsto (hc.continuousAt.tendsto.comp ht)
  filter_upwards [hd.eventually_ne h₀] with n hn
  exact primitive n _ r (primitive_correction (by exact_mod_cast hn))

/-- Averaging the two signs removes the odd terms before the
discriminant inequality. No strict positivity of the energy is needed. -/
theorem signs {a b e : ℝ} (odd : ℝ → ℝ)
    (plus : ∀ t, a + 2*t*b - t^2*e + odd t ≤ 0)
    (minus : ∀ t, a + 2*t*b - t^2*e - odd t ≤ 0) :
    ∀ t, a + 2*t*b - t^2*e ≤ 0 := by
  intro t
  linarith [plus t, minus t]

theorem conormal_test {a b e H D Γ j r m δ : ℝ}
    (H0 : 0 ≤ H) (D0 : 0 < D) (Γ0 : 0 ≤ Γ) (j0 : 0 < j) (r0 : 0 < r)
    (m0 : 0 < m) (δ0 : 0 < δ) (e0 : 0 ≤ e)
    (index : ∀ t : ℝ, a + 2*t*b - t^2*e ≤ 0)
    (ha : -a ≤ 12*D*H) (hb : (2*D^2*δ^2)/(r^2*m) ≤ |b|)
    (he : e ≤ 16*j*D*Γ) :
    δ^4 * D^2 / (48*j*r^4*m^2) ≤ H * Γ ∧ 0 < Γ := by
  have aux := (pow_le_pow_left₀ (by positivity) hb 2).trans
    (le_trans (sq_abs b).le ((quadratic index e0).trans (mul_le_mul ha he e0 (by positivity))))
  have res : δ^4 * D^2 / (48*j*r^4*m^2) ≤ H * Γ := by
    field_simp at aux ⊢
    nlinarith
  refine ⟨res, lt_of_le_of_ne Γ0 ?_⟩
  intro h
  rw [← h, mul_zero] at res
  exact (not_lt.mpr res) (by positivity)

end
end Bogomolov
