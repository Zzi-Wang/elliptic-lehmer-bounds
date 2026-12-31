import Bogomolov.Heat
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
namespace Bogomolov
noncomputable section

/-- A nonnegative incidence kernel may count multiple sheets.
The mean over centres is computed before discarding multiplicities. -/
theorem incidence_bound {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) (ρ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (S : Set X) (hS : MeasurableSet S) (K : X → Z → ℝ)
    (hint : Integrable (Function.uncurry K) (ν.prod ρ)) (hn : ∀ x z, 0 ≤ K x z)
    {M B : ℝ} (hM : 0 < M) (lower : ∀ x ∈ S, M ≤ ∫ z, K x z ∂ρ)
    (upper : ∀ z, (∫ x, K x z ∂ν) ≤ B) : ν.real S ≤ B/M := by
  have h₁ : (fun x => M * S.indicator (fun _ => (1:ℝ)) x) ≤
      (fun x => ∫ z, K x z ∂ρ) := by
    intro x
    by_cases hx : x ∈ S
    · simpa [hx] using lower x hx
    · simpa [hx] using integral_nonneg (μ := ρ) (f := K x) (hn x)
  have h₂ := integral_mono (((integrable_const (1:ℝ)).indicator hS).const_mul M)
    hint.integral_prod_left h₁
  have h₃ := integral_mono hint.integral_prod_right (integrable_const B) upper
  simp only [Function.uncurry_apply_pair] at h₂ h₃
  have hr : (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂ν) = ν.real S :=
    integral_indicator_one hS
  rw [integral_const_mul, hr, integral_integral_swap hint] at h₂
  rw [integral_const] at h₃
  simp only [probReal_univ, one_smul] at h₃
  rw [le_div_iff₀ hM, mul_comm]
  exact h₂.trans h₃

/-- Loss from expanding a ball of radius gt to radius (g+1)t. -/
theorem expansion {g : ℕ} (hg : 0 < g) :
    (1+1/(g:ℝ))^(2*g) ≤ Real.exp 2 := by
  have ha : (1+1/(g:ℝ)) ≤ Real.exp (1/g) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h := pow_le_pow_left₀ (by positivity) ha (2*g)
  rw [← Real.exp_natCast_mul, show ((2*g:ℕ):ℝ) * (1/(g:ℝ)) = 2 by push_cast; field_simp] at h
  exact h

/-- After measuring both volumes in units of the smaller complex ball,
the extra codimension contributes exactly a factors of π g² t². -/
theorem periodic_tube {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) (ρ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (S : Set X) (hS : MeasurableSet S) (K : X → Z → ℝ)
    (hint : Integrable (Function.uncurry K) (ν.prod ρ)) (hn : ∀ x z, 0 ≤ K x z)
    {g d a : ℕ} (hg : 0 < g) (ha : 1 ≤ a) (dim : g = d+a)
    {δ : ℝ} (hd : 0 < δ)
    (lower : ∀ x ∈ S, (1/(36*δ))^d ≤ ∫ z, K x z ∂ρ)
    (upper : ∀ z, (∫ x, K x z ∂ν) ≤
      (1+1/(g:ℝ))^(2*g) * (1/(36*δ))^g * δ^a) : ν.real S ≤ 1/4 := by
  refine (incidence_bound ν ρ S hS K hint hn (by positivity) lower upper).trans ?_
  let u := 1/(36*δ)
  have hu : 0 < u := by unfold u; positivity
  have hv : Real.pi*(g:ℝ)^2*((1/δ)/(36*Real.pi*(g:ℝ)^2)) = u := by
    unfold u
    field_simp
  have hs := tube_small ha (by positivity : 0 < (g:ℝ)) hd
  rw [hv] at hs
  calc
    _ = (1+1/(g:ℝ))^(2*g) * u^a * δ^a := by
      change _ * u^g * δ^a / u^d = _
      rw [show u^g = u^d * u^a by rw [dim, pow_add]]
      field_simp
    _ ≤ _ := le_trans (by gcongr; exact expansion hg) hs

end
end Bogomolov
