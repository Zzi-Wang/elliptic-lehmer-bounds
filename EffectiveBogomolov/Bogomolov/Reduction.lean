import Bogomolov.Blocks
import Bogomolov.Tube
import Bogomolov.Functorial

/-! A conditional reduction, with all inputs to the calculation explicit.
This file does not construct the inputs on an abelian variety. -/
open MeasureTheory Set Filter Topology

namespace Bogomolov
noncomputable section

/-- Intersection polynomial evaluated at rational primitive approximations.
The primitive-class inequality is an input to this separate implication. -/
def PrimitiveApprox (p : ℝ → ℝ) : Prop :=
  ∃ (F : ℝ → ℝ → ℝ → ℝ) (x d : ℕ → ℚ) (x₀ d₀ : ℝ),
    Continuous (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2) ∧
    Tendsto (fun n => (x n : ℝ)) atTop (𝓝 x₀) ∧
    Tendsto (fun n => (d n : ℝ)) atTop (𝓝 d₀) ∧ d₀ ≠ 0 ∧
    (∀ n, ∀ b t : ℚ, x n + b*d n = 0 → F ((1/2:ℝ)^n) b t ≤ 0) ∧
    (∀ t, F 0 (-x₀/d₀) t = p t)

theorem PrimitiveApprox.nonpos {p : ℝ → ℝ} (h : PrimitiveApprox p) (t : ℝ) : p t ≤ 0 := by
  obtain ⟨F,x,d,x₀,d₀,hc,hx,hd,h₀,hp,eq⟩ := h
  rw [← eq t]
  exact primitive_limit F _ 0 (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hc x d x₀ d₀ hx hd h₀ hp t

/-- The intersection and differentiation inputs for a single real Hessian entry. -/
def BlockInputs {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g r D μ R u v t y : ℝ) : Prop :=
  ∃ (x : ι → ℝ) (a b e A G : ℝ) (odd : ℝ → ℝ),
    PrimitiveApprox (fun z => a + 2*z*b - z^2*e + odd z) ∧
    PrimitiveApprox (fun z => a + 2*z*b - z^2*e - odd z) ∧
    0 ≤ e ∧ -a ≤ 18*(24*g^3)*g*u*v*D^2*μ ∧
    b = -(2*D^2/r^2)*(∑ i ∈ s, w i * x i ^2) ∧
    e ≤ 2*g*v*D^2*A^2*G^2 ∧
    A^2 ≤ 4 / ((R^2+t*u)*(R^2+t*v)) ∧
    G^2 ≤ (2*g)^2 / (t*(R^2+t*u)*(R^2+t*v)) ∧
    |y| ≤ ∑ i ∈ s, w i * x i

/-- One test per place. The local hypotheses concern the actual distributions
and the ball incidence kernel, rather than a presumed total variation gap. -/
theorem test_from_incidence {X Z Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
    (ν : Measure X) (ρ : Measure Z) (P : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    (S : Set X) (hS : MeasurableSet S) (K : X → Z → ℝ)
    (hint : Integrable (Function.uncurry K) (ν.prod ρ)) (hn : ∀ x z, 0 ≤ K x z)
    {g d a : ℕ} (hg : 0 < g) (ha : 1 ≤ a) (dim : g = d+a)
    {δ : ℝ} (hd : 0 < δ)
    (lower : ∀ x ∈ S, (1/(36*δ))^d ≤ ∫ z, K x z ∂ρ)
    (upper : ∀ z, (∫ x, K x z ∂ν) ≤
      (1+1/(g:ℝ))^(2*g) * (1/(36*δ))^g * δ^a)
    (Y : Ω → X) (hY : Measurable Y)
    (M : Ω → ℝ) (hi : Integrable M P) (hm : ∀ x, 0 ≤ M x)
    (inclusion : ∀ x, M x ≤ (1/δ)/(36*Real.pi*(g:ℝ)^2) → Y x ∈ S)
    (moment : (∫ x, M x ∂P) ≤ (1/δ)/(36*Real.pi*(g:ℝ)^2)/4) :
    1 ≤ |(2*P.real (Y ⁻¹' S)-1)-(2*ν.real S-1)| := by
  have hq := periodic_tube ν ρ S hS K hint hn hg ha dim hd lower upper
  have hp := concentration P (Y ⁻¹' S) (hY hS) M hi hm _ (by positivity) inclusion moment
  exact test_gap hp hq le_rfl

/-- End-to-end analytic implication for one candidate obstruction.
The Stokes/heat identity, positive primitive approximations and local test
separation are explicit hypotheses, not constants in the environment. -/
theorem conditional_estimate {ι κ : Type*}
    (s : Finset ι) (w gap : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1) (sep : ∀ i ∈ s, 1 ≤ gap i)
    (J : Finset κ) (u v : κ → ℝ) (f : κ → ℝ → ℝ)
    {g r D μ R δ : ℝ} (hg : 1 ≤ g) (hr : 0 < r) (hrg : r ≤ g)
    (hD : 0 < D) (hm : 0 ≤ μ) (hR : 0 < R) (hd : 0 < δ)
    (radius : R^2 = (1/δ)/(36*Real.pi*g^2)/(16*g))
    (card : (J.card : ℝ) ≤ 2*g^2) (hu : ∀ j ∈ J, 0 < u j) (hv : ∀ j ∈ J, 0 < v j)
    (hf : ∀ j ∈ J, Measurable (f j))
    (flow : ∑ i ∈ s, w i * gap i ≤ 4 * (∑ j ∈ J, ∫ t in Ioi (0:ℝ), |f j t|))
    (blocks : ∀ j ∈ J, ∀ t : ℝ, 0 < t →
      BlockInputs s w g r D μ R (u j) (v j) t (f j t)) :
    baseConstant g / δ ≤ μ := by
  apply tube_to_height hm (by linarith) hd
  rw [← radius]
  have hsep : 1 ≤ ∑ i ∈ s, w i * gap i := by
    calc
      1 = ∑ i ∈ s, w i := mass.symm
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        le_mul_of_one_le_right (hw i hi) (sep i hi)
  apply (hsep.trans flow).trans
  apply sum_components J hm hg hR card u v hu hv f hf
  intro j hj t ht
  obtain ⟨x,a,b,e,A,G,odd,hp,hn,he,ha,hb,hE,hA,hG,hy⟩ := blocks j hj t ht
  exact block_from_signs s w x hw mass hg hr hrg hD hm (hu j hj) (hv j hj) hR ht
    odd hp.nonpos hn.nonpos he ha hb hE hA hG hy

end
end Bogomolov
