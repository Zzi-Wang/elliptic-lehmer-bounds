import Bogomolov.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory
namespace Bogomolov
noncomputable section

/-- The observation event contains every sample whose squared displacement
is at most t. Here t is a squared radius. -/
theorem concentration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω) (hS : MeasurableSet S)
    (d : Ω → ℝ) (hi : Integrable d P) (hn : ∀ x, 0 ≤ d x)
    (t : ℝ) (ht : 0 < t) (hin : ∀ x, d x ≤ t → x ∈ S)
    (hm : (∫ x, d x ∂P) ≤ t/4) : 3/4 ≤ P.real S := by
  have hub : ∀ x, t ≤ d x + t * S.indicator (fun _ => (1:ℝ)) x := by
    intro x
    by_cases h : x ∈ S
    · simp [h, hn x]
    · have hlt := lt_of_not_ge (mt (hin x) h)
      simp [h, hlt.le]
  have hb := integral_mono (μ := P) (integrable_const t)
    (hi.add (((integrable_const (1:ℝ)).indicator hS).const_mul t)) hub
  simp only [Pi.add_apply] at hb
  rw [integral_add hi (((integrable_const (1:ℝ)).indicator hS).const_mul t),
      integral_const_mul, integral_const] at hb
  have htube : (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂P) = P.real S := integral_indicator_one hS
  rw [htube] at hb
  simp at hb
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- The tube-volume upper estimate at the scale fixed in Section 5. -/
theorem tube_small {a : ℕ} (ha : 1 ≤ a) {g δ : ℝ} (hg : 0 < g) (hd : 0 < δ) :
    Real.exp 2 * (Real.pi*g^2*((1/δ)/(36*Real.pi*g^2)))^a * δ^a ≤ 1/4 := by
  rw [mul_assoc, ← mul_pow]
  have hid : Real.pi*g^2*((1/δ)/(36*Real.pi*g^2))*δ = 1/36 := by field_simp
  rw [hid, show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  have h₁ : Real.exp 1 * Real.exp 1 ≤ 3*3 := by
    exact mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le
  have h₂ : (1/36:ℝ)^a ≤ 1/36 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/36) (by norm_num) ha).trans (by simp)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans (by norm_num)

/-- The measure part of the main theorem. The tube estimate and heat
upper bound remain inputs. The probability space can vary by place. -/
theorem lower_from_heat_and_tubes {ι : Type*} (s : Finset ι) (w q v : ι → ℝ)
    (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (S : ∀ i, Set (Ω i)) (d : ∀ i, Ω i → ℝ)
    {g μ δ : ℝ} {a : ℕ} (ha : 1 ≤ a) (hg : 0 < g) (hμ : 0 ≤ μ) (hd : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (hS : ∀ i ∈ s, MeasurableSet (S i))
    (hi : ∀ i ∈ s, Integrable (d i) (P i)) (hn : ∀ i ∈ s, ∀ x, 0 ≤ d i x)
    (hin : ∀ i ∈ s, ∀ x, d i x ≤ (1/δ)/(36*Real.pi*g^2) → x ∈ S i)
    (hm : ∀ i ∈ s, (∫ x, d i x ∂(P i)) ≤ (1/δ)/(36*Real.pi*g^2)/4)
    (tube : ∀ i ∈ s, q i ≤ Real.exp 2 *
      (Real.pi*g^2*((1/δ)/(36*Real.pi*g^2)))^a * δ^a)
    (test : ∀ i ∈ s, |(2*(P i).real (S i)-1)-(2*q i-1)| ≤ v i)
    (heat : ∑ i ∈ s, w i * v i ≤
      512*g^5 * (μ / ((1/δ)/(36*Real.pi*g^2)/(16*g))) ^ ((1:ℝ)/4)) :
    baseConstant g / δ ≤ μ := by
  apply tube_to_height hμ hg hd
  refine le_trans ?_ heat
  apply weighted_gap s w (fun i => (P i).real (S i)) q v hw mass _ _ test
  · intro i hi'
    exact concentration (P i) (S i) (hS i hi') (d i) (hi i hi') (hn i hi') _
      (by positivity) (hin i hi') (hm i hi')
  · exact fun i hi' => (tube i hi').trans (tube_small ha hg hd)

end
end Bogomolov
