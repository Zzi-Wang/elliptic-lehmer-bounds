import Bogomolov.MetricCube
import Bogomolov.MetricNormalize

/-! The addition identity in arbitrary local frames. The normalization
constant is exactly the Green function at the chosen origin vector. -/

namespace Bogomolov
noncomputable section
variable {I K A : Type*} [Field K] [Fintype I] [IsAlgClosed K] [AddCommGroup A]
    {P : A → I → K} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I K m)
    (hQ : Q.represents P)

include hQ

theorem PolarizedModel.green_addition (x y : A) :
    ∃ c : K, c ≠ 0 ∧ H.rigidAddition.act (segre P x y) =
      c • segre P (x+y) (x-y) ∧ ∀ v : AbsoluteValue K ℝ,
      Real.log (v c) + (Q.green v (P (x+y)) + Q.green v (P (x-y))) =
        2 * (Q.green v (P x) + Q.green v (P y) - Q.green v (P 0)) := by
  obtain ⟨a,ha,hR⟩ := Q.rigid_adjust hQ
  obtain ⟨c,hc,he,h⟩ := H.local_parallelogram _ hR x y
  refine ⟨c,hc,he,fun v => ?_⟩
  have h₀ := (Q.adjust a).green_origin hR v
  have h' := h v
  simp_rw [fun z => Q.adjust_green ha v (Q.valid_of_represents hQ z)] at h₀ h'
  linarith

theorem PolarizedModel.green_frames (x y : A)
    {X Y U V : I → K} {a b p q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hX : X = a • P x) (hY : Y = b • P y) (hU : U = p • P (x+y)) (hV : V = q • P (x-y)) :
    ∃ c : K, c ≠ 0 ∧ H.rigidAddition.act (boxCoords X Y) = c • boxCoords U V ∧
      ∀ v : AbsoluteValue K ℝ, Real.log (v c) + (Q.green v U + Q.green v V) =
        2 * (Q.green v X + Q.green v Y - Q.green v (P 0)) := by
  obtain ⟨c,hc,he,h⟩ := H.green_addition Q hQ x y
  change H.rigidAddition.act (boxCoords (P x) (P y)) =
    c • boxCoords (P (x+y)) (P (x-y)) at he
  have hab := mul_ne_zero ha hb
  have hpq := mul_ne_zero hp hq
  have hn := mul_ne_zero (pow_ne_zero 2 hab) hc
  refine ⟨_,div_ne_zero hn hpq,?_,fun v => ?_⟩
  · rw [hX,hY,hU,hV,boxCoords_scale,boxCoords_scale,H.rigidAddition.scale,he,
      smul_smul,smul_smul,div_mul_cancel₀ _ hpq]
  · rw [hX,hY,hU,hV,Q.green_scale v (Q.valid_of_represents hQ _) hp,
      Q.green_scale v (Q.valid_of_represents hQ _) hq,Q.green_scale v (Q.valid_of_represents hQ _) ha,
      Q.green_scale v (Q.valid_of_represents hQ _) hb,map_div₀,Real.log_div
        (v.ne_zero_iff.mpr hn) (v.ne_zero_iff.mpr hpq),map_mul,
      Real.log_mul (v.ne_zero_iff.mpr (pow_ne_zero 2 hab)) (v.ne_zero_iff.mpr hc),
      map_pow,Real.log_pow,map_mul,map_mul,Real.log_mul (v.ne_zero_iff.mpr ha)
        (v.ne_zero_iff.mpr hb),Real.log_mul (v.ne_zero_iff.mpr hp) (v.ne_zero_iff.mpr hq)]
    push_cast
    linarith [h v]

end
end Bogomolov
