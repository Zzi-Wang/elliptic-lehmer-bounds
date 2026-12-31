import Bogomolov.MetricCutRank

/-! Polarization of real rank-one tests. Only traces against
symmetric operators occur, so the same argument works for a
general tensor without assuming symmetry of the test itself. -/

open Set Module LinearMap MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (L : Module.End ℝ E)
    (hL : GeoLeviOperator (geoImag H.toKummerPresentation e) L)

omit [MeasurableSpace E] [BorelSpace E] in
theorem metricRank_polarization (B : Module.End ℝ E) (hB : B.IsSymmetric) (u v : E) (c : ℝ) :
    trace ℝ E (B * ((c/4) • rankOne ℝ (u+v) (u+v) + (-c/4) • rankOne ℝ (u-v) (u-v)).toLinearMap) =
      trace ℝ E (B * (c • rankOne ℝ u v).toLinearMap) := by
  rw [ContinuousLinearMap.toLinearMap_add,mul_add,map_add]
  simp only [ContinuousLinearMap.toLinearMap_smul,mul_smul_comm,map_smul,smul_eq_mul,
    metricTrace_rankOne]
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [← hB u v,real_inner_comm v (B u)]
  ring

include hL in
theorem metricCutControlled_tensor (u v : E) {F : E → ℝ} (hf : Continuous F)
    (hp : ∀ z ∈ geoPeriods H e, ∀ x, F (z+x) = F x) :
    MetricCutControlled H e L (fun x => F x • rankOne ℝ u v) := by
  have h := metricCutControlled_rank H e L (u+v) (hf.div_const 4) (fun _ hz x => by rw [hp _ hz])
  have h' := metricCutControlled_rank H e L (u-v) (hf.neg.div_const 4)
    (fun _ hz x => by dsimp; rw [hp _ hz])
  refine (h.add h' ((hf.div_const 4).smul continuous_const)
    ((hf.neg.div_const 4).smul continuous_const)).congr hL ?_
  exact fun B hB x => metricRank_polarization B hB u v (F x)

end
end Bogomolov
