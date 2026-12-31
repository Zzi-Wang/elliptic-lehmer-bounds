import Bogomolov.GeoTanPLPeriod

/-! Quadratic growth away from the zero set of a nonnegative
periodic C² function. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
noncomputable section
variable {I A E V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {g : E → ℝ}

theorem geo_periodic_bound {f : E → V} (hf : Continuous f)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, f (z+x) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  have _ := FiniteDimensional.proper_real E
  obtain ⟨C,hC⟩ := (geoCell_bounded D e).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  obtain ⟨u,hu,_⟩ := geoCell_unique D e x
  rw [← hp _ u.prop x]
  exact (hC _ (subset_closure hu)).trans (le_max_left _ _)

theorem geo_periodic_quadratic (hg : ContDiff ℝ 2 g) (h₀ : ∀ x, 0 ≤ g x)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, g z = 0 → ∀ x, g x ≤ C * ‖x-z‖^2 := by
  have hd := hg.differentiable (by norm_num)
  have hd' := hg.fderiv_right (m := 1) (by norm_num)
  obtain ⟨C,hC,hb⟩ := geo_periodic_bound D e (hd'.continuous_fderiv one_ne_zero)
    (geo_fderiv_periodic (hd'.differentiable one_ne_zero) (geo_fderiv_periodic hd hp))
  refine ⟨C,hC,fun z hz x => ?_⟩
  have hm : IsLocalMin g z := Eventually.of_forall fun y => hz.trans_le (h₀ y)
  have hv (y : E) (hy : y ∈ closedBall z ‖x-z‖) : ‖fderiv ℝ g y‖ ≤ C*‖x-z‖ := by
    have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd'.differentiable one_ne_zero x) (fun x _ => hb x) (mem_univ z) (mem_univ y)
    rw [hm.fderiv_eq_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy) hC)
  have ht := (convex_closedBall z ‖x-z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) hv (mem_closedBall_self (norm_nonneg _))
    (show x ∈ closedBall z ‖x-z‖ by rw [mem_closedBall,dist_eq_norm])
  rwa [hz,sub_zero,Real.norm_eq_abs,abs_of_nonneg (h₀ _),mul_assoc,← sq] at ht

end
end Bogomolov