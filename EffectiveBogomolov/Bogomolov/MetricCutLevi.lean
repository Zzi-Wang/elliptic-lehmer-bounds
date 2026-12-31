import Bogomolov.MetricCutTransport

/-! The canonical logarithmic curvature of a section in a changed
projective embedding, expressed in the reference Euclidean axes. -/

open Set Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E J V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [Fintype J] [DecidableEq J] {P : A → I → ℂ} {H : PolarizedModel P}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (D : MetricPresentation H J V)
    {L : Module.End ℝ E} {k : ℕ} {C : ℝ}
    (hL : ∀ x y, ⟪D.change e x,D.change e y⟫ = graphScale k * ⟪x,L y⟫)
    {d : ℕ} {p : MvPolynomial J ℂ}

include hL in
theorem MetricPresentation.cut_operator :
    GeoLeviOperator (geoImag H.toKummerPresentation e) L := by
  have h := graphScale_pos k
  refine ⟨fun x y => ?_,fun x => ?_,fun x => ?_⟩
  · apply mul_left_cancel₀ h.ne'
    rw [real_inner_comm y (L x),← hL,← hL,real_inner_comm]
  · apply nonneg_of_mul_nonneg_right _ h
    rw [← hL]
    exact real_inner_self_nonneg
  · apply mul_left_cancel₀ h.ne'
    rw [← hL,← hL,D.change_rotation,geoImag_inner _ _ D.hermitian]

theorem MetricPresentation.cut_log (hp : p.IsHomogeneous d) :
    geoLogNorm (D.cutSquare e p d) = metricPotential D.model D.lift p d ∘ D.cutLinear e := by
  funext x
  rw [geoLogNorm,cutSquare,D.cut_eval e hp,Real.log_pow,Function.comp_apply,metricPotential]
  push_cast
  ring

theorem MetricPresentation.cut_rotation (x : E) :
    D.cutLinear e (geoImag H.toKummerPresentation e x) = Complex.I • D.cutLinear e x := by
  change D.linear (e.symm (geoImag H.toKummerPresentation e x)) = _
  rw [geoImag_apply,e.symm_apply_apply,map_smul]
  rfl

include hL in
theorem MetricPresentation.cut_levi (hp : p.IsHomogeneous d)
    (x : E) (hx : 0 < D.cutSquare e p d x) (v : E) :
    geoSecond (geoLogNorm (D.cutSquare e p d)) x v +
      geoSecond (geoLogNorm (D.cutSquare e p d)) x (geoImag H.toKummerPresentation e v) =
      2 * Real.pi * (d*graphScale k) * ⟪v,L v⟫ := by
  have hn : eval (D.coords (geoExp D.model (D.cutLinear e x))) p ≠ 0 := by
    rw [D.cut_exp]
    intro h
    rw [cutSquare,h,norm_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] at hx
    exact lt_irrefl _ hx
  have hs : ContDiffAt ℝ 2 (metricPotential D.model D.lift p d) (D.cutLinear e x) :=
    (metricPotential_smooth D.model D.lift D.represents hp hn).of_le (by simp)
  have h := metricPotential_levi D.model D.lift D.represents hp hn
    (D.cutLinear e v) (D.cutLinear e v)
  rw [leviPair,← D.inner] at h
  rw [D.cut_log e hp,geoSecond_linear _ hs,geoSecond_linear _ hs,D.cut_rotation]
  have he : ⟪D.axes (D.cutLinear e v),D.axes (D.cutLinear e v)⟫ =
      graphScale k * ⟪v,L v⟫ := hL v v
  rw [he] at h
  exact ((div_eq_iff (by positivity : 2*Real.pi ≠ 0)).mp h).trans (by ring)


variable [MeasurableSpace E] [BorelSpace E]

include hL in
theorem MetricPresentation.cut_model (hc : ∀ y,
    |D.lift.green complexValue (D.coords y) - coordLog complexValue (D.coords y)| ≤ C) :
    GeoCutModel H e D.coords L k C := by
  refine ⟨D.cutWeight e,D.cutWeight_pos e,D.cut_bound e hc,D.cut_coord e,?_⟩
  intro S hs d hd p hp hn
  refine ⟨D.cut_smooth e hp,?_,fun _ => sq_nonneg _,D.cut_generic e hs hp hn,
    D.cut_operator e hL,mul_pos (Nat.cast_pos.mpr hd) (graphScale_pos k),D.cut_levi e hL hp⟩
  intro z hz x
  change geoUniform H e z = 0 at hz
  simp only [cutWeight,map_add,hz,zero_add]

end
end Bogomolov
