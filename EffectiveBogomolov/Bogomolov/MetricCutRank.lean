import Bogomolov.MetricCutControl

/-! Continuous scalar coefficients of rank-one operators can be
handled using finitely many nonnegative smooth periodic tests. -/

open Set Module LinearMap MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (L : Module.End ℝ E) (u : E) {F : E → ℝ}

theorem metricCutControlled_pos (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods H e, ∀ x, F (z+x) = F x) (h₀ : ∀ x, 0 ≤ F x) :
    MetricCutControlled H e L (fun x => F x • rankOne ℝ u u) :=
  fun ε hε => ⟨1,fun _ => F,fun _ => u,ε,hε,fun _ => ⟨hf,hp,h₀⟩,
    fun _ _ _ _ _ _ _ h => h 0⟩

theorem metricCutControlled_trig (hf : Trig (geoPeriods H e) F) :
    MetricCutControlled H e L (fun x => F x • rankOne ℝ u u) := by
  obtain ⟨c,hc⟩ := hf.bounded
  have h₀ : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have h := metricCutControlled_pos H e L u
    (show ContDiff ℝ 2 (fun x => F x + c) from
      (hf.smooth.of_le (by simp)).add contDiff_const)
    (fun _ hz x => by rw [hf.periodic hz]) (fun x => by linarith [(abs_le.mp (hc x)).1])
  have h' := metricCutControlled_pos H e L u (F := fun _ => c) contDiff_const
    (fun _ _ _ => rfl) (fun _ => h₀)
  have he : (fun x => F x • rankOne ℝ u u) =
      (fun x => (F x+c) • rankOne ℝ u u) + -(fun _ => c • rankOne ℝ u u) := by
    funext x
    simp only [Pi.add_apply,Pi.neg_apply,add_smul,add_neg_cancel_right]
  rw [he]
  exact h.add h'.neg ((hf.smooth.continuous.add continuous_const).smul continuous_const)
    continuous_const


theorem metricCutControlled_rank (hf : Continuous F)
    (hp : ∀ z ∈ geoPeriods H e, ∀ x, F (z+x) = F x) :
    MetricCutControlled H e L (fun x => F x • rankOne ℝ u u) := by
  apply metricCutControlled_uniform H e L (hf.smul continuous_const)
  intro b hb
  let r := ‖rankOne ℝ u u‖
  have hr : 0 ≤ r := norm_nonneg _
  obtain ⟨f,hf',h⟩ := periodic_approx (geoPeriodBasis H e) (geoPeriodBasis_span H e)
    hf hp (show 0 < b/(r+1) by positivity)
  refine ⟨_,metricCutControlled_trig H e L u hf',hf'.smooth.continuous.smul continuous_const,
    fun x => ?_⟩
  change ‖F x • rankOne ℝ u u - f x • rankOne ℝ u u‖ ≤ b
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (h x).le hr).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem MetricCutControlled.congr {H : PolarizedModel P}
    {e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E} {L : Module.End ℝ E}
    {G M : GeoTestSpace E} (h : MetricCutControlled H e L G)
    (hL : GeoLeviOperator (geoImag H.toKummerPresentation e) L)
    (he : ∀ (B : Module.End ℝ E), B.IsSymmetric → ∀ x,
      trace ℝ E (B * (G x).toLinearMap) = trace ℝ E (B * (M x).toLinearMap)) :
    MetricCutControlled H e L M := by
  intro ε hε
  obtain ⟨n,F,u,δ,hδ,hF,h⟩ := h ε hε
  refine ⟨n,F,u,δ,hδ,hF,?_⟩
  intro S T hs ht q hq hm ha
  have h₁ : geoCutMoment H e T G = geoCutMoment H e T M :=
    integral_congr_ae (ae_of_all _ fun x => he _ (geoLiftPlane H e T x).starProjection_isSymmetric x)
  have h₂ : geoMixedMoment H e S L G = geoMixedMoment H e S L M := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    let X := (geoLiftPlane H e S x).starProjection.toLinearMap
    have hX : X.IsSymmetric := Submodule.starProjection_isSymmetric _
    have hy : (X * L * X).IsSymmetric := by
      intro y z
      simp only [mul_apply_eq_comp]
      exact ((hX _ _).trans (hL.symmetric _ _).symm).trans (hX _ _)
    dsimp only [geoMixedWeight]
    rw [he _ hX,he _ hy]
  rw [GeoCutApprox,← h₁,← h₂]
  exact h S T hs ht q hq hm ha

end
end Bogomolov
