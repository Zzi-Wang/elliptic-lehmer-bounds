import Bogomolov.MetricCutLevi
import Bogomolov.MetricJointPresentation

/-! A joint tensor of regular pullbacks, with a metric error
depending on the number of pullback factors and independent of
their degrees. -/

open Set Module Filter Topology
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I J A Y E V ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [AddCommGroup Y] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : A → I → ℂ} {R : Y → J → ℂ} (H : PolarizedModel P) (G : PolarizedModel R)
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E) (b : geoLie H.toKummerPresentation ≃ₗ[ℝ] V)
    (u : ι → Y →+ A) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) (hb : ∀ x y, ⟪b x,b y⟫ = canonicalLevi H Q x y)
    (U : ι → E →ₗ[ℝ] V)
    (hU : ∀ i z, geoUniform H b (U i z) = u i (geoUniform G e z))

    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {L : Module.End ℝ E}

include hQ hb hU in
omit [FiniteDimensional ℝ V] in
theorem metricJoint_cutModel (hr : ∀ i, ∃ d, RegularSeries R (P ∘ u i) d)
    (hrows : MetricRows R (metricJoint P u))
    (hL : ∀ x y, (∑ i, ⟪U i x,U i y⟫) = graphScale k * ⟪x,L y⟫) :
    GeoCutModel G e (metricJoint P u) L k
      ((Fintype.card ι:ℝ) * (Real.log (Q.factor complexValue)/3)) := by
  obtain ⟨D,hc,hg,hl⟩ := metricJoint_presentation H G e b u Q hQ hb U hU hr hrows
  rw [← hc]
  refine D.cut_model e (fun x y => (hl x y).trans (hL x y)) (fun y => ?_)
  have hlog : coordLog complexValue (D.coords y) = ∑ i, coordLog complexValue (P (u i y)) := by
    rw [hc]
    exact metricTensorPoint_log complexValue (v := fun i => P (u i y)) (fun _ => H.nonzero _)
  rw [hlog,hg,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => metricGreen_error Q hQ (u i y))

end
end Bogomolov
