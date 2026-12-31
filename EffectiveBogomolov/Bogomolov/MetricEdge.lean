import Bogomolov.MetricChart

/-! Transport across an edge in an affine chart. The differential
equation for the ratio of two trivializations removes all dependence
on the particular chart. -/

open Filter Topology Set MeasureTheory
namespace Bogomolov
noncomputable section

theorem metric_transport_ode {p f : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Icc 0 1 ⊆ s) (hc : ∀ t ∈ s, ContinuousAt p t)
    (hd : ∀ t ∈ Icc 0 1, HasDerivAt f (p t * f t) t) :
    Complex.exp (∫ t in (0:ℝ)..1, p t) * f 0 = f 1 := by
  let u (t : ℝ) := ∫ z in (0:ℝ)..t, p z
  let g (t : ℝ) := Complex.exp (-u t) * f t
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g (0:ℂ) t := by
    have hi : IntervalIntegrable p volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        exact fun z hz => (hc z (hsub ⟨hz.1,hz.2.trans ht.2⟩)).continuousWithinAt)
    have hu : HasDerivAt u (p t) t :=
      intervalIntegral.integral_hasDerivAt_right hi
        (ContinuousAt.stronglyMeasurableAtFilter hs hc t (hsub ht)) (hc t (hsub ht))
    have h := (hu.neg.cexp).mul (hd t ht)
    simp only [Pi.neg_apply] at h
    convert h using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (f' := fun _ => (0:ℂ))
    (a := 0) (b := 1) (by rw [uIcc_of_le zero_le_one]; exact hg)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,eq_comm (a := (0:ℂ)),sub_eq_zero,g,u,
    intervalIntegral.integral_same,neg_zero,Complex.exp_zero,one_mul] at h
  rw [← h,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    {x u : polarizationSpace H} {i j : I}

def metricEdgeChart (H : PolarizedModel P) (i : I) (x u : polarizationSpace H) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, x + t • u ∈ metricChart H i

def metricEdgeIntegral (i : I) (x u : polarizationSpace H) :=
  ∫ t in (0:ℝ)..1, metricChartForm H Q i u (x+t • u)

def metricChartTransport (i : I) (x u : polarizationSpace H) :=
  metricCoordinate H i x * Complex.exp (metricEdgeIntegral H Q i x u) /
    metricCoordinate H i (x+u)

theorem metricEdgeChart.start (hi : metricEdgeChart H i x u) : x ∈ metricChart H i := by
  simpa using hi 0 (left_mem_Icc.mpr zero_le_one)

theorem metricEdgeChart.finish (hi : metricEdgeChart H i x u) : x+u ∈ metricChart H i := by
  simpa using hi 1 (right_mem_Icc.mpr zero_le_one)

theorem metricEdgeChart.transport_ne (hi : metricEdgeChart H i x u) :
    metricChartTransport H Q i x u ≠ 0 :=
  div_ne_zero (mul_ne_zero (hi.start H) (Complex.exp_ne_zero _)) (hi.finish H)

theorem metric_real_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun z : ℝ => a+z • b) b t := by
  simpa using ((hasDerivAt_id' t).smul_const b).const_add a

variable (hQ : Q.represents P)
include hQ

theorem metricEdgeChart.integrable (hi : metricEdgeChart H i x u) :
    IntervalIntegrable (fun t : ℝ => metricChartForm H Q i u (x+t • u)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => ((metricChartForm_contDiff H Q hQ (hi t ht) u).continuousAt.comp_of_eq
    (metric_real_segment x u t).continuousAt rfl).continuousWithinAt

theorem metricEdgeChart.transition (hi : metricEdgeChart H i x u)
    (hj : metricEdgeChart H j x u) :
    Complex.exp (metricEdgeIntegral H Q i x u - metricEdgeIntegral H Q j x u) *
      metricTransition H i j x = metricTransition H i j (x+u) := by
  let γ := fun t : ℝ => x+t • u
  let s := γ ⁻¹' (metricChart H i ∩ metricChart H j)
  let p := fun t => metricChartForm H Q i u (γ t) - metricChartForm H Q j u (γ t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr
    (fun t => (metric_real_segment x u t).continuousAt)
  have hs : IsOpen s := ((metricChart_open H i).inter (metricChart_open H j)).preimage hc
  have hsub : Icc 0 1 ⊆ s := fun z hz => ⟨hi z hz,hj z hz⟩
  have hp (t) (ht : t ∈ s) : ContinuousAt p t :=
    ((metricChartForm_contDiff H Q hQ ht.1 u).continuousAt.comp hc.continuousAt).sub
      ((metricChartForm_contDiff H Q hQ ht.2 u).continuousAt.comp hc.continuousAt)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (metricTransition H i j ∘ γ) (p t * metricTransition H i j (γ t)) t := by
    have hh := (metricTransition_analytic H (hj t ht) i).differentiableAt.hasFDerivAt
    have hn : metricTransition H i j (γ t) ≠ 0 := div_ne_zero (hi t ht) (hj t ht)
    have he : p t * metricTransition H i j (γ t) = fderiv ℂ (metricTransition H i j) (γ t) u := by
      unfold p
      rw [metricChartForm_change H Q hQ (hsub ht).1 (hsub ht).2 u,
        mul_comm,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    rw [he]
    exact (hh.restrictScalars ℝ).comp_hasDerivAt t (metric_real_segment x u t)
  have h := metric_transport_ode hs hsub hp hd
  unfold p γ at h
  rw [intervalIntegral.integral_sub (hi.integrable H Q hQ) (hj.integrable H Q hQ)] at h
  simpa only [Function.comp_apply,zero_smul,one_smul,add_zero,metricEdgeIntegral] using h

theorem metricChartTransport_eq (hi : metricEdgeChart H i x u)
    (hj : metricEdgeChart H j x u) :
    metricChartTransport H Q i x u = metricChartTransport H Q j x u := by
  have h := hi.transition H Q hQ hj
  rw [Complex.exp_sub,metricTransition,metricTransition] at h
  have h₁ : metricCoordinate H i x ≠ 0 := hi.start H
  have h₂ : metricCoordinate H j x ≠ 0 := hj.start H
  have h₃ : metricCoordinate H i (x+u) ≠ 0 := hi.finish H
  have h₄ : metricCoordinate H j (x+u) ≠ 0 := hj.finish H
  have h₅ := Complex.exp_ne_zero (metricEdgeIntegral H Q j x u)
  unfold metricChartTransport
  field_simp at h ⊢
  linear_combination h

end
end Bogomolov
