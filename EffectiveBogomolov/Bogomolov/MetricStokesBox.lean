import Bogomolov.MetricTransport
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Stokes' formula for a parallelogram lying in one coordinate chart.
The proof applies the two-dimensional divergence theorem to the
pullback of the local connection. -/

open MeasureTheory Set
namespace Bogomolov
noncomputable section

def metricSquare : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem metric_square_integral (f g : ℝ × ℝ → ℂ)
    (p q : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ)
    (hf : ∀ z ∈ metricSquare, HasFDerivAt f (p z) z)
    (hg : ∀ z ∈ metricSquare, HasFDerivAt g (q z) z)
    {c : ℂ} (hc : ∀ z ∈ metricSquare, p z (1,0) + q z (0,1) = c) :
    (((∫ t in (0:ℝ)..1, g (t,1)) - ∫ t in (0:ℝ)..1, g (t,0)) +
      ∫ t in (0:ℝ)..1, f (1,t)) - (∫ t in (0:ℝ)..1, f (0,t)) = c := by
  have hs : uIcc (0:ℝ) 1 ×ˢ uIcc (0:ℝ) 1 = metricSquare := by
    rw [metricSquare,uIcc_of_le zero_le_one]
  have hi : Ioo (min (0:ℝ) 1) (max (0:ℝ) 1) ×ˢ
      Ioo (min (0:ℝ) 1) (max (0:ℝ) 1) ⊆ metricSquare := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have ht : ContinuousOn (fun z => p z (1,0) + q z (0,1)) metricSquare :=
    (continuousOn_const (c := c)).congr hc
  have hk : IsCompact metricSquare := isCompact_Icc.prod isCompact_Icc
  have h := integral2_divergence_prod_of_hasFDerivAt f g p q 0 0 1 1
    (by rw [hs]; exact fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (by rw [hs]; exact fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hf z (hi hz)) (fun z hz => hg z (hi hz))
    (by rw [hs]; exact ht.integrableOn_compact hk)
  refine h.symm.trans ?_
  have e : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, p (x,y) (1,0) + q (x,y) (0,1)) =
      (∫ _ in (0:ℝ)..1, ∫ _ in (0:ℝ)..1, c) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le zero_le_one] at hx hy
    exact hc (x,y) ⟨hx,hy⟩
  simpa using e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def metricBox (x u v : E) (z : ℝ × ℝ) := x + z.1 • u + z.2 • v

def metricBoxLinear (u v : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

theorem metricBox_deriv (x u v : E) (z : ℝ × ℝ) :
    HasFDerivAt (metricBox x u v) (metricBoxLinear u v) z := by
  apply ((metricBoxLinear u v).hasFDerivAt.const_add x).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun _ => add_assoc _ _ _

theorem metricBox_first (u v : E) : metricBoxLinear u v (1,0) = u := by
  change (1:ℝ) • u + (0:ℝ) • v = _
  simp

theorem metricBox_second (u v : E) : metricBoxLinear u v (0,1) = v := by
  change (0:ℝ) • u + (1:ℝ) • v = _
  simp

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    {x u v : polarizationSpace H} {i : I}

def metricBoxChart (H : PolarizedModel P) (i : I) (x u v : polarizationSpace H) : Prop :=
  ∀ z ∈ metricSquare, metricBox x u v z ∈ metricChart H i

theorem metricBoxChart.edges (hi : metricBoxChart H i x u v) :
    metricEdgeChart H i x u ∧ metricEdgeChart H i (x+u) v ∧
    metricEdgeChart H i x v ∧ metricEdgeChart H i (x+v) u := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simpa [metricBox] using hi (t,0) ⟨ht,left_mem_Icc.mpr zero_le_one⟩
  · simpa [metricBox] using hi (1,t) ⟨right_mem_Icc.mpr zero_le_one,ht⟩
  · simpa [metricBox] using hi (0,t) ⟨left_mem_Icc.mpr zero_le_one,ht⟩
  · simpa [metricBox,add_right_comm x v] using hi (t,1) ⟨ht,right_mem_Icc.mpr zero_le_one⟩

def metricCurvature (u v : polarizationSpace H) : ℂ :=
  ⟨0,-2 * Real.pi * metricOmega H Q u v⟩

theorem metricBoxChart.stokes (hQ : Q.represents P) (hi : metricBoxChart H i x u v) :
    metricEdgeIntegral H Q i x u + metricEdgeIntegral H Q i (x+u) v =
      metricCurvature H Q u v + (metricEdgeIntegral H Q i x v + metricEdgeIntegral H Q i (x+v) u) := by
  let γ := metricBox x u v
  let d (w : polarizationSpace H) (z : ℝ × ℝ) :=
    (fderiv ℝ (metricChartForm H Q i w) (γ z)).comp (metricBoxLinear u v)
  have hd (w : polarizationSpace H) (z : ℝ × ℝ) (hz : z ∈ metricSquare) :
      HasFDerivAt (metricChartForm H Q i w ∘ γ) (d w z) z :=
    ((metricChartForm_contDiff H Q hQ (hi z hz) w).differentiableAt one_ne_zero).hasFDerivAt.comp
      z (metricBox_deriv x u v z)
  have hc (z : ℝ × ℝ) (hz : z ∈ metricSquare) :
      d v z (1,0) + (-d u z) (0,1) = metricCurvature H Q u v := by
    change d v z (1,0) - d u z (0,1) = _
    rw [show d v z (1,0) = _ from ContinuousLinearMap.comp_apply ..,
      show d u z (0,1) = _ from ContinuousLinearMap.comp_apply ..,
      metricBox_first,metricBox_second]
    exact metricChartForm_curl H Q hQ (hi z hz) u v
  have h := metric_square_integral _ _ _ _ (hd v) (fun z hz => (hd u z hz).fun_neg) hc
  simp only [Function.comp_apply,γ,metricBox,one_smul,zero_smul,add_zero,
    intervalIntegral.integral_neg,add_right_comm x (_ • u) v] at h
  unfold metricEdgeIntegral
  rw [← h]
  ring


theorem metricChartTransport_concat (hi : metricEdgeChart H i x u)
    (hj : metricEdgeChart H i (x+u) v) :
    metricChartTransport H Q i x u * metricChartTransport H Q i (x+u) v =
      metricCoordinate H i x *
      Complex.exp (metricEdgeIntegral H Q i x u + metricEdgeIntegral H Q i (x+u) v) /
        metricCoordinate H i (x+u+v) := by
  have h : metricCoordinate H i (x+u) ≠ 0 := hi.finish H
  have h' : metricCoordinate H i (x+u+v) ≠ 0 := hj.finish H
  unfold metricChartTransport
  rw [Complex.exp_add]
  field_simp

theorem metricBoxChart.flat_relation (hQ : Q.represents P) (hi : metricBoxChart H i x u v) :
    metricTransport H Q x u * metricTransport H Q (x+u) v =
      Complex.exp (metricCurvature H Q u v) *
        (metricTransport H Q x v * metricTransport H Q (x+v) u) := by
  obtain ⟨ha,hb,hc,hd⟩ := hi.edges H
  rw [metricTransport_chart H Q hQ ha,metricTransport_chart H Q hQ hb,
    metricTransport_chart H Q hQ hc,metricTransport_chart H Q hQ hd,
    metricChartTransport_concat H Q ha hb,metricChartTransport_concat H Q hc hd,
    hi.stokes H Q hQ,Complex.exp_add,add_right_comm x u v]
  ring

theorem metricOmega_real_smul (hQ : Q.represents P) (a b : ℝ) (u v : polarizationSpace H) :
    metricOmega H Q (a • u) (b • v) = (a*b) * metricOmega H Q u v := by
  have hl (c : ℝ) (y z : polarizationSpace H) :
      metricOmega H Q (c • y) z = c * metricOmega H Q y z := by
    unfold metricOmega
    rw [smul_comm Complex.I c,canonicalLevi_smul]
  rw [hl,metricOmega_skew H Q hQ u,hl,metricOmega_skew H Q hQ v]
  ring

theorem metricCurvature_nsmul (hQ : Q.represents P) (n : ℕ) (u v : polarizationSpace H) :
    metricCurvature H Q (n • u) (n • v) = ↑(n*n) * metricCurvature H Q u v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n,← Nat.cast_smul_eq_nsmul ℝ n]
  unfold metricCurvature
  rw [metricOmega_real_smul H Q hQ]
  apply Complex.ext <;> simp
  ring

end
end Bogomolov
