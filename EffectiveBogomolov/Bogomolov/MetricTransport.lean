import Bogomolov.MetricEdge

/-! Edge transport independent of section and invariant under periods.
Only edges contained in one coordinate chart enter the subdivision
argument. The totalization by one outside these edges makes transport
an everywhere nonzero function. -/

open Set
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    {x u : polarizationSpace H} {i : I}

def metricTransport (x u : polarizationSpace H) : ℂ := by
  classical
  exact if h : ∃ i, metricEdgeChart H i x u then metricChartTransport H Q h.choose x u else 1

theorem metricTransport_ne (x u : polarizationSpace H) : metricTransport H Q x u ≠ 0 := by
  unfold metricTransport
  split
  · rename_i h
    exact h.choose_spec.transport_ne H Q
  · exact one_ne_zero

theorem metricTransport_chart (hQ : Q.represents P) (hi : metricEdgeChart H i x u) :
    metricTransport H Q x u = metricChartTransport H Q i x u := by
  have h : ∃ j, metricEdgeChart H j x u := ⟨i,hi⟩
  rw [metricTransport,dite_eq_left h]
  exact metricChartTransport_eq H Q hQ h.choose_spec hi

theorem metricEdgeChart_translate (a : polarizationSpace H) (ha : a ∈ (geoExp H).ker)
    (i : I) (x u : polarizationSpace H) :
    metricEdgeChart H i (x+a) u ↔ metricEdgeChart H i x u := by
  unfold metricEdgeChart metricChart
  simp only [Set.mem_ofPred,add_right_comm x a,metricCoordinate_periodic H i a ha]

theorem metricChartTransport_translate (a : polarizationSpace H) (ha : a ∈ (geoExp H).ker)
    (i : I) (x u : polarizationSpace H) :
    metricChartTransport H Q i (x+a) u = metricChartTransport H Q i x u := by
  unfold metricChartTransport metricEdgeIntegral
  simp only [add_right_comm x a,metricCoordinate_periodic H i a ha,metricChartForm_periodic H Q i a ha]

theorem metricTransport_translate (hQ : Q.represents P)
    (a : polarizationSpace H) (ha : a ∈ (geoExp H).ker) (x u : polarizationSpace H) :
    metricTransport H Q (x+a) u = metricTransport H Q x u := by
  by_cases h : ∃ i, metricEdgeChart H i x u
  · obtain ⟨i,hi⟩ := h
    rw [metricTransport_chart H Q hQ ((metricEdgeChart_translate H a ha i x u).mpr hi),
      metricTransport_chart H Q hQ hi,metricChartTransport_translate H Q a ha]
  · have hn : ¬∃ i, metricEdgeChart H i (x+a) u :=
      fun e => h ⟨e.choose,(metricEdgeChart_translate H a ha _ x u).mp e.choose_spec⟩
    rw [metricTransport,metricTransport,dite_eq_right hn,dite_eq_right h]

end
end Bogomolov
