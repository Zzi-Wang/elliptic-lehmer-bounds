import SchemeBridge.PatchIncidence
import Bogomolov.MetricPatch

/-! Degree of the ambient polarized group from the canonical period cell. -/
open Bogomolov Set NumberField MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {A I : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → ℂ}
    {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (hQ : Q.represents P)

theorem metric_degree_formula :
    (projectiveDegree P univ : ℝ) = (ambientDim P).factorial * metricPeriodVolume H Q hQ := by
  obtain ⟨D⟩ := metric_degree_chart H Q hQ rfl
  let R := metricReindex P D.order
  have hz : @IsClosed _ (zariski R) univ := by
    let _ := zariski R
    exact isClosed_univ
  have hi : @IsIrreducible _ (zariski R) univ := by
    rw [show zariski R = zariski P from metricReindex_topology P D.order]
    exact H.integral
  have hd : dimension R univ = ambientDim P := metricReindex_dimension P D.order _
  have h := fsArea_degree_real R D.s D.u D.φ D.measurable D.smooth D.injective D.disjoint
    D.coordinates (metricReindex_closed P D.order H.closed)
    (metricReindex_nonzero P D.order H.nonzero) (metricReindex_separates P D.order H.separates)
    hz hi D.closed D.strict hd D.cover
  rw [D.area,show projectiveDegree R univ = projectiveDegree P univ from
    metricReindex_degree P D.order _] at h
  exact h.symm

include hQ in
theorem metric_period_degree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : polarizationSpace H ≃ₗ[ℝ] E)
    (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v) :
    (projectiveDegree P univ : ℝ) = (ambientDim P).factorial * volume.real (geoCell H e) := by
  obtain ⟨L,hL⟩ := metric_pi_axes H Q hQ rfl
  have h := metric_pi_normalization H Q L hQ hL
  rw [Measure.real_def,metric_pi_cell H Q L e he hL] at h
  rw [metric_degree_formula H Q hQ,← h]
  rfl

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    {T : A → I → F} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel T K m) (U : PolarizedModel T) (v : InfinitePlace K)

theorem metric_arch_degree :
    (projectiveDegree T univ : ℝ) = (ambientDim T).factorial *
      volume.real (geoCell (archFiberModel U v) (D.archAxes U v)) := by
  let B := geoExtension (archFiberEmbedding v)
  let H₀ := U.toKummerPresentation
  have h := metric_period_degree (archFiberModel U v) _ (D.arch_doubling U v)
    (D.archAxes U v) (D.archAxes_inner U v)
  change (projectiveDegree (B.coords H₀) univ : ℝ) = (ambientDim (B.coords H₀)).factorial *
    volume.real (geoCell (archFiberModel U v) (D.archAxes U v)) at h
  have hd := B.projectiveDegree_eq H₀ (univ : Set A)
  rw [B.subvar_univ] at hd
  rwa [hd,B.ambientDim_eq H₀] at h

end SchemeBridge
end
