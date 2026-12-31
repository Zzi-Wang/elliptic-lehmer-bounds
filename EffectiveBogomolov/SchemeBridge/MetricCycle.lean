import SchemeBridge.MetricDegree
import Bogomolov.MetricRealMass
import Bogomolov.GeoTanArchSample

/-! The Riemannian volume of an integral proper cycle in canonical
complex coordinates is its algebraic degree divided by the factorial. -/

open Bogomolov Set NumberField MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {A I : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → ℂ}
    {m g : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (e : polarizationSpace H ≃ₗ[ℂ] GeoParam g)

theorem metric_cycle_degree (hQ : Q.represents P)
    (he : ∀ u v, inner ℂ (e u) (e v) = metricHermitian H Q u v)
    {S : Set A} (hs : IntegralProper P S) :
    geoMass H (e.restrictScalars ℝ) S = (projectiveDegree P S:ℝ) := by
  apply metric_cycle_limit
  intro ε hε hε'
  obtain ⟨D⟩ := metric_cycle_patch H Q e hQ he hs hε hε'
  have hz : @IsClosed _ (zariski D.R) S := by rw [D.topology]; exact hs.closed
  have hi : @IsIrreducible _ (zariski D.R) S := by rw [D.topology]; exact hs.integral
  exact D.compare (fsArea_degree_real D.R D.s D.u D.φ D.measurable D.smooth D.injective
    D.disjoint D.coordinates D.closed D.nonzero D.separates hz hi D.exceptional D.strict
    D.dim D.cover)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem metric_cycle_real_degree (hQ : Q.represents P)
    (r : polarizationSpace H ≃ₗ[ℝ] E)
    (hr : ∀ u v, inner ℝ (r u) (r v) = canonicalLevi H Q u v)
    {S : Set A} (hz : @IsClosed A (zariski P) S) (hi : @IsIrreducible A (zariski P) S) :
    geoMass H r S = (projectiveDegree P S:ℝ) := by
  by_cases hs : S = univ
  · rw [hs,geoMass_univ,metric_period_degree H Q hQ r hr]
  obtain ⟨L,hL⟩ := canonicalComplexCoordinates H Q hQ rfl
  rw [metricCycleMass_complex H Q r L hr hL]
  exact metric_cycle_degree H Q L hQ hL ⟨hz,hi,hs⟩

variable {F Y : Type*} [Field F] {T : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (U : PolarizedModel T)

theorem metric_extension_degree (Q : QuarticLift I ℂ m)
    (hQ : Q.represents (B.coords U.toKummerPresentation))
    (r : polarizationSpace (B.polarized U) ≃ₗ[ℝ] E)
    (hr : ∀ u v, inner ℝ (r u) (r v) = canonicalLevi (B.polarized U) Q u v)
    {S : Set A} (hi : @IsIrreducible A (zariski T) S) :
    B.archMass U r S = (projectiveDegree T S:ℝ) := by
  have h := metric_cycle_real_degree (B.polarized U) Q hQ r hr
    (B.subvar_closed _ S) (B.integral _ hi)
  exact h.trans (congrArg (fun a : ℤ => (a:ℝ)) (B.projectiveDegree_eq _ S))

variable [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel T K m) (v : InfinitePlace K)

theorem metric_arch_cycle_degree {S : Set A} (hi : @IsIrreducible A (zariski T) S) :
    (geoExtension (archFiberEmbedding v)).archMass U (D.archAxes U v) S =
      (projectiveDegree T S:ℝ) :=
  metric_extension_degree _ U _ (D.arch_doubling U v) _ (D.archAxes_inner U v) hi

end SchemeBridge
end

