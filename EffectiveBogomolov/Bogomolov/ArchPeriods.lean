import Bogomolov.PeriodTest

/-! Pullbacks by algebraic endomorphisms have integral periods.
Consequently their point heights factor linearly through the Gram
matrices once equality on finite products has been established. -/
open NumberField Set Module LinearMap
namespace Bogomolov
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (v : InfinitePlace K)

open scoped RealInnerProductSpace

theorem geoConj_analytic_periods {B I : Type*} [AddCommGroup B] [Fintype I] [DecidableEq I]
    {P : B → I → ℂ} (G : PolarizedModel P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E)
    (u : GeoAlgebraicEnd P) {z : E} (hz : z ∈ geoPeriods G e) :
    geoConjEnd e (geoRepEnd G u) z ∈ geoPeriods G e := by
  rw [geoConjEnd_apply,geoPeriods,AddMonoidHom.mem_ker,geoUniform_apply,e.symm_apply_apply]
  exact geoRepEnd_periods G u (e.symm z) hz

theorem ProjectiveMetricModel.end_periods (u : geoEndRing H)
    {z : archEuclidean P} (hz : z ∈ geoPeriods (archFiberModel H v) (D.archAxes H v)) :
    D.realRepresentation H v u z ∈ geoPeriods (archFiberModel H v) (D.archAxes H v) :=
  geoConj_analytic_periods (archFiberModel H v) (D.archAxes H v)
    ((geoExtension (archFiberEmbedding v)).endomorphism H.toKummerPresentation (geoAlgEnd H u)) hz

theorem ProjectiveMetricModel.end_rotation (u : geoEndRing H) (z : archEuclidean P) :
    D.realRepresentation H v u (D.rotation H v z) =
      D.rotation H v (D.realRepresentation H v u z) := by
  let e := D.archAxes H v
  let T : Module.End ℂ (archTangent H v) := (geoExtension (archFiberEmbedding v)).archEnd H u
  change e (T (e.symm (D.rotation H v z))) = D.rotation H v (e (T (e.symm z)))
  rw [← D.rotation_formula H v z,D.rotation_apply]
  change e (T (e.symm (e (Complex.I • e.symm z)))) = _
  rw [e.symm_apply_apply,map_smul]

theorem ProjectiveMetricModel.period_functional (f : geoEndRing H → ℝ)
    (he : FamilyBalance (fun t => polarizationGram (D.realRepresentation H v t)) f) :
    ∃ L : Module.End ℝ (archEuclidean P) →ₗ[ℝ] ℝ, ∀ u,
      L (polarizationGram (D.realRepresentation H v u)) = f u := by
  let e := D.archAxes H v
  let b := geoPeriodBasis (archFiberModel H v) e
  have hp (i) : b i ∈ geoPeriods (archFiberModel H v) e :=
    metric_period_basis_mem (archFiberModel H v) e i
  refine periodTest_integral (D.realRepresentation H v) b (D.rotation H v)
    (D.end_rotation H v) ?_ f he
  exact fun u i j => D.period_pair H v _ _ (D.end_periods H v u (hp i))
    (D.end_periods H v u (hp j))

end
end Bogomolov

