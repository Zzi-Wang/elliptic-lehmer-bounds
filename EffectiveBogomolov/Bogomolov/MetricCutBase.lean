import Bogomolov.MetricCutOrbit
import Bogomolov.SurfaceMaps
import Bogomolov.ArithPlaceCut
import Bogomolov.MetricMoment

/-! The cutting metric on the signed product. Deleting duplicate
rows is performed only after constructing the joint polarization. -/

open Set Module NumberField MeasureTheory LinearMap
open scoped RealInnerProductSpace Pointwise
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)

omit [DecidableEq I] in
theorem metricOrbitEnd_sections (u : A →+ A) (σ : Bool) (k : ℕ) :
    ((H.orbitEnd k u).signed σ).sections =
      sectionSet (lawSeries (orbitPair P k ∘ u) σ) := by
  unfold PolarizedModel.orbitEnd PolarizedModel.orbitFamily
  rw [sectionFamily_pull]
  cases σ
  · rw [SectionFamily.signed,ite_eq_right (by decide : ¬ false = true),SectionFamily.minus,sectionFamily_pull]
    rfl
  · rw [SectionFamily.signed,ite_eq_left rfl,SectionFamily.plus,sectionFamily_pull]
    rfl

omit [DecidableEq I] in
theorem metricOrbitSplit_sections (k : ℕ) :
    (H.orbitFamily k).split.sections = sectionSet (segreSquare (orbitPair P k)) := by
  unfold PolarizedModel.orbitFamily SectionFamily.split
  rw [SectionFamily.sections_add,sectionFamily_pull,sectionFamily_pull,
    sectionFamily_sections,sectionFamily_sections,← sectionSet_diagonal]
  rfl

omit [DecidableEq I] in
include H in
theorem metricJointBase_sections (u : A →+ A) (σ : Bool) (k b l : ℕ) :
    sectionSet (arithFullBase P u σ k b l) =
      sectionSet (metricJoint P (metricJointMap k u σ b 0 l)) := by
  rw [arithFullBase,sectionSet_scaled,← sectionFamily_sections
    (metricJoint_nonzero (metricJointMap k u σ b 0 l) H.nonzero),metricJointMap_sections H,
    zero_smul,add_zero,SectionFamily.sections_add,SectionFamily.sections_smul,
    SectionFamily.sections_smul,metricOrbitEnd_sections H,metricOrbitSplit_sections H]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {m : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)
    {u : A →+ A} {U : Module.End ℝ E}
    (hr : ∃ d, RegularSeries P (P ∘ u) d)
    (hU : ∀ x, geoUniform H e (U x) = u (geoUniform H e x))

include hQ he hr hU in
theorem metricSquare_cutModel (σ : Bool) (W : SquareWeights) (k : ℕ) :
    GeoCutModel H.squareModel (squareAxes H e) (arithFullBase P u σ k W.b W.l)
      (metricBaseBlock U σ W) k
      ((Fintype.card (MetricJointIndex W.b 0 W.l):ℝ) * (Real.log (Q.factor complexValue)/3)) := by
  obtain ⟨_,hu⟩ := hr
  refine GeoCutModel.sectionSet_eq ?_ (metricJointBase_sections H u σ k W.b W.l)
  apply metricJoint_cutModel H H.squareModel (squareAxes H e) e _ Q hQ he
    (metricJointLin k U σ W.b 0 W.l) (jointMap_uniform H e hU _ _ _ _ _)
    (metricJointMap_regular H.toKummerPresentation hu _ _ _ _ _)
    (metricJointMap_rows P k u σ W.b 0 W.hl)
  intro x y
  rw [metricBaseBlock,metricBlock_inner]
  exact jointLin_gram k U σ W.b 0 W.l x.ofLp.1 x.ofLp.2 y.ofLp.1 y.ofLp.2


variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {R : A → I → F} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel R K m) (G : PolarizedModel R)
    (v : InfinitePlace K)

theorem ProjectiveMetricModel.orbit_cut_model :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, GeoCutModel (archFiberModel G v) (D.archAxes G v)
      (orbitPair (arithPlaceCoords G v) k) 1 k C := by
  refine ⟨_,?_,metricOrbit_cutModel (archFiberModel G v) (D.archAxes G v)
    (D.lift.map v.embedding) (D.arch_doubling G v) (D.archAxes_inner G v)⟩
  exact mul_nonneg (Nat.cast_nonneg _)
    ((abs_nonneg _).trans (metricGreen_error _ (D.arch_doubling G v) 0))

theorem ProjectiveMetricModel.square_cut_model (h : ActionField G K) (u : geoEndRing G)
    (σ : Bool) (W : SquareWeights) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, GeoCutModel (archFiberModel G v).squareModel
      (squareAxes (archFiberModel G v) (D.archAxes G v)) (arithPlaceBase G v u W σ k)
      (metricBaseBlock (D.realRepresentation G v u) σ W) k C := by
  let Q := D.lift.map v.embedding
  refine ⟨(Fintype.card (MetricJointIndex W.b 0 W.l):ℝ) * (Real.log (Q.factor complexValue)/3),
    mul_nonneg (Nat.cast_nonneg _)
      ((abs_nonneg _).trans (metricGreen_error _ (D.arch_doubling G v) 0)),fun k => ?_⟩
  refine GeoCutModel.sectionSet_eq ?_ (h.placeBase_full v (archFiberEmbedding_over v) u W σ k)
  exact metricSquare_cutModel (archFiberModel G v) (D.archAxes G v) Q (D.arch_doubling G v)
    (D.archAxes_inner G v) (arithPlaceEnd_regular G v u) (D.metric_line_uniform G v u) σ W k

end
end Bogomolov
