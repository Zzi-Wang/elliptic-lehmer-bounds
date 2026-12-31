import Bogomolov.CutModel
import Bogomolov.MetricJointPresentation
import Bogomolov.ArithFiberRows

/-! A polarized presentation gives a cutting metric in the original
uniformization. Coordinate repetitions and permutations preserve
both the norm comparison and every homogeneous section. -/

open Set Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E J K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [Fintype J] [Fintype K] {P : A → I → ℂ} {H : PolarizedModel P}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E} {L : Module.End ℝ E} {k : ℕ} {C : ℝ}
    {Q : A → J → ℂ} {R : A → K → ℂ}

omit [FiniteDimensional ℝ E] in
theorem GeoCutModel.sectionSet_eq (h : GeoCutModel H e Q L k C)
    (hR : sectionSet R = sectionSet Q) : GeoCutModel H e R L k C := by
  obtain ⟨b,hb,hc,ht,hp⟩ := h
  obtain ⟨ρ,hρ⟩ := sectionSet_select hR.le
  have hR' : ∀ x, R x = Q x ∘ ρ := fun x => funext (hρ x)
  refine ⟨b,hb,fun x => ?_,fun i => ?_,?_⟩
  · rw [sectionSet_coordNorm hR]; exact hc _
  · simp_rw [hρ]
    exact ht _
  · intro S hs d hd p hph hn
    have h' : ∀ x, eval (R x) p = eval (Q x) (rename ρ p) := fun x => by rw [hR',eval_rename]
    simp_rw [h'] at hn ⊢
    exact hp S hs d hd _ hph.rename_isHomogeneous hn

variable [DecidableEq J] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (D : MetricPresentation H J V)
    {d : ℕ} {p : MvPolynomial J ℂ}

def MetricPresentation.cutWeight (x : E) :=
  D.lift.weight complexValue (D.coords (geoUniform H e x))

def MetricPresentation.cutSquare (p : MvPolynomial J ℂ) (d : ℕ) (x : E) :=
  (‖eval (D.coords (geoUniform H e x)) p‖ * D.cutWeight e x ^ d)^2

def MetricPresentation.cutLinear : E →L[ℝ] geoLie D.model.toKummerPresentation :=
  (D.linear.restrictScalars ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem MetricPresentation.cutWeight_pos (x : E) : 0 < D.cutWeight e x :=
  D.lift.weight_pos _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricPresentation.cut_exp (x : E) :
    geoExp D.model (D.cutLinear e x) = geoUniform H e x := D.exp _

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricPresentation.cut_eval (hp : p.IsHomogeneous d) (x : E) :
    ‖eval (D.coords (geoUniform H e x)) p‖ * D.cutWeight e x ^ d =
      metricLocalSection D.model D.lift p d (D.cutLinear e x) := by
  rw [metricLocalSection,D.cut_exp,geoClass,D.lift.sectionNorm_mk _ hp
    (D.lift.valid_of_represents D.represents _)]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricPresentation.cut_smooth (hp : p.IsHomogeneous d) :
    ContDiff ℝ 2 (D.cutSquare e p d) := by
  have h : D.cutSquare e p d =
      (fun w => (metricLocalSection D.model D.lift p d w)^2) ∘ D.cutLinear e := by
    funext x
    rw [cutSquare,D.cut_eval e hp]
    rfl
  rw [h]
  exact ((geo_section_sq_smooth D.model D.lift D.represents hp).of_le (by simp)).comp
    (D.cutLinear e).contDiff

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricPresentation.cut_coord (i : J) :
    Continuous (fun x => ‖D.coords (geoUniform H e x) i‖ * D.cutWeight e x) := by
  have h := (D.cut_smooth e (p := X i) (isHomogeneous_X ℂ i)).continuous.sqrt
  exact h.congr fun x => by
    dsimp only [cutSquare]
    rw [eval_X,pow_one,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (D.cutWeight_pos e x).le)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem MetricPresentation.cut_bound (h : ∀ y,
    |D.lift.green complexValue (D.coords y) - coordLog complexValue (D.coords y)| ≤ C)
    (x : E) :
    coordNorm complexValue (D.coords (geoUniform H e x))*D.cutWeight e x ∈
      Icc (Real.exp (-C)) (Real.exp C) := by
  let y := geoUniform H e x
  have he := Real.exp_log (coordNorm_pos complexValue (D.model.nonzero y))
  have hb := abs_le.mp (h y)
  change coordNorm complexValue (D.coords y) *
    Real.exp (-(D.lift.green complexValue (D.coords y))) ∈ _
  unfold coordLog at hb
  rw [← he,← Real.exp_add,mem_Icc,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

theorem MetricPresentation.cut_generic {S : Set A} (hs : IntegralProper P S)
    (hp : p.IsHomogeneous d) (hn : ∃ y ∈ S, eval (D.coords y) p ≠ 0) :
    ∀ᵐ x ∂geoCycleMeasure H e S, 0 < D.cutSquare e p d x := by
  let Z := {y | eval (D.coords y) p = 0}
  have hZ : @IsClosed _ (zariski P) Z := by
    let _ := zariski D.coords
    rw [← D.topology,← isOpen_compl_iff]
    exact basic_open D.coords hp
  have hT : S ∩ Z ⊂ S := by
    obtain ⟨y,hy,hy'⟩ := hn
    exact ⟨inter_subset_left,fun h => hy' (h hy).2⟩
  let _ := zariski P
  have hc := hs.closed.inter hZ
  have ha : geoCycleMeasure H e S (geoPeriodicLift H e (S ∩ Z)) = 0 := by
    rw [geoCycleMeasure,Measure.restrict_apply (geoPeriodicLift_closed H e hc).measurableSet]
    exact measure_mono_null inter_subset_left (by
      rw [geoArea_apply,geo_proper_subset_null H e hs hc hT (by linarith),mul_zero])
  have hb : ∀ᵐ x ∂geoCycleMeasure H e S, x ∉ geoPeriodicLift H e (S ∩ Z) :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using ha)
  filter_upwards [hb,geoCycle_mem H e hs.closed] with x hx hx'
  have hv : eval (D.coords (geoUniform H e x)) p ≠ 0 := fun h => hx ⟨hx',h⟩
  exact pow_pos (mul_pos (norm_pos_iff.mpr hv) (pow_pos (D.cutWeight_pos e x) d)) 2

end
end Bogomolov
