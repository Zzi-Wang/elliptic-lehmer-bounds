import Bogomolov.MetricOrbitMatrix

/-! Recover normalized probability moments from finitely many
integrals of tangential traces on the original period cell. -/

open Set Module LinearMap InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    {f : E → ℝ}

def metricOrbitValues (S : Set A) (f : E → ℝ) (i : MetricOrbitTest E) :=
  geoCutMoment H e S (metricOrbitTests f i) /
    ((dimension P S:ℝ) * (metricCellMeasure H e S).real univ)

theorem metricOrbitValues_prob (S : Set A) (f : E → ℝ) (i : MetricOrbitTest E) :
    metricOrbitValues H e S f i =
      (dimension P S:ℝ)⁻¹ *
        ∫ x, geoProjTrace (geoLiftPlane H e S x) (metricOrbitTests f i x) ∂geoProb H e S := by
  rw [metricOrbitValues,geoProb_integral,geoCutMoment,metricCellMeasure,div_eq_mul_inv,
    mul_inv,Measure.real_def,Measure.restrict_apply_univ,smul_eq_mul,Measure.real_def]
  ring

omit [Fintype I] [DecidableEq I] [AddCommGroup A] [MeasurableSpace E] [BorelSpace E] in
theorem metricProjection_trace (V : Submodule ℝ E) :
    geoProjTrace V (ContinuousLinearMap.id ℝ E) = (finrank ℝ V:ℝ) := by
  obtain ⟨ho,ht⟩ := geoChosenFrame_spec (W := V) rfl
  rw [geoProjTrace_orthonormal ho ht]
  simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,ho.norm_eq_one,one_pow]
  simp

include hs in
theorem metricOrbitValues_mean (hd : 0 < dimension P S) (f : E → ℝ) :
    metricOrbitValues H e S f (Sum.inl ()) = metricMean H e S f := by
  rw [metricOrbitValues_prob,← integral_const_mul,metricMean]
  apply integral_congr_ae
  filter_upwards [(geoProb_ae_iff H e hs).mpr (metricCellMeasure_regular H e hs)] with x hx
  dsimp only [metricOrbitTests,Sum.elim_inl]
  rw [metricProjTrace_smul,metricProjection_trace,geoLiftPlane,geoPlane_rank _ _ hx]
  push_cast
  field_simp

theorem metricOrbitValues_laplacian (S : Set A) (f : E → ℝ) :
    metricOrbitValues H e S f (Sum.inr (Sum.inl ())) =
      (dimension P S:ℝ)⁻¹ * metricLaplacian H e S f := by
  rw [metricOrbitValues_prob,metricLaplacian]
  simp only [metricOrbitTests,Sum.elim_inr,Sum.elim_inl,metricProjTrace_smul,geoTangentialDiv]

include hs in
theorem metricProjection_entry (hf : Continuous f) (u v : E) :
    ⟪u,metricProjection H e S f v⟫ =
      ∫ x, geoProjTrace (geoLiftPlane H e S x) (f x • rankOne ℝ v u) ∂geoProb H e S := by
  let L := metricTraceForm (rankOne ℝ v u).toLinearMap
  have hi := metricProjection_integrable H e hs hf
  have h : ⟪u,metricProjection H e S f v⟫ = L (metricProjection H e S f) :=
    (metricTrace_rankOne (metricProjection H e S f).toLinearMap v u).symm
  rw [h,metricProjection,← L.integral_comp_comm hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [L]
  rw [metricProjTrace_smul,map_smul,smul_eq_mul]
  rfl

include hs in
theorem metricOrbitValues_matrix (hf : Continuous f) (s : Bool) :
    metricOrbitMatrix (E := E) s (metricOrbitValues H e S f) =
      (dimension P S:ℝ)⁻¹ • metricProjection H e S (if s then f else fun x => f x^2) := by
  apply metricOrbitMatrix_eq
  intro i j
  rw [metricOrbitValues_prob]
  let b := stdOrthonormalBasis ℝ E
  let g := if s then f else fun x => f x^2
  change _ = ⟪b i,(dimension P S:ℝ)⁻¹ • metricProjection H e S g (b j)⟫
  have h : Continuous g := by unfold g; split; exact hf; exact hf.pow 2
  rw [real_inner_smul_right,metricProjection_entry H e hs h]
  cases s <;> rfl

include hs in
theorem metricOrbitValues_form (hd : 0 < dimension P S) (hf : Continuous f)
    (U V : Module.End ℝ E) (W : SquareWeights) (t : ℝ) :
    metricOrbitForm U V W t (metricOrbitValues H e S f) =
    metricProjectedForm ((dimension P S:ℝ)⁻¹ • metricProjection H e S f)
      ((dimension P S:ℝ)⁻¹ • metricProjection H e S (fun x => f x^2))
      (metricMean H e S f) ((dimension P S:ℝ)⁻¹ * metricLaplacian H e S f) U V W t := by
  rw [metricOrbitForm,metricOrbitValues_matrix H e hs hf,metricOrbitValues_matrix H e hs hf,
    metricOrbitValues_mean H e hs hd,metricOrbitValues_laplacian]
  rfl


include hs in
theorem metricOrbitValues_curve (hd : dimension P S = 1) (hf : Continuous f)
    (U V : Module.End ℝ E) (W : SquareWeights) (t : ℝ) :
    metricOrbitForm U V W t (metricOrbitValues H e S f) = metricMomentForm H e S f U V W t := by
  rw [metricOrbitValues_form H e hs (by omega) hf,hd,Nat.cast_one,inv_one,
    one_smul,one_smul,one_mul]
  rfl

include hs in
theorem metricMomentForm_close (hd : 0 < dimension P S) (hf : Continuous f)
    (U V : Module.End ℝ E) (W : SquareWeights) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Set A, IntegralProper P T → dimension P T = 1 →
      (∀ i, |geoCutMoment H e T (metricOrbitTests f i) / (metricCellMeasure H e T).real univ -
        geoCutMoment H e S (metricOrbitTests f i) /
          ((dimension P S:ℝ) * (metricCellMeasure H e S).real univ)| ≤ δ) →
      |metricMomentForm H e T f U V W t -
        metricProjectedForm ((dimension P S:ℝ)⁻¹ • metricProjection H e S f)
          ((dimension P S:ℝ)⁻¹ • metricProjection H e S (fun x => f x^2))
          (metricMean H e S f) ((dimension P S:ℝ)⁻¹ * metricLaplacian H e S f) U V W t| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((metricOrbitForm_continuous U V W t).continuousAt (x := metricOrbitValues H e S f)) ε hε
  refine ⟨δ/2,half_pos hδ,fun T ht ht' ha => ?_⟩
  rw [← metricOrbitValues_curve H e ht ht' hf,← metricOrbitValues_form H e hs hd hf,
    ← Real.dist_eq]
  refine (h (show dist (metricOrbitValues H e T f) (metricOrbitValues H e S f) < δ from ?_)).le
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  apply (dist_pi_le_iff (half_pos hδ).le).mpr
  intro i
  rw [Real.dist_eq,metricOrbitValues,metricOrbitValues,ht',Nat.cast_one,one_mul]
  exact ha i

end
end Bogomolov
