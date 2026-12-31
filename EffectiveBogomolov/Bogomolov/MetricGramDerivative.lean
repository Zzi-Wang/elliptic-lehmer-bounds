import Bogomolov.MetricPowerPencil

/-! First variation of a graph polarization. The compact set of
unit frames admits a common open parameter interval on which all
Gram determinants stay positive and their square roots have bounded
derivatives. -/

open Set Filter Topology Matrix MeasureTheory Module Metric
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] [DecidableEq κ] (U : Module.End ℝ E)

def metricGramMatrix (U : Module.End ℝ E) (T : κ → E) :=
  gram ℝ (fun i => U (T i))

def metricGramRate (t : ℝ) (T : κ → E) :=
  geoDetDelta (1+t • metricGramMatrix U T) (metricGramMatrix U T) /
    (2 * metricGramPencil U T t)

theorem metricGramPencil_zero (T : κ → E) : metricGramPencil U T 0 = 1 := by
  simp [metricGramPencil]

theorem metricGramPencil_deriv_zero (T : κ → E) :
    HasDerivAt (metricGramPencil U T) ((metricGramMatrix U T).trace/2) 0 := by
  refine ((geo_det_initial (metricGramMatrix U T)).sqrt (by simp)).congr_deriv ?_
  simp

theorem metricGramPencil_deriv (T : κ → E) {t : ℝ} (ht : 0 < metricGramPencil U T t) :
    HasDerivAt (metricGramPencil U T) (metricGramRate U t T) t := by
  let A := metricGramMatrix U T
  have h : HasDerivAt (fun s : ℝ => (1+s • A).det) (geoDetDelta (1+t • A) A) t := by
    simp only [Matrix.det_apply',geoDetDelta]
    apply HasDerivAt.fun_sum
    intro σ _
    refine (HasDerivAt.fun_finsetProd (f := fun i (s:ℝ) => (1+s • A) (σ i) i)
      (f' := fun i => A (σ i) i) (u := Finset.univ) ?_).const_mul _
    intro i _
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa using ((hasDerivAt_id' t).mul_const (A (σ i) i)).const_add ((1 : Matrix κ κ ℝ) (σ i) i)
  exact h.sqrt (Real.sqrt_pos.mp ht).ne'

theorem metricGramRate_zero (T : κ → E) :
    metricGramRate U 0 T = (metricGramMatrix U T).trace/2 :=
  (metricGramPencil_deriv U T (t := 0) (by rw [metricGramPencil_zero]; exact one_pos)).unique
    (metricGramPencil_deriv_zero U T)

variable [FiniteDimensional ℝ E]

omit [Fintype κ] [DecidableEq κ] in
theorem metricGramMatrix_continuous : Continuous (metricGramMatrix (κ := κ) U) := by
  have hu := LinearMap.continuous_of_finiteDimensional U
  apply continuous_matrix
  intro i j
  simp only [metricGramMatrix,gram_apply]
  have h (i : κ) : Continuous (fun T : κ → E => U (T i)) := hu.comp (continuous_apply i)
  exact (h i).inner (h j)

theorem metricGramPencil_continuous :
    Continuous (fun p : ℝ × (κ → E) => metricGramPencil U p.2 p.1) := by
  exact (continuous_const.add (continuous_fst.smul
    ((metricGramMatrix_continuous U).comp continuous_snd))).matrix_det.sqrt

theorem metricGramRate_continuous {S : Set (ℝ × (κ → E))}
    (hS : ∀ p ∈ S, 0 < metricGramPencil U p.2 p.1) :
    ContinuousOn (fun p => metricGramRate U p.1 p.2) S := by
  let A := fun p : ℝ × (κ → E) => metricGramMatrix U p.2
  let B := fun p : ℝ × (κ → E) => 1+p.1 • A p
  have hA : Continuous A := (metricGramMatrix_continuous U).comp continuous_snd
  have hB : Continuous B := continuous_const.add (continuous_fst.smul hA)
  have hh : Continuous (fun p => geoDetDelta (B p) (A p)) := by
    unfold geoDetDelta
    fun_prop
  exact hh.continuousOn.div (continuous_const.mul (metricGramPencil_continuous U)).continuousOn
    (fun p hp => mul_ne_zero two_ne_zero (hS p hp).ne')

theorem metricGramRate_bound :
    ∃ (J : Set ℝ) (C : ℝ), J ∈ 𝓝 0 ∧ ∀ T : κ → E, Orthonormal ℝ T → ∀ t ∈ J,
      0 < metricGramPencil U T t ∧ ‖metricGramRate U t T‖ ≤ C := by
  have _ := FiniteDimensional.proper_real (κ → E)
  let B := closedBall (0 : κ → E) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  let S := {p : ℝ × (κ → E) | 0 < metricGramPencil U p.2 p.1}
  have hS : IsOpen S := isOpen_lt continuous_const (metricGramPencil_continuous U)
  have hi : {(0:ℝ)} ×ˢ B ⊆ S := by
    rintro ⟨x,T⟩ ⟨hx,_⟩
    change x = 0 at hx
    change 0 < metricGramPencil U T x
    rw [hx,metricGramPencil_zero]
    exact one_pos
  obtain ⟨V,W,hV,_,hv,hw,h⟩ := generalized_tube_lemma isCompact_singleton hB hS hi
  obtain ⟨J,hJ,h₀,hj⟩ := exists_compact_subset hV (hv (mem_singleton 0))
  have hu : J ×ˢ B ⊆ S := (Set.prod_mono hj hw).trans h
  obtain ⟨C,hc⟩ := (hJ.prod hB).exists_bound_of_continuousOn
    (metricGramRate_continuous U (fun _ hp => hu hp))
  refine ⟨J,C,mem_interior_iff_mem_nhds.mp h₀,fun T ho t ht => ?_⟩
  have hT : T ∈ B := by
    unfold B
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (ho.norm_eq_one i).le
  exact ⟨hu (show (t,T) ∈ J ×ˢ B from ⟨ht,hT⟩),hc (t,T) ⟨ht,hT⟩⟩

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → κ → E}

theorem metricGramPencil_integral_deriv (hm : ∀ i, Measurable (fun x => T x i))
    (ho : ∀ᵐ x ∂μ, Orthonormal ℝ (T x)) :
    HasDerivAt (fun t => ∫ x, metricGramPencil U (T x) t ∂μ)
      ((∫ x, (metricGramMatrix U (T x)).trace ∂μ) / 2) 0 := by
  obtain ⟨J,C,hJ,h⟩ := metricGramRate_bound (κ := κ) U
  have hT : Measurable T := Measurable.of_eval hm
  have hf (t) : Measurable (fun x => metricGramPencil U (T x) t) :=
    (metricGramPencil_continuous U).measurable.comp (measurable_const.prodMk hT)
  have hi : Integrable (fun x => metricGramPencil U (T x) 0) μ := by
    simp only [metricGramPencil_zero]
    exact integrable_const _
  have h₀ : Measurable (fun x => metricGramRate U 0 (T x)) := by
    simp only [metricGramRate_zero]
    have htr : Continuous (fun t : κ → E => (metricGramMatrix U t).trace) :=
      (metricGramMatrix_continuous U).matrix_trace
    exact (htr.measurable.comp hT).div_const _
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => metricGramPencil U (T x) t) (F' := fun t x => metricGramRate U t (T x))
    (bound := fun _ => C) hJ (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    hi h₀.aestronglyMeasurable (ho.mono fun _ hx t ht => (h _ hx t ht).2) (integrable_const _)
    (ho.mono fun _ hx t ht => metricGramPencil_deriv U _ (h _ hx t ht).1)
  simpa only [metricGramRate_zero,integral_div] using hh.2

end
end Bogomolov
