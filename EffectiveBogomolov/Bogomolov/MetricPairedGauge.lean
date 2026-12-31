import Bogomolov.MetricBaseline
import Bogomolov.MetricEmbedMean

/-! Pairing conjugate embeddings for the adelic determinant. Only
the value at the chosen representative of each infinite place
needs a separate construction. -/

open NumberField Module Set Matrix Filter Topology
open scoped ComplexConjugate
namespace Bogomolov
noncomputable section

variable {K I J : Type*} [Field K]

def ComplexGauge.conjugate (N : ComplexGauge J) : ComplexGauge J where
  size z := N.size (conj ∘ z)
  nonneg z := N.nonneg _
  positive z hz := N.positive _ (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i,(map_ne_zero conj).mpr hi⟩)
  scale c z := by
    rw [show conj ∘ (c • z) = conj c • (conj ∘ z) from funext fun i => map_mul _ _ _,
      N.scale,Complex.norm_conj]
  triangle z w := by
    rw [show conj ∘ (z+w) = (conj ∘ z) + (conj ∘ w) from funext fun _ => map_add _ _ _]
    exact N.triangle _ _

theorem ComplexGauge.conjugate_size (N : ComplexGauge J) (z : J → ℂ) :
    N.conjugate.size (conj ∘ z) = N.size z :=
  congrArg N.size (funext fun _ => Complex.conj_conj _)

variable [Fintype J] [DecidableEq J]

theorem ComplexGauge.conjugate_det (N : ComplexGauge J) :
    N.conjugate.unitDet = N.unitDet := by
  have he (Z : Matrix J J ℂ) : ‖((starRingEnd ℂ).mapMatrix Z).det‖ = ‖Z.det‖ := by
    rw [← RingHom.map_det,Complex.norm_conj]
  apply le_antisymm
  · obtain ⟨Z,hZ,h⟩ := N.conjugate.unitDet_exists
    rw [← h,← he]
    exact N.det_le (fun i => hZ i)
  · obtain ⟨Z,hZ,h⟩ := N.unitDet_exists
    rw [← h,← he]
    refine N.conjugate.det_le fun i => ?_
    exact (N.conjugate_size (Z.col i)).trans_le (hZ i)

theorem ComplexGauge.conjugate_logDet (N : ComplexGauge J) : N.conjugate.logDet = N.logDet :=
  congrArg Real.log (N.conjugate_det)

theorem metricChartLog_conj [Fintype I] (A : J → I → K) (v : K →+* ℂ) :
    archChartLog (ComplexEmbedding.conjugate v) A = archChartLog v A := by
  have he (x : K) : ‖ComplexEmbedding.conjugate v x‖ = ‖v x‖ := Complex.norm_conj _
  rw [archChartLog,archChartLog,archChartDet_eq,archChartDet_eq]
  simp only [he]

variable [IsTotallyComplex K] (G : InfinitePlace K → ComplexGauge J)

open scoped Classical in
def metricPairedGauge : ConjugateGauge K J where
  gauge v := if (InfinitePlace.mk v).embedding = v then G (InfinitePlace.mk v)
    else (G (InfinitePlace.mk v)).conjugate
  conjugate v z := by
    have h : (starRingEnd ℂ).comp v = ComplexEmbedding.conjugate v := rfl
    have hne : ComplexEmbedding.conjugate v ≠ v :=
      fun hv => IsTotallyComplex.complexEmbedding_not_isReal v (ComplexEmbedding.isReal_iff.mpr hv)
    rw [h,InfinitePlace.mk_conjugate_eq]
    rcases InfinitePlace.embedding_mk_eq v with hv|hv
    · rw [ite_eq_left hv,ite_eq_right (hv.trans_ne hne.symm)]
      exact ComplexGauge.conjugate_size _ _
    · rw [ite_eq_right (hv.trans_ne hne),ite_eq_left hv]
      rfl

omit [Fintype J] [DecidableEq J] in
theorem metricPairedGauge_embedding (v : InfinitePlace K) :
    (metricPairedGauge G).gauge v.embedding = G v := by
  classical
  simp [metricPairedGauge,InfinitePlace.mk_embedding]

theorem metricPairedGauge_logDet (v : K →+* ℂ) :
    ((metricPairedGauge G).gauge v).logDet = (G (InfinitePlace.mk v)).logDet := by
  unfold metricPairedGauge
  dsimp only
  split
  · rfl
  · exact ComplexGauge.conjugate_logDet _

variable [NumberField K] [Fintype I]

theorem metricPairedGauge_shift (A : J → I → K) :
    archDetShift A (metricPairedGauge G) =
      archMean (fun v => (G v).logDet - archChartLog v.embedding A) := by
  classical
  rw [← embeddingMean_places,embeddingMean,archDetShift]
  let e := (conjugateEquiv K ℂ).trans (RingHom.equivRatAlgHom K ℂ).symm
  rw [← e.sum_comp (fun v => (G (InfinitePlace.mk v)).logDet -
    archChartLog (InfinitePlace.mk v).embedding A)]
  apply congrArg (· / (finrank ℚ K : ℝ))
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((metricPairedGauge G).gauge (e i)).logDet - archChartLog (e i) A = _
  rw [metricPairedGauge_logDet]
  rcases InfinitePlace.embedding_mk_eq (e i) with h|h
  · rw [h]
  · rw [h,metricChartLog_conj]

theorem metricPairedGauge_shift_lower (A : J → I → K) {C : ℝ}
    (h : ∀ v : InfinitePlace K, C ≤ (G v).logDet - archChartLog v.embedding A) :
    C ≤ archDetShift A (metricPairedGauge G) := by
  rw [metricPairedGauge_shift]
  conv_lhs => rw [← archMean_const (K := K) C]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (archWeight_pos v).le

theorem metricPairedGauge_shift_change (W : InfinitePlace K → ComplexGauge J) (A : J → I → K) :
    archDetShift A (metricPairedGauge G) - archDetShift A (metricPairedGauge W) =
      archMean (fun v => (G v).logDet - (W v).logDet) := by
  rw [metricPairedGauge_shift,metricPairedGauge_shift,archMean,archMean,archMean,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

end
end Bogomolov
