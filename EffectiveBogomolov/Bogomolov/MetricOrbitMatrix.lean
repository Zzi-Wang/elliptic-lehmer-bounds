import Bogomolov.MetricOrbitTests

/-! Reconstruction of a continuous operator from all of its real
matrix entries in a fixed orthonormal basis. -/

open Set Module LinearMap InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def metricOrbitMatrix (s : Bool) (p : MetricOrbitTest E → ℝ) : E →L[ℝ] E :=
  let b := stdOrthonormalBasis ℝ E
  ∑ j, ∑ i, p (Sum.inr (Sum.inr (s,i,j))) • rankOne ℝ (b i) (b j)

theorem metricOrbitMatrix_continuous (s : Bool) :
    Continuous (metricOrbitMatrix (E := E) s) := by
  unfold metricOrbitMatrix
  exact continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun i _ => (continuous_apply _).smul continuous_const

theorem metricOrbitMatrix_eq (s : Bool) (p : MetricOrbitTest E → ℝ) (Q : E →L[ℝ] E)
    (hp : ∀ i j, p (Sum.inr (Sum.inr (s,i,j))) =
      ⟪stdOrthonormalBasis ℝ E i,Q (stdOrthonormalBasis ℝ E j)⟫) :
    metricOrbitMatrix (E := E) s p = Q := by
  let b := stdOrthonormalBasis ℝ E
  apply ContinuousLinearMap.ext
  intro x
  have he (j : Fin (finrank ℝ E)) :
      (∑ i, (⟪b i,Q (b j)⟫ • rankOne ℝ (b i) (b j)) x) = ⟪b j,x⟫ • Q (b j) := by
    calc
      _ = ⟪b j,x⟫ • (∑ i, ⟪b i,Q (b j)⟫ • b i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ⟪b i,Q (b j)⟫ • (⟪b j,x⟫ • b i) = _
        rw [smul_comm]
      _ = _ := by rw [b.sum_repr']
  unfold metricOrbitMatrix
  dsimp only
  have hsum {ι : Type} [Fintype ι] (F : ι → E →L[ℝ] E) : (∑ i, F i) x = ∑ i, F i x :=
    map_sum (ContinuousLinearMap.apply ℝ E x) F Finset.univ
  simp_rw [hsum,hp]
  change (∑ j, ∑ i, (⟪b i,Q (b j)⟫ • rankOne ℝ (b i) (b j)) x) = Q x
  simp_rw [he,← map_smul]
  rw [← map_sum,b.sum_repr']


def metricOrbitForm (U V : Module.End ℝ E) (W : SquareWeights) (t : ℝ)
    (p : MetricOrbitTest E → ℝ) :=
  metricProjectedForm (metricOrbitMatrix (E := E) true p) (metricOrbitMatrix (E := E) false p)
    (p (Sum.inl ())) (p (Sum.inr (Sum.inl ()))) U V W t

theorem metricOrbitForm_continuous (U V : Module.End ℝ E) (W : SquareWeights) (t : ℝ) :
    Continuous (metricOrbitForm U V W t) := by
  let A := (W.a:ℝ) • (adjoint U * U)
  let B := arithPadded (adjoint V * V) W.b W.l
  let C := (W.b:ℝ) • (adjoint V * V)
  let Q := metricOrbitMatrix (E := E) true
  let R := metricOrbitMatrix (E := E) false
  have hQ : Continuous Q := metricOrbitMatrix_continuous _
  have hR : Continuous R := metricOrbitMatrix_continuous _
  change Continuous (fun p : MetricOrbitTest E → ℝ =>
    2*t*(((W.p:ℝ)-W.q)*p (Sum.inl ())*metricTraceForm B (Q p) -
      metricCrossForm A C (Q p) (Q p)) +
    t^2/(2*Real.pi) * p (Sum.inr (Sum.inl ())) * metricTraceForm B (R p))
  fun_prop

end
end Bogomolov
