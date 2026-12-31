import Bogomolov.ArithLineAverage
import Bogomolov.ArithChartFamily

/-! The field defining a final arithmetic cut, enlarged once to
support every power at every subdivision node. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {Y F I : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] {P : Y → I → F} {K L : IntermediateField ℚ F}

def arithCutField (K : IntermediateField ℚ F) (P : Y → I → F) :=
  K ⊔ (cone_field P).choose

instance arithCutField.numberField [NumberField K] (P : Y → I → F) :
    NumberField (arithCutField K P) := by
  obtain ⟨_⟩ := (cone_field P).choose_spec.1
  unfold arithCutField
  exact {}

theorem arithCutField_le (K : IntermediateField ℚ F) (P : Y → I → F) : K ≤ arithCutField K P :=
  le_sup_left

theorem arithCutField_cone (K : IntermediateField ℚ F) (P : Y → I → F) :
    ConeOver P (arithCutField K P) := (cone_field P).choose_spec.2.mono le_sup_right

variable [AddCommGroup Y] [DecidableEq I] [IsAlgClosed F]
    (H : PolarizedModel P) (u : geoEndRing H) (σ : Bool) (W : SquareWeights)
    (k N : ℕ) (X : Set (Y × Y))

abbrev arithNode (u : geoEndRing H) (σ : Bool) (W : SquareWeights) (k N i : ℕ) :=
  metricJoint P (metricNodeMap k u.val σ W N i)

def NodeCharts (L : IntermediateField ℚ F) :=
  ∀ i, i+2 ≤ 2*N →
    ChartsOver (arith_slice (arithNode H u σ W k N (i+2)) X) L ∧
    ChartsOver (arith_slice (arithNode H u σ W k N i) X) L ∧
    ChartsOver (arith_slice (diagonalSeries (arithNode H u σ W k N (i+2))
      (arithNode H u σ W k N i)) X) L

theorem arith_node_charts (K : IntermediateField ℚ F) [NumberField K] :
    ∃ L : IntermediateField ℚ F, K ≤ L ∧ Nonempty (NumberField L) ∧ IsTotallyComplex L ∧
      NodeCharts H u σ W k N X L := by
  let P₁ := fun i : Fin (2*N) => arith_slice (arithNode H u σ W k N (i.val+2)) X
  let P₂ := fun i : Fin (2*N) => arith_slice (arithNode H u σ W k N i.val) X
  obtain ⟨L,hL,hn,hc,hl⟩ := arith_common_chart_field K P₁ P₂
  exact ⟨L,hL,hn,hc,fun i hi => hl ⟨i,by omega⟩⟩

variable [NumberField K] {m : ℕ} (D : ProjectiveMetricModel P K m)
    (h : ActionField H K) (T : InfinitePlace K → MetricSquareTest P) (t : ℝ)

def ProjectiveMetricModel.lineAverage :=
  D.lineAverageOver H h u σ W k X T t (arithCutField_le K (arith_slice (segreSquare P) X))

theorem ProjectiveMetricModel.lineAverage_eq [IsTotallyComplex K] [NumberField L]
    (hL : arithCutField K (arith_slice (segreSquare P) X) ≤ L) :
    D.lineAverage H u σ W k X h T t =
      D.lineAverageOver H h u σ W k X T t ((arithCutField_le K _).trans hL) :=
  (D.lineAverageOver_extension H h u σ W k X T t (arithCutField_le _ _) hL
    (arithCutField_cone _ _)).symm

theorem ProjectiveMetricModel.lineAverage_compare {g : InfinitePlace K → ℝ} {ε : ℝ}
    (he : ∀ v : InfinitePlace K, ∀ τ : F →+* ℂ,
      ∀ hτ : τ.comp K.val.toRingHom = v.embedding,
      |D.metricLineValue H h v hτ u σ W k X (T v) t - g v| ≤ ε) :
    |D.lineAverage H u σ W k X h T t - archMean g| ≤ ε :=
  D.lineAverageOver_compare H h u σ W k X T t (arithCutField_le _ _) he

end
end Bogomolov
