import Bogomolov.MetricCutPolar

/-! From a general continuous periodic tensor test to a finite
family of smooth nonnegative tests on rank-one projections. No
number of tests or tolerance depends on the input cycles. -/

open Set Module LinearMap MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (L : Module.End ℝ E)
    (hL : GeoLeviOperator (geoImag H.toKummerPresentation e) L)
    (G : E → E →L[ℝ] E) (hG : Continuous G)
    (hp : ∀ z ∈ geoPeriods H e, ∀ x, G (z+x) = G x)

include hL hG hp in
theorem metricCutControlled_all : MetricCutControlled H e L G := by
  let b := stdOrthonormalBasis ℝ E
  let c := fun i j x => ⟪b i,G x (b j)⟫
  let g := fun i j x => c i j x • rankOne ℝ (b i) (b j)
  have hc (i j) : Continuous (c i j) := continuous_const.inner (hG.clm_apply continuous_const)
  have hg (i j) : Continuous (g i j) := (hc i j).smul continuous_const
  have ht (i j) : MetricCutControlled H e L (g i j) :=
    metricCutControlled_tensor H e L hL _ _ (hc i j) (fun z hz x => by unfold c; rw [hp z hz])
  have he : G = ∑ j, ∑ i, g i j := by
    funext x
    let p : MetricOrbitTest E → ℝ := Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) (fun a => c a.2.1 a.2.2 x))
    simp only [Finset.sum_apply]
    exact (metricOrbitMatrix_eq true p (G x) (fun _ _ => rfl)).symm
  rw [he]
  refine metricCutControlled_sum _ _ (fun j =>
    metricCutControlled_sum _ _ (fun i => ht i j) (fun i => hg i j)) (fun j => ?_)
  rw [show (∑ i, g i j) = (fun x => ∑ i, g i j x) from funext fun _ => Finset.sum_apply ..]
  exact continuous_finsetSum _ fun i _ => hg i j

include hL hG hp in
theorem metricCutTests {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (F : Fin n → E → ℝ) (u : Fin n → E) (δ : ℝ), 0 < δ ∧
      (∀ i, ContDiff ℝ 2 (F i) ∧ (∀ z ∈ geoPeriods H e, ∀ x, F i (z+x) = F i x) ∧
        (∀ x, 0 ≤ F i x)) ∧
      ∀ S T : Set A, IntegralProper P S → IntegralProper P T → ∀ q : ℝ, 0 < q →
        (metricCellMeasure H e T).real univ =
          q*(∫ x, geoLeviTrace H e S L x ∂metricCellMeasure H e S) →
        (∀ i, GeoCutApprox H e S T L (fun x => F i x • rankOne ℝ (u i) (u i)) q δ) →
        GeoCutApprox H e S T L G q ε :=
  metricCutControlled_all H e L hL G hG hp ε hε

end
end Bogomolov
