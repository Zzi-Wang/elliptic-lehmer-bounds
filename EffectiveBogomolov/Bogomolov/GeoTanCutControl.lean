import Bogomolov.GeoTanRankApprox
import Bogomolov.CutMass

/-! Test quality controlled by the normalized integral of the
potential. Finite sets of tests share one tolerance. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    {ι : Type*} {G : ι → E → E →L[ℝ] E}
open InnerProductSpace

def GeoCutControl (L : Module.End ℝ E) (G : ι → E → E →L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ S T : Set A, IntegralProper P S → IntegralProper P T → T ⊆ S →
      dimension P S = dimension P T + 1 →
      ∀ (g : E → ℝ) (q : ℝ), GeoSectionData D e S g L q →
      (∀ x ∈ geoPeriodicLift D e T, g x = 0) →
      (metricCellMeasure D e T).real univ =
        q*(∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
      (∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S) ≤
        δ*q*(metricCellMeasure D e S).real univ →
      ∀ i, GeoCutApprox D e S T L (G i) q ε

theorem geo_finite_tolerance [Finite ι] {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ δ i := by
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε ≤ δ i :=
    eventually_all.mpr fun i =>
      Eventually.mono (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hδ i)) :
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ i) (fun _ h => h.le)
  exact (eventually_mem_nhdsWithin.and h).exists

theorem geoRank_control [Finite ι] (he : GeoHermitian D.toKummerPresentation e)
    (L : Module.End ℝ E) {F : ι → E → ℝ} (u : ι → E)
    (hf : ∀ i, ContDiff ℝ 2 (F i) ∧ (∀ z ∈ geoPeriods D e, ∀ x, F i (z+x) = F i x) ∧
      (∀ x, 0 ≤ F i x)) :
    GeoCutControl D e L (fun i x => F i x • rankOne ℝ (u i) (u i)) := by
  intro ε hε
  choose δ hδ h using fun i =>
    geoRank_approx D e he (u i) (hf i).1 (hf i).2.1 (hf i).2.2 hε
  obtain ⟨η,hη,hη'⟩ := geo_finite_tolerance hδ
  refine ⟨η,hη,fun S T hs ht hst hd g q hh hT hM hi i =>
    h i S T hs ht hst hd g L q hh hT hM (hi.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hη' i) hh.scale.le)
    measureReal_nonneg

def GeoRankDense (L : Module.End ℝ E) (G : E → E →L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (F : Fin n → E → ℝ) (u : Fin n → E) (δ : ℝ),
    0 < δ ∧
    (∀ i, ContDiff ℝ 2 (F i) ∧ (∀ z ∈ geoPeriods D e, ∀ x, F i (z+x) = F i x) ∧
      (∀ x, 0 ≤ F i x)) ∧
    ∀ S T : Set A, IntegralProper P S → IntegralProper P T → ∀ q : ℝ, 0 < q →
      (metricCellMeasure D e T).real univ =
        q * (∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
      (∀ i, GeoCutApprox D e S T L (fun x => F i x • rankOne ℝ (u i) (u i)) q δ) →
      GeoCutApprox D e S T L G q ε

theorem geo_control_dense [Finite ι] (he : GeoHermitian D.toKummerPresentation e)
    (hd : GeoLeviOperator (geoImag D.toKummerPresentation e) L → ∀ i, GeoRankDense D e L (G i)) :
    GeoCutControl D e L G := by
  intro ε hε
  by_cases hL : GeoLeviOperator (geoImag D.toKummerPresentation e) L
  · choose n F u δ hδ hf h using fun i => hd hL i ε hε
    choose η hη hη' using fun i => geoRank_control D e he L (u i) (hf i) (δ i) (hδ i)
    obtain ⟨A',ha,ha'⟩ := geo_finite_tolerance hη
    refine ⟨A',ha,fun S T hs ht hst hd' g q hh hT hM hi i =>
      h i S T hs ht q hh.scale hM (hη' i S T hs ht hst hd' g q hh hT hM (hi.trans ?_))⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha' i) hh.scale.le)
      measureReal_nonneg
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ h => (hL h.curvature).elim⟩

end
end Bogomolov