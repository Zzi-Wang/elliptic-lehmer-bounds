import Bogomolov.GeoTanRankDefect

/-! Two small changes of opposite sign convert the one-sided
Poincaré–Lelong estimate into convergence of rank-one moments. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    (he : GeoHermitian D.toKummerPresentation e) (u : E) (t : ℝ) (ht : 0 < 1+t*‖u‖^2)
    {F : E → ℝ}
open InnerProductSpace

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem geoRank_negative (v : E) :
    ∃ a : ℝ, 0 < 1 + a*‖v‖^2 ∧ geoRankCoefficient v a < 0 := by
  let a := -(1:ℝ)/(1+‖v‖^2)
  have ha : a < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hb : 0 < 1+a*‖v‖^2 := by
    unfold a
    field_simp
    linarith
  refine ⟨a,hb,?_⟩
  rw [geoRankCoefficient,show 2*a+a^2*‖v‖^2 = a*(2+a*‖v‖^2) by ring]
  exact mul_neg_of_neg_of_pos ha (by linarith)

theorem geo_two_sides {x p n B C M : ℝ} (hp : 0 < p) (hn : n < 0)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hu : p*x ≤ B*M) (hl : n*x ≤ C*M) :
    |x| ≤ (B/p + C/(-n))*M := by
  rw [abs_le,add_mul]
  have h₁ : x ≤ B/p*M := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hp]
    exact hu
  have h₂ : -x ≤ C/(-n)*M := by
    rw [div_mul_eq_mul_div,le_div_iff₀' (neg_pos.mpr hn),neg_mul_neg]
    exact hl
  constructor <;> linarith [show 0 ≤ B/p*M by positivity,mul_nonneg (div_nonneg hc (neg_nonneg.mpr hn.le)) hm]

include he in
theorem geoRank_approx (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) (h₀ : ∀ x, 0 ≤ F x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ S T : Set A, IntegralProper P S → IntegralProper P T → T ⊆ S →
      dimension P S = dimension P T + 1 →
      ∀ (g : E → ℝ) (L : Module.End ℝ E) (q : ℝ), GeoSectionData D e S g L q →
      (∀ x ∈ geoPeriodicLift D e T, g x = 0) →
      (metricCellMeasure D e T).real univ =
        q*(∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
      (∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S) ≤
        δ*q*(metricCellMeasure D e S).real univ →
      GeoCutApprox D e S T L (fun x => F x • rankOne ℝ u u) q ε := by
  obtain ⟨a,ha,hn⟩ := geoRank_negative u
  have h₁ : 0 < 1+(1:ℝ)*‖u‖^2 := by positivity
  have h₂ : 0 < geoRankCoefficient u 1 := by unfold geoRankCoefficient; positivity
  obtain ⟨B,hB,hb⟩ := geoRank_one_side D e he u 1 h₁ hf hp h₀
  obtain ⟨C,hC,hc⟩ := geoRank_one_side D e he u a ha hf hp h₀
  let M := B/geoRankCoefficient u 1 + C/(-geoRankCoefficient u a)
  have hM : 0 ≤ M := add_nonneg (div_nonneg hB h₂.le) (div_nonneg hC (neg_nonneg.mpr hn.le))
  refine ⟨ε/(M+1),by positivity,?_⟩
  intro S T hs ht' hst hd g L q h hT hm hi
  have hq := h.scale
  have hv := geo_two_sides h₂ hn hB hC (integral_nonneg fun _ => norm_nonneg _)
    (hb S T hs ht' hst hd g L q h hT hm) (hc S T hs ht' hst hd g L q h hT hm)
  rw [GeoCutApprox,div_sub' hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq]
  refine hv.trans ((mul_le_mul_of_nonneg_left hi hM).trans ?_)
  have hle : M*(ε/(M+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact (le_of_eq (by ring : M*(ε/(M+1)*q*(metricCellMeasure D e S).real univ) =
    M*(ε/(M+1))*(metricCellMeasure D e S).real univ*q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle measureReal_nonneg) hq.le)

end
end Bogomolov