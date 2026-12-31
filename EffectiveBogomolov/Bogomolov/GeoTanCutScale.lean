import Bogomolov.GeoTanCutControl

/-! The orbit level is chosen independently of the subvariety.
Only the admissible area of the exceptional set depends on it. -/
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


theorem geo_log_squared_bounds {r c : ℝ} (hr : Real.exp (-c) ≤ r) :
    0 < r^2 ∧ (-1/2:ℝ)*Real.log (r^2) ≤ c := by
  have h := Real.log_le_log (Real.exp_pos _) hr
  rw [Real.log_exp] at h
  refine ⟨pow_pos ((Real.exp_pos _).trans_le hr) 2,?_⟩
  rw [Real.log_pow]
  push_cast
  linarith

theorem geo_cell_mass_pos (hs : IntegralProper P S) :
    0 < (metricCellMeasure D e S).real univ := by
  rw [metricCellMeasure,Measure.real_def,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (geoCycle_cell_nonzero D e hs) (geoCycle_cell_finite D e hs)

def GeoCutTolerance (L : Module.End ℝ E) (G : ι → E → E →L[ℝ] E)
    (k : ℕ) (C ε : ℝ) : Prop :=
  ∀ S : Set A, IntegralProper P S → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ T : Set A, IntegralProper P T → T ⊆ S → dimension P S = dimension P T+1 →
    ∀ d : ℕ, 0 < d → ∀ r : E → ℝ,
    GeoSectionData D e S (fun x => (r x)^2) L (d*graphScale k) →
    (∀ x ∈ geoPeriodicLift D e T, r x = 0) →
    (metricCellMeasure D e T).real univ =
      (d*graphScale k)*(∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
    ∀ U : Set E, MeasurableSet U → (metricCellMeasure D e S).real U ≤ ρ →
    (∀ x, 0 ≤ r x) → (∀ x, r x ≤ Real.exp (d*(C+1))) →
    (∀ x ∉ U, Real.exp (-(d*(C+1))) ≤ r x) →
    ∀ i, GeoCutApprox D e S T L (G i) (d*graphScale k) ε

theorem geo_cut_quality {d C M δ X A : ℝ}
    (hd : 1 ≤ d) (hM : 0 < M) (hδ : 0 < δ) (hX : 0 < X) (hA : 0 ≤ A)
    (h : (5*C+8)/(δ/2) ≤ X) :
    (5*(d*(C+1))+3)*M + (δ/2*M/(2*Real.pi*A+1))*(2*Real.pi*(d*X)*A) ≤ δ*(d*X)*M := by
  have hd₀ := zero_lt_one.trans_le hd
  have h₁ : 5*(d*(C+1))+3 ≤ δ/2*(d*X) := by
    have hl := (div_le_iff₀ (by positivity : 0 < δ/2)).mp h
    nlinarith [mul_le_mul_of_nonneg_left hl hd₀.le]
  have h₂ : (δ/2*M/(2*Real.pi*A+1))*(2*Real.pi*(d*X)*A) ≤ δ/2*M*(d*X) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [show 0 < δ*M*d*X by positivity]
  linarith [mul_le_mul_of_nonneg_right h₁ hM.le]

theorem geo_cut_tolerance (he : GeoHermitian D.toKummerPresentation e)
    (h : GeoCutControl D e L G) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ k in atTop, GeoCutTolerance D e L G k C ε := by
  obtain ⟨δ,hδ,hδ'⟩ := h ε hε
  filter_upwards [graphScale_tendsto.eventually (eventually_ge_atTop ((5*C+8)/(δ/2)))]
    with k hk S hs
  have hM := geo_cell_mass_pos D e hs
  have hA := geoLeviBound_nonneg L
  obtain ⟨ρ,hρ,hρ'⟩ := geo_log_l1_bound D e he hs
    (show 0 < δ/2*(metricCellMeasure D e S).real univ/(2*Real.pi*geoLeviBound L+1)
      by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro T ht hst hdim d hd r hh hT hm U hU hu hr hb hx
  apply hδ' S T hs ht hst hdim _ _ hh (fun _ h => by rw [hT _ h,zero_pow (by decide)]) hm
  have hscale := graphScale_pos k
  have h₀ := hρ' U hU hu _ hh.smooth hh.nonneg hh.periodic
    (2 * Real.pi * (d*graphScale k) * geoLeviBound L) (by positivity)
    (hh.lap_upper he hs) (d*(C+1)) (by positivity)
    (fun x => by
      rw [two_mul,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (hr x) (hb x) _)
    (fun x _ h => geo_log_squared_bounds (hx _ h))
  exact h₀.2.trans (geo_cut_quality (by exact_mod_cast hd : 1 ≤ (d:ℝ))
    hM hδ hscale hA hk)

end
end Bogomolov