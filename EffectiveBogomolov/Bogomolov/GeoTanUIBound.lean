import Bogomolov.GeoTanUICycle

/-! Absorption on sets of small measure. A pointwise bound away
from the exceptional set suffices for an integral bound with an
arbitrarily small coefficient on the upper Laplacian bound. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem geo_cycle_absorption (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Set E, MeasurableSet U → U ⊆ geoCell D e →
      (geoCycleMeasure D e S).real U ≤ δ →
      ∀ w : E → ℝ, ContDiff ℝ 2 w → (∀ x, 0 ≤ w x) →
      (∀ z ∈ geoPeriods D e, ∀ x, w (z+x) = w x) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂geoCycleMeasure D e S, geoLap D e S w x ≤ M) →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ geoCell D e, x ∉ U → w x ≤ L) →
      (∫ y in geoCell D e, w y ∂geoCycleMeasure D e S) ≤
        2*(geoCycleMeasure D e S).real (geoCell D e)*L + ε*M := by
  obtain ⟨N,B,hN,hB,h⟩ := geo_cycle_absorb_bound D e he hs
  have _ := geoCycle_finite_compacts D e hs
  let σ := geoCycleMeasure D e S
  let d := dimension P S
  let R := geoRieszFactor d
  have hR : 0 < R := by unfold R geoRieszFactor; positivity
  let a := 1 + 2*B/(R*ε)
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha' := zero_lt_one.trans_le ha
  have he' : B/a ≤ R/2*ε := by
    rw [div_le_iff₀ ha']
    have hl : 2*B ≤ a*(R*ε) := by
      unfold a
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    linarith
  refine ⟨(R/2)/(a^d*N),by positivity,fun U hu hsub hδ w hw hp hper M h₀ hM L hL hb => ?_⟩
  let H := ∫ y in geoCell D e, w y ∂σ
  have hh : 0 ≤ H := integral_nonneg fun _ => hp _
  have hk : σ.real U * a^d * N ≤ R/2 := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hδ
  have h₁ : R * (∫ y in U, w y ∂σ) ≤ R/2 * H + R/2*ε*M := by
    refine (h U hu hsub a ha w hw hp hper M h₀ hM).trans (add_le_add
      (mul_le_mul_of_nonneg_right hk hh) ?_)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right he' h₀
  have h₂ : H ≤ (∫ y in U, w y ∂σ) + σ.real (geoCell D e)*L := by
    have hi : IntegrableOn w (geoCell D e) σ := geoCell_integrable D e hw.continuous.locallyIntegrable
    rw [add_comm,← sub_le_iff_le_add]
    unfold H
    rw [← setIntegral_sdiff hu hi hsub]
    have hx : σ (geoCell D e) ≠ ⊤ := geoCycle_cell_finite D e hs
    rw [← smul_eq_mul,← setIntegral_const]
    refine (setIntegral_mono_on (hi.mono_set sdiff_subset)
      ((integrableOn_const hx).mono_set sdiff_subset)
      ((geoCell_measurable D e).diff hu) (fun y hy => hb _ hy.1 hy.2)).trans ?_
    exact setIntegral_mono_set (integrableOn_const hx) (ae_of_all _ fun _ => hL)
      (ae_of_all _ fun _ h => h.1)
  change H ≤ 2*σ.real (geoCell D e)*L + ε*M
  apply le_of_mul_le_mul_left _ hR
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hR.le]

end
end Bogomolov