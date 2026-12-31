import Bogomolov.GeoTanSectionBound

/-! Uniform local upper bound for weighted sections on complex
cycles. The constant is independent of the section, degree, centre
and perturbation parameter in the prescribed bounded interval. -/
namespace Bogomolov
open Set Module Filter Topology MvPolynomial MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : polarizationSpace H ≃ₗ[ℝ] E) (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)
    (S : Set A) (hs : IntegralProper P S) (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)

include hQ he hs hF hper
theorem geo_weighted_section_mean (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ B → ∀ n : ℕ, 0 < n →
      ∀ p : MvPolynomial I ℂ, p.IsHomogeneous n →
      ∀ z ∈ geoPeriodicLift H e S, geoWeightedSection H Q e F t p n z ≤
        C * (n:ℝ)^dimension P S * ∫ x in geoCell H e,
          geoWeightedSection H Q e F t p n x ∂geoCycleMeasure H e S := by
  obtain ⟨K,hK,hb⟩ := geoSecond_bound H e F hF hper
  let M := (dimension P S:ℝ) * (4 * (Real.pi + |B| * K))
  have hM : 0 ≤ M := by unfold M; positivity
  have hJ : GeoHermitian H.toKummerPresentation e := by
    intro u
    rw [← canonicalRotation_apply H Q e he,LinearIsometryEquiv.norm_map]
  obtain ⟨C,hC,h⟩ := geo_cycle_mean_value H e hJ hs hM
  refine ⟨C,hC,fun t ht n hn p hp z hz => ?_⟩
  by_cases h₀ : ∃ x ∈ S, eval (P x) p ≠ 0
  · exact h n hn _ (geoWeightedSection_smooth H Q hQ e F t hp hF) (fun _ => sq_nonneg _)
      (geoWeightedSection_periodic H Q e F t p n hper)
      (geoWeightedSection_lap H Q hQ e he F hs hp h₀ hF (ht.trans (le_abs_self _)) hb) z hz
  · have h₁ : eval (P (geoUniform H e z)) p = 0 :=
      Classical.byContradiction (fun hh => h₀ ⟨_,hz,hh⟩)
    rw [geoWeightedSection,geo_section_zero H Q hQ hp (a := e.symm z) h₁,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem geo_weighted_curve_mean (hd : dimension P S = 1) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ B → ∀ n : ℕ, 0 < n →
      ∀ p : MvPolynomial I ℂ, p.IsHomogeneous n →
      ∀ z ∈ geoPeriodicLift H e S, geoWeightedSection H Q e F t p n z ≤
        C * n * ∫ x in geoCell H e,
          geoWeightedSection H Q e F t p n x ∂geoCycleMeasure H e S := by
  simpa only [hd,pow_one] using geo_weighted_section_mean H Q hQ e he S hs F hF hper B

end
end Bogomolov