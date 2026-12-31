import Bogomolov.GeoTanMeanShear
import Bogomolov.GeoTanArchSample

/-! Rationality of the mean tangent projection on the period lattice.
Subtracting the unperturbed period from the period of a shear gives
the integral coordinate of a fixed positive multiple of the mean. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S) [Fintype ι] (b : Basis ι ℝ E)

theorem GeoOrientation.mean_periods (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S)
    (hΓ : geoPeriods D e = (Submodule.span ℤ (range b)).toAddSubgroup)
    (hω : ∀ i j, ∃ n : ℤ, ⟪O.J (b i),b j⟫ = (n:ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = geoPeriodMass D e S ∧
      ∀ v ∈ geoPeriods D e, (n:ℝ) • (geoSample D e he hs).mean v ∈ geoPeriods D e := by
  obtain ⟨n,hn,hm⟩ := O.periodMass_integer b hs hΓ hω
  refine ⟨n,hn,hm,fun v hv => ?_⟩
  rw [hΓ]
  apply (b.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  let a := b.coord i
  have hR (z) (hz : z ∈ geoPeriods D e) : geoShear a v z ∈ geoPeriods D e := by
    obtain ⟨m,h⟩ := geo_coord_integral b hΓ hz i
    rw [geoShear_apply,show a z = _ from h,Int.cast_smul_eq_zsmul]
    exact (geoPeriods D e).add_mem hz ((geoPeriods D e).zsmul_mem hv m)
  obtain ⟨k,hk⟩ := O.alternating_period b hs hΓ hω _ hR
  rw [O.shear_integral he hs,← hm] at hk
  refine ⟨k-n,?_⟩
  change ((k-(n:ℤ):ℤ):ℝ) = a ((n:ℝ) • (geoSample D e he hs).mean v)
  rw [Int.cast_sub,Int.cast_natCast,hk,map_smul,smul_eq_mul]
  ring

theorem geoSample_mean_periods (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian D.toKummerPresentation e) (hs : IntegralProper P S)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x = e (Complex.I • e.symm x))
    (hω : ∀ x y, x ∈ geoPeriods D e → y ∈ geoPeriods D e → ∃ n : ℤ, ⟪J x,y⟫ = (n:ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = geoPeriodMass D e S ∧
      ∀ v ∈ geoPeriods D e, (n:ℝ) • (geoSample D e he hs).mean v ∈ geoPeriods D e := by
  obtain ⟨O⟩ := geo_orientation D e J hJ hs
  let b := geoPeriodBasis D e
  have hb (i) : b i ∈ geoPeriods D e := by
    rw [geoPeriodBasis_span]
    exact Submodule.subset_span (mem_range_self _)
  refine O.mean_periods b he hs (geoPeriodBasis_span D e) (fun i j => ?_)
  rw [O.complex,← show J (b i) = geoImag D.toKummerPresentation e (b i) from hJ _]
  exact hω _ _ (hb i) (hb j)

end
end Bogomolov