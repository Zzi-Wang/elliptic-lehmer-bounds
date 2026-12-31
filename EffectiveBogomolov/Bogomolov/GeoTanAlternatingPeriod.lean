import Bogomolov.GeoTanIntegralPeriod
import Bogomolov.GeoTanShear

/-! The alternating symplectic product has integral periods whenever
the symplectic form takes integer values on the period lattice. This
remains true after any real-linear lattice endomorphism. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E)
    {Γ : AddSubgroup E} {d : ℕ}

def geoMovedRows (p : Fin d → ι × ι) (R : E →ₗ[ℝ] E) : GeoRows (GeoPair d) E :=
  fun i => (geoPairRows b p i).comp R.toContinuousLinearMap

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem geo_coord_integral (hΓ : Γ = (Submodule.span ℤ (range b)).toAddSubgroup)
    {x : E} (hx : x ∈ Γ) (i : ι) : ∃ n : ℤ, b.coord i x = (n:ℝ) := by
  rw [hΓ] at hx
  obtain ⟨n,hn⟩ := (b.mem_span_iff_repr_mem ℤ _).mp hx i
  exact ⟨n,hn.symm⟩

omit [Fintype ι] in
theorem geoMovedRows_integral (hΓ : Γ = (Submodule.span ℤ (range b)).toAddSubgroup)
    (p : Fin d → ι × ι) {R : E →ₗ[ℝ] E} (hR : ∀ x ∈ Γ, R x ∈ Γ) :
    GeoIntegralRows Γ (geoMovedRows b p R) := by
  rintro (i|i) x hx
  · exact geo_coord_integral b hΓ (hR x hx) (p i).1
  · exact geo_coord_integral b hΓ (hR x hx) (p i).2

variable [MeasurableSpace E] [BorelSpace E]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S)

theorem GeoOrientation.alternating_period (hs : IntegralProper P S)
    (hΓ : geoPeriods D e = (Submodule.span ℤ (range b)).toAddSubgroup)
    (hω : ∀ i j, ∃ n : ℤ, ⟪O.J (b i),b j⟫ = (n:ℝ))
    (R : E →ₗ[ℝ] E) (hR : ∀ x ∈ geoPeriods D e, R x ∈ geoPeriods D e) :
    ∃ n : ℤ, (n:ℝ) = ∫ x in geoCell D e, geoAlternating O.J (R ∘ O.frame x)
      ∂geoCycleMeasure D e S := by
  classical
  let d := dimension P S
  let K := Fin d → ι × ι
  let L := fun p : K => geoMovedRows b p R
  have he (x) : geoAlternating O.J (R ∘ O.frame x) =
      ∑ p : K, geoPairWeight O.J b p * O.jac (L p) x :=
    geoAlternating_expansion O.J b _
  choose c hc using hω
  have h (p : K) : ∃ n : ℤ, (n:ℝ) = geoPairWeight O.J b p * O.total (L p) := by
    obtain ⟨m,hm⟩ := O.integral_period (L p) hs (geoMovedRows_integral b hΓ p hR)
    refine ⟨(∏ i, c (p i).1 (p i).2)*m,?_⟩
    rw [Int.cast_mul,Int.cast_prod,hm,geoPairWeight]
    simp_rw [hc]
  choose a ha using h
  refine ⟨∑ p : K, a p,?_⟩
  simp_rw [he]
  rw [Int.cast_sum,integral_finsetSum _ (fun p _ => (O.integrable (L p) hs).const_mul _)]
  exact Finset.sum_congr rfl fun p _ => (ha p).trans (integral_const_mul _ _).symm

end
end Bogomolov