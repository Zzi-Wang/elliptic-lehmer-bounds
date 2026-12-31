import Bogomolov.GeoTanApproximation
import Bogomolov.GeoTanGrowth

/-! The regular part is dense for the ordinary topology, not merely
the Zariski topology. Consequently every point of the full periodic
lift is a limit of points of the correct Euclidean density. -/
namespace Bogomolov
open Set Module MvPolynomial Filter Topology Metric MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) {S T : Set A}

omit [Fintype I] in
theorem geo_character_coordinate {U : Ideal (MvPolynomial I ℂ)}
    (x : (MvPolynomial I ℂ ⧸ U) →ₐ[ℂ] ℂ) (f : MvPolynomial I ℂ) :
    x (Ideal.Quotient.mk U f) = eval (x ∘ geoCoord U) f := by
  have he : x.comp (Ideal.Quotient.mkₐ ℂ U) = aeval (x ∘ geoCoord U) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [← aeval_eq_eval,← he]
  rfl

theorem geo_analytic_dense (hs : @IsIrreducible _ (zariski P) S)
    (hS : @IsClosed _ (zariski P) S)
    (hT : @IsClosed _ (zariski P) T) (ht : T ⊂ S) :
    S ⊆ @closure _ (geoTopology D.toKummerPresentation) (S \ T) := by
  let _ := geoTopology D.toKummerPresentation
  intro x hx
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset ht
  obtain ⟨d,f,hf,hmem,hne⟩ := separate_form P hT hy'
  let U := locusIdeal P S
  have _ : U.IsPrime := locus_prime hs
  let R := MvPolynomial I ℂ ⧸ U
  let q : R →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ U (aeval (P x)) (fun g hg => by
    rw [aeval_eq_eval]
    exact locus_eval P hg hx)
  have hn : Ideal.Quotient.mk U f ≠ 0 :=
    fun h => hne (locus_eval P (Ideal.Quotient.eq_zero_iff_mem.mp h) hy)
  obtain ⟨p,hp,ht⟩ := geo_character_approximation q hn (geoCoord U)
  let z := fun n => p n ∘ geoCoord U
  have he : q ∘ geoCoord U = P x := by
    funext i
    change aeval (P x) (X i : MvPolynomial I ℂ) = _
    rw [aeval_X]
  rw [he] at ht
  have hz (n) : ∀ f ∈ U, eval (z n) f = 0 := by
    intro g hg
    rw [show z n = p n ∘ geoCoord U from rfl,← geo_character_coordinate,
      Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero]
  have he' : ∀ᶠ n in atTop, z n ≠ 0 := ht.eventually_ne (D.nonzero _)
  let a := geoPull P ∘ z
  have hrep : ∀ᶠ n in atTop, ∃ c : ℂ, c ≠ 0 ∧ z n = c • P (a n) :=
    he'.mono fun n h => geoPull_rep D.toKummerPresentation h
      (fun _ hf => hz n _ (locus_antitone P (subset_univ S) hf))
  apply mem_closure_of_tendsto (geo_tendsto D.toKummerPresentation ht hrep)
  filter_upwards [he',hrep] with n hn' ha
  refine ⟨geoPull_mem D.toKummerPresentation hS hn' (hz n),fun h => hp n ?_⟩
  obtain ⟨c,_,hc⟩ := ha
  rw [geo_character_coordinate]
  change eval (z n) f = 0
  rw [hc,hf.eval_smul,locus_eval P hmem h,mul_zero]

theorem geo_analytic_regular_dense (hs : IntegralProper P S) :
    S ⊆ @closure _ (geoTopology D.toKummerPresentation) (geoRegularOpen P S) :=
  geo_analytic_dense D hs.integral hs.closed (geoBad_closed P S)
    (geoBad_strict D.closed D.nonzero hs.closed hs.integral)

variable [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)

theorem geoLift_regular_dense (hs : IntegralProper P S) :
    geoPeriodicLift D e S ⊆ closure (geoPeriodicLift D e (geoRegularOpen P S)) := by
  let _ := geoTopology D.toKummerPresentation
  exact (preimage_mono (geo_analytic_regular_dense D hs)).trans
    (geoUniform_open D e).preimage_closure_subset_closure_preimage

end
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) {S : Set A} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)

theorem geoCycle_density_dense (hs : IntegralProper P S) :
    geoPeriodicLift D e S ⊆ closure {z | RegularDensity (geoCycleMeasure D e S) (dimension P S) z} :=
  (geoLift_regular_dense D e hs).trans (closure_mono fun _ hz =>
    geoCycle_density D e hs (geoRegularOpen_subset P S hz))

theorem geoCycle_support (hs : IntegralProper P S) {a : E} (ha : a ∈ geoPeriodicLift D e S)
    {U : Set E} (hU : U ∈ 𝓝 a) : 0 < geoCycleMeasure D e S U := by
  obtain ⟨V,hV,hvo,hav⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨y,hy,hyr⟩ := mem_closure_iff.mp (geoLift_regular_dense D e hs ha) V hvo hav
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hvo.mem_nhds hy)
  obtain ⟨r,⟨hr,_⟩,hr'⟩ := ((geoCycle_local_bounds D e hs (geoRegularOpen_subset P S hyr)).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).exists
  exact hr.trans_le (measure_mono ((ball_subset_ball (le_of_lt hr')).trans (he.trans hV)))

end
end Bogomolov