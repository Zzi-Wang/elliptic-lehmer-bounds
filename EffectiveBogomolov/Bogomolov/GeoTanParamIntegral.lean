import Bogomolov.GeoTanCellRep

/-! Integration over a regular period cell by holomorphic parametrizations.
All formulas allow arbitrary real frames. In a unitary frame the real
area factor will reduce to the complex Gram determinant. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {D : PolarizedModel P}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S T : Set A} {B : Set E}

variable (C : GeoDissection D e S B)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem GeoDissection.mapsTo (n : ℕ) : MapsTo (C.chart n).param (C.piece n) B := by
  intro z hz
  refine (show _ ⊆ B from C.cover.subset) (mem_iUnion.mpr ⟨n,mem_image_of_mem _ hz⟩ :
    (C.chart n).param z ∈ ⋃ k, (C.chart k).param '' C.piece k)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem GeoDissection.unique {X : Type*} {p : E → X} {U : Set X}
    (hp : BijOn p B U) {x : X} (hx : x ∈ U) :
    ∃! a : ℕ × GeoParam (dimension P S),
      a.2 ∈ C.piece a.1 ∧ p ((C.chart a.1).param a.2) = x := by
  obtain ⟨y,hy,rfl⟩ := hp.2.2 hx
  rw [← C.cover] at hy
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hy
  refine ⟨⟨i,u⟩,⟨hu,rfl⟩,?_⟩
  rintro ⟨j,v⟩ ⟨hv,he⟩
  have he' := hp.2.1 (C.mapsTo j hv) (C.mapsTo i hu) he
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (C.disjoint hne) (mem_image_of_mem _ hv)
      ⟨u,hu,he'.symm⟩
  subst j
  exact Prod.ext rfl ((C.chart i).inj (C.withinChart i hv) (C.withinChart i hu) he')

theorem geoParam_rank (d : ℕ) : finrank ℝ (GeoParam d) = 2*d := by
  rw [geo_real_double]
  simp [GeoParam]

theorem GeoDissection.lintegral {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in B, g y ∂geoArea E (2*dimension P S) =
      ∑' n, ∫⁻ z in C.piece n, ENNReal.ofReal (areaFactor (C.chart n).param z) *
        g ((C.chart n).param z) ∂volume := by
  conv_lhs => rw [← C.cover,lintegral_iUnion C.imageMeasurable C.disjoint]
  refine tsum_congr fun n => geo_area_lintegral (geoParam_rank _) (C.measurable n)
    (fun _ h => ((C.chart n).smooth (C.withinChart n h)).contDiffAt)
    ((C.chart n).inj.mono (C.withinChart n))
    (fun _ h => (C.chart n).immersion _ (C.withinChart n h)) hg

theorem GeoDissection.integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : IntegrableOn g B (geoArea E (2*dimension P S))) :
    ∫ y in B, g y ∂geoArea E (2*dimension P S) =
      ∑' n, ∫ z in C.piece n, areaFactor (C.chart n).param z •
        g ((C.chart n).param z) ∂volume := by
  conv_lhs => rw [← C.cover,integral_iUnion C.imageMeasurable C.disjoint (by rw [C.cover]; exact hg)]
  refine tsum_congr fun n => geo_area_integral (geoParam_rank _) (C.measurable n)
    (fun _ h => ((C.chart n).smooth (C.withinChart n h)).contDiffAt)
    ((C.chart n).inj.mono (C.withinChart n))
    (fun _ h => (C.chart n).immersion _ (C.withinChart n h)) ?_
  exact (hg.mono_set (mapsTo_iff_image_subset.mp (C.mapsTo n))).aestronglyMeasurable

variable (K : GeoDissection D e S (geoCell D e ∩ geoPeriodicLift D e T))

theorem GeoDissection.cell_volume (hs : IntegralProper P S) (hr : T ⊆ geoRegular P S)
    (ht : @IsClosed _ (zariski P) (S \ T)) (hne : T.Nonempty) :
    ∑' n, ∫⁻ z in K.piece n, ENNReal.ofReal (areaFactor (K.chart n).param z) ∂volume =
      ENNReal.ofReal ((geoCycleMeasure D e S).real (geoCell D e)) := by
  have h := K.lintegral (g := fun _ => 1) measurable_const
  simp only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  rw [Measure.real_def,ENNReal.ofReal_toReal (geoCycle_cell_finite D e hs),← h]
  have he := congrArg (fun μ : Measure E => μ univ) (geoCycle_restrict_regular D e hs hr ht hne
    (geoCell D e)).symm
  simpa only [Measure.restrict_apply_univ] using he

end
end Bogomolov