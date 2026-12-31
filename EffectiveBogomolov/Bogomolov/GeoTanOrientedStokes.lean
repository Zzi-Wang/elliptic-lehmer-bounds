import Bogomolov.GeoTanOrientedPatch

/-! An exact differential in any one row integrates to zero on a
complex cycle, even with singularities. The periodic statement is
obtained by a compactly supported partition of unity. -/
namespace Bogomolov
open Set Filter Module MeasureTheory Topology Matrix
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S) (L : GeoRows (GeoPair (dimension P S)) E)
    (i : GeoPair (dimension P S))

theorem GeoOrientation.window (hs : IntegralProper P S) (C : GeoLiftPatch D e S)
    {s K : Set (GeoParam (dimension P S))} (ho : IsOpen s)
    (hK : IsCompact K) (hk : K ⊆ s) (hw : s ⊆ C.window)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hcov : ∀ y ∈ geoPeriodicLift D e S, y ∈ tsupport f → y ∈ C.param '' K) :
    (O.current L i).test f = 0 := by
  let J := O.current L i
  have h₀ : ∀ᵐ y ∂geoCycleMeasure D e S, y ∉ C.param '' s → J.field y (fderiv ℝ f y) = 0 := by
    filter_upwards [geoCycle_mem D e hs.closed] with y hy
    exact fun hn => J.off_support (fun hu => hn (image_mono hk (hcov y hy hu)))
  let b := geoParamBasis (dimension P S)
  let g := f ∘ C.param
  let G := fun j => L j ∘ C.param
  have hG (z) (hz : z ∈ s) (j) : AnalyticAt ℝ (G j) z :=
    ((L j).analyticAt _).comp (C.smooth (hw hz))
  have hg (z) (hz : z ∈ s) : ContDiffAt ℝ 1 g z :=
    hf.contDiffAt.comp z (C.smooth (hw hz)).contDiffAt
  have hz (z) (hz : z ∈ s) (hne : z ∉ K) : g z = 0 := by
    by_contra hn
    obtain ⟨w,hw',he⟩ := hcov _ (C.inside (hw hz)) (subset_tsupport f hn)
    exact hne ((C.inj (hw (hk hw')) (hw hz) he) ▸ hw')
  unfold GeoCurrent.test
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h₀,
    C.integral ho.measurableSet hw (J.measurable _ hf)]
  refine (integral_congr_ae ?_).trans (geo_row_window b i ho hK hk hG hg hz)
  filter_upwards [ae_restrict_mem ho.measurableSet,C.oriented O hs ho.measurableSet hw] with z hz' he
  let T := fderiv ℝ C.param z ∘ b
  have hd := (C.smooth (hw hz')).differentiableAt
  have he' : geoDMatrix b G z = geoRowMatrix L T := by
    ext j k
    rw [geoDMatrix,Matrix.of_apply,show G j = L j ∘ C.param from rfl,
      ((L j).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  have hfg : fderiv ℝ g z ∘ b = fderiv ℝ f (C.param z) ∘ T := by
    unfold g
    rw [fderiv_comp _ (hf.differentiable one_ne_zero _) hd]
    rfl
  let M := Function.update L i (fderiv ℝ f (C.param z))
  change areaFactor C.param z * O.jac M (C.param z) =
    ((geoDMatrix b G z).updateRow i (fderiv ℝ g z ∘ b)).det
  rw [he M,he',hfg,geoRowMatrix_update]

theorem GeoOrientation.local (hs : IntegralProper P S) (a : E)
    (ha : geoUniform D e a ∈ geoRegularOpen P S) :
    ∃ U ∈ 𝓝 a, ∀ g : E → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ U → (O.current L i).test g = 0 := by
  obtain ⟨C,U,_,ha',hc⟩ := geo_complex_patch D e hs (geoRegularOpen_subset _ _ ha)
  obtain ⟨z,hz,rfl⟩ := hc ⟨ha',ha.1⟩
  obtain ⟨s,K,ho,hK,hk,hw,_,he⟩ := C.compact_near hs hz ha
  refine ⟨_,he,fun f hf h => O.window L i hs C ho hK hk hw hf ?_⟩
  exact fun _ hy hf' => h hf' hy

theorem GeoOrientation.stokes (hs : IntegralProper P S) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : (O.current L i).test f = 0 :=
  geo_current_stokes D e _ hs (O.local L i hs) hf hc

theorem GeoOrientation.period_stokes (hs : IntegralProper P S) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hp : ∀ u : geoPeriods D e, ∀ x, f (u.val+x) = f x) :
    ∫ x in geoCell D e, geoRowTest L (O.frame x) i (fderiv ℝ f x) ∂geoCycleMeasure D e S = 0 :=
  geo_current_periodic D e _ hs (O.local L i hs) (O.current_periodic L i) hf hp

end
end Bogomolov