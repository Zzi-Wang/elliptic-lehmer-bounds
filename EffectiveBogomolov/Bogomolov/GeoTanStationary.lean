import Bogomolov.GeoTanStokes

/-! The geometric measure of a periodic lift is stationary for the
induced Euclidean metric of any Hermitian frame. The resulting sharp
ball-volume lower bound holds also at singular centres. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]

theorem geoProjTrace_basis {W : Submodule ℝ E} (b : OrthonormalBasis ι ℝ W)
    (L : E →L[ℝ] E) :
    geoProjTrace W L = ∑ i, ⟪(b i).val, L (b i).val⟫ := by
  let F := W.orthogonalProjectionOnto.toLinearMap.comp L.toLinearMap
  change LinearMap.trace ℝ E (W.subtype.comp F) = _
  rw [LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem geoProjTrace_orthonormal {W : Submodule ℝ E} {v : ι → E}
    (hv : Orthonormal ℝ v) (hs : Submodule.span ℝ (range v) = W)
    (L : E →L[ℝ] E) :
    geoProjTrace W L = ∑ i, ⟪v i,L (v i)⟫ := by
  let u : ι → W := fun i => ⟨v i,hs ▸ Submodule.subset_span (mem_range_self _)⟩
  have hu : Orthonormal ℝ u := ⟨hv.1,hv.2⟩
  have he : Submodule.span ℝ (range u) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span,← range_comp,Submodule.map_top,Submodule.range_subtype]
    exact hs
  let b := OrthonormalBasis.mk hu he.ge
  have hb : (⇑b) = u := OrthonormalBasis.coe_mk _ _
  rw [geoProjTrace_basis b,hb]

def geoChosenFrame (W : Submodule ℝ E) (n : ℕ) : Fin n → E :=
  if h : finrank ℝ W = n then
    W.subtype ∘ (stdOrthonormalBasis ℝ W).reindex (finCongr h)
  else 0

theorem geoChosenFrame_spec {W : Submodule ℝ E} {n : ℕ} (h : finrank ℝ W = n) :
    Orthonormal ℝ (geoChosenFrame W n) ∧
      Submodule.span ℝ (range (geoChosenFrame W n)) = W := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr h)
  rw [geoChosenFrame,dite_eq_left h]
  refine ⟨⟨b.orthonormal.1,b.orthonormal.2⟩,?_⟩
  have he : Submodule.span ℝ (range b) = ⊤ := b.toBasis.span_eq
  change Submodule.span ℝ (range (W.subtype ∘ b)) = W
  rw [range_comp,← Submodule.map_span,he,Submodule.map_top,Submodule.range_subtype]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geo_stationary_of_frame (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {T : E → Fin (2 * dimension P S) → E}
    (hT : ∀ᵐ y ∂geoCycleMeasure D e S, Orthonormal ℝ (T y) ∧
      Submodule.span ℝ (range (T y)) = geoLiftPlane D e S y) :
    Stationary (geoCycleMeasure D e S) T := by
  refine ⟨hT.mono (fun _ h => h.1),fun V hv hc => ?_⟩
  have h : geoTangentialDiv D e S V =ᵐ[geoCycleMeasure D e S] tangentialDiv T V :=
    hT.mono fun _ hy => geoProjTrace_orthonormal hy.1 hy.2 _
  exact ⟨(geoTangentialDiv_integrable D e hs hv hc).congr h,
    (integral_congr_ae h.symm).trans (geo_stokes D e he hs hv hc)⟩

def geoCycleFrame (S : Set A) (y : E) : Fin (2 * dimension P S) → E :=
  geoChosenFrame (geoLiftPlane D e S y) _

theorem geoCycle_stationary (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) :
    Stationary (geoCycleMeasure D e S) (geoCycleFrame D e S) := by
  apply geo_stationary_of_frame D e he hs
  filter_upwards [geoCycle_regular_ae D e hs] with y hy
  exact geoChosenFrame_spec (geoPlane_rank _ e (geoRegularOpen_subset P S hy))

theorem geoCycle_ball_lower (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {y : E} (hy : y ∈ geoPeriodicLift D e S)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (planeBall (dimension P S) r) ≤ geoCycleMeasure D e S (ball y r) := by
  have _ := geoCycle_finite_compacts D e hs
  exact (geoCycle_stationary D e he hs).ball_lower (geoCycle_density_dense D e hs hy) hr

end
end Bogomolov