import Bogomolov.GeoTanProbability
import Bogomolov.ComplexPlanes

/-! An actual torus sample for each complex projective cycle in a
Hermitian frame. The ambient Euclidean space itself serves as the
common sample space. Choosing the eigenbasis changes none of the
probability, period representatives or tangent vectors. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian D.toKummerPresentation e) {S T : Set A} (hs : IntegralProper P S)

def geoSampleWith (b : OrthonormalBasis (Fin (2*ambientDim P)) ℝ E) :
    TorusSample E E (Fin (2*ambientDim P)) (Fin (2*dimension P S)) where
  periods := geoPeriods D e
  countable := geoPeriods_countable D e
  latticeBasis := geoPeriodBasis D e
  spans := geoPeriodBasis_span D e
  D := geoCell D e
  cell := geoCell_fundamental D e volume
  vol := geoCell_volume D e volume
  b := b
  ρ := geoProb D e S
  prob := geoProb_probability D e hs
  p := (geoProb_section_exists D e hs).choose
  hp := (geoProb_section_exists D e hs).choose_spec.1
  T := (geoLift_frame_exists D e hs).choose
  hT := (geoLift_frame_exists D e hs).choose_spec.1
  ortho := geoProb_ae D e hs ((geoLift_frame_exists D e hs).choose_spec.2.mono fun _ h => h.1)
  stat := geoProb_stationary D e he hs (geoProb_section_exists D e hs).choose_spec.2.2
    (geoLift_frame_exists D e hs).choose_spec.2

def geoSample : TorusSample E E (Fin (2*ambientDim P)) (Fin (2*dimension P S)) :=
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr (geoUniform_dimension D e))
  let N := geoSampleWith D e he hs b
  geoSampleWith D e he hs (N.frame (geoUniform_dimension D e))

theorem geoSample_diagonal :
    let M := geoSample D e he hs
    MeanDiagonal M.b M.ρ M.T (M.frequencies (geoUniform_dimension D e)) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr (geoUniform_dimension D e))
  exact (geoSampleWith D e he hs b).frame_diagonal (geoUniform_dimension D e)

theorem geoSample_mem (x : E) :
    (geoSample D e he hs).p x ∈ geoCell D e ∩ geoPeriodicLift D e S :=
  (geoProb_section_exists D e hs).choose_spec.2.1 _

theorem geoSample_id :
    ∀ᵐ x ∂(geoSample D e he hs).ρ, (geoSample D e he hs).p x = x :=
  (geoProb_section_exists D e hs).choose_spec.2.2

theorem geoSample_plane :
    ∀ᵐ x ∂(geoSample D e he hs).ρ, (geoSample D e he hs).plane x = geoLiftPlane D e S x :=
  geoProb_ae D e hs ((geoLift_frame_exists D e hs).choose_spec.2.mono fun _ h => h.2)

theorem geoSample_projection (u : E) :
    (geoSample D e he hs).tangentProjection u =ᵐ[(geoSample D e he hs).ρ]
      fun x => (geoLiftPlane D e S x).starProjection u := by
  let M := geoSample D e he hs
  filter_upwards [M.ortho,geoSample_plane D e he hs] with x hx heq
  rw [← M.projection_on_plane hx,heq]

theorem geoSample_complex (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x, J x = e (Complex.I • e.symm x)) : (geoSample D e he hs).complexPlanes J := by
  filter_upwards [geoSample_plane D e he hs] with x hx
  rw [hx]
  intro z hz
  rw [hJ]
  exact geoImag_preserves _ e hz

def geoSample_cycleLift (ht : IntegralProper P T) (h : S ⊆ T) :
    CycleLift (geoSample D e he hs) (ambientDim P) (dimension P T)
      (geoMass D e univ) (geoMass D e T) :=
  geoCycleLift D e he ht _ rfl rfl (fun x => h (geoSample_mem D e he hs x).2)

end
end Bogomolov