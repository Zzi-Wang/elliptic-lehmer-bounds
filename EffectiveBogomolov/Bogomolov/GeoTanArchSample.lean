import Bogomolov.GeoTanDimensionIndex
import Bogomolov.GeoTanArch

/-! Every embedding of the original base field yields a genuine
sample and geometric lifts for all its obstruction candidates.
A common Euclidean space and index types may be fixed at all places. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {I A E F Y : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie (B.kummer D.toKummerPresentation) ≃ₗ[ℝ] E)
    (he : GeoHermitian (B.kummer D.toKummerPresentation) e)
    {S T : Set A} (hs : IntegralProper P S)

omit [DecidableEq I] in
theorem GeoExtension.subvar_mono (H : KummerPresentation P) (h : S ⊆ T) :
    B.subvar H S ⊆ B.subvar H T := by
  let _ := zariski (B.coords H)
  exact closure_mono (image_mono h)

def GeoExtension.archSample :
    TorusSample E E (Fin (2*ambientDim P)) (Fin (2*dimension P S)) :=
  geoSampleAt (B.polarized D) e he (B.proper _ hs)
    (B.ambientDim_eq D.toKummerPresentation) (B.dimension_eq _ S)

def GeoExtension.archMass (T : Set A) :=
  geoMass (B.polarized D) e (B.subvar D.toKummerPresentation T)

theorem GeoExtension.archMass_univ :
    B.archMass D e univ = geoMass (B.polarized D) e univ := by
  rw [GeoExtension.archMass,B.subvar_univ]

theorem GeoExtension.archMass_pos (ht : IntegralProper P T) :
    0 < B.archMass D e T := geoMass_pos _ _ (B.proper _ ht)

theorem GeoExtension.archMass_univ_pos :
    0 < B.archMass D e univ := by
  rw [B.archMass_univ]
  exact geoMass_univ_pos _ _

def GeoExtension.archCycleLift (Z : candidates P S) :
    CycleLift (B.archSample D e he hs) (ambientDim P) (dimension P Z.val)
      (B.archMass D e univ) (B.archMass D e Z.val) := by
  rw [B.archMass_univ]
  exact geoSampleAt_cycleLift _ _ _ _ _ _ (B.proper _ Z.prop.2)
    (B.subvar_mono _ Z.prop.1) (B.dimension_eq _ _)

theorem GeoExtension.archSample_periods :
    (B.archSample D e he hs).periods = geoPeriods (B.polarized D) e :=
  geoSampleAt_periods _ _ _ _ _ _

theorem GeoExtension.archSample_prob :
    (B.archSample D e he hs).ρ =
      geoProb (B.polarized D) e (B.subvar D.toKummerPresentation S) :=
  geoSampleAt_probability _ _ _ _ _ _

theorem GeoExtension.archSample_complex (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x, J x = e (Complex.I • e.symm x)) :
    (B.archSample D e he hs).complexPlanes J :=
  geoSampleAt_complex _ _ _ _ _ _ J hJ

theorem GeoExtension.archSample_kernel (ht : Bogomolov.transverse P S) (u : E)
    (h : (B.archSample D e he hs).mean u = 0) : u = 0 :=
  geoSampleAt_mean_kernel _ _ _ _ _ _ (B.transverse _ ht) u h

omit [DecidableEq I] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
include e in
theorem GeoExtension.archSample_dimension :
    finrank ℝ E = 2*ambientDim P :=
  (geoUniform_dimension (B.polarized D) e).trans (congrArg (2 * ·) (B.ambientDim_eq _))

theorem GeoExtension.archSample_diagonal (hn : finrank ℝ E = 2*ambientDim P) :
    let M := B.archSample D e he hs
    MeanDiagonal M.b M.ρ M.T (M.frequencies hn) :=
  geoSampleAt_diagonal _ _ _ _ _ _ hn

theorem GeoExtension.archSample_positive (ht : Bogomolov.transverse P S)
    (hn : finrank ℝ E = 2*ambientDim P) (i : Fin (2*ambientDim P)) :
    0 < (B.archSample D e he hs).frequencies hn i :=
  (B.archSample D e he hs).frequency_pos _ (B.archSample_kernel D e he hs ht) i

end
end Bogomolov