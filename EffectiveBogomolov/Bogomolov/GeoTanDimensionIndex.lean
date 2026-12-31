import Bogomolov.GeoTanSampleMean

/-! Index the same geometric sample by fixed dimensions. This keeps
the frame and probability spaces common across complex places even
when the dimension identities come from a base change theorem. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian D.toKummerPresentation e) {S T : Set A} (hs : IntegralProper P S)
    {g d r : ℕ} (hg : ambientDim P = g) (hd : dimension P S = d)

def geoSampleAt : TorusSample E E (Fin (2*g)) (Fin (2*d)) := by
  subst g d
  exact geoSample D e he hs

theorem geoSampleAt_periods : (geoSampleAt D e he hs hg hd).periods = geoPeriods D e := by
  subst g d
  rfl

theorem geoSampleAt_cell : (geoSampleAt D e he hs hg hd).D = geoCell D e := by
  subst g d
  rfl

theorem geoSampleAt_probability : (geoSampleAt D e he hs hg hd).ρ = geoProb D e S := by
  subst g d
  rfl

theorem geoSampleAt_id : ∀ᵐ x ∂(geoSampleAt D e he hs hg hd).ρ,
    (geoSampleAt D e he hs hg hd).p x = x := by
  subst g d
  exact geoSample_id D e he hs

theorem geoSampleAt_plane : ∀ᵐ x ∂(geoSampleAt D e he hs hg hd).ρ,
    (geoSampleAt D e he hs hg hd).plane x = geoLiftPlane D e S x := by
  subst g d
  exact geoSample_plane D e he hs

theorem geoSampleAt_complex (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x, J x = e (Complex.I • e.symm x)) :
    (geoSampleAt D e he hs hg hd).complexPlanes J := by
  subst g d
  exact geoSample_complex D e he hs J hJ

theorem geoSampleAt_mean :
    (geoSampleAt D e he hs hg hd).mean = (geoSample D e he hs).mean := by
  subst g d
  rfl

theorem geoSampleAt_mean_kernel (ht : transverse P S) (u : E)
    (h : (geoSampleAt D e he hs hg hd).mean u = 0) : u = 0 := by
  rw [geoSampleAt_mean] at h
  exact geoSample_mean_kernel D e he hs ht u h

theorem geoSampleAt_diagonal (hn : finrank ℝ E = 2*g) :
    let M := geoSampleAt D e he hs hg hd
    MeanDiagonal M.b M.ρ M.T (M.frequencies hn) := by
  subst g d
  exact geoSample_diagonal D e he hs

def geoSampleAt_cycleLift (ht : IntegralProper P T) (h : S ⊆ T) (hr : dimension P T = r) :
    CycleLift (geoSampleAt D e he hs hg hd) g r (geoMass D e univ) (geoMass D e T) := by
  subst g d r
  exact geoSample_cycleLift D e he hs ht h

end
end Bogomolov