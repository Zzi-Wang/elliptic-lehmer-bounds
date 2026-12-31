import SchemeBridge.CutVolumes
import Bogomolov.CutDegree

/-! Degree transfer for an individual conjugate of the moving curve.
Only the field of the action on the ambient variety is fixed. -/
open Bogomolov NumberField Set Module MeasureTheory
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    (a : ArithAbove K)

variable {T : Set A} (ht : IntegralProper P T) (hd : dimension P T = 1)
    {k : ℕ}

include hd in
theorem place_surface_degree {X : SectionFamily (A × A) F}
    {L C : Module.End ℝ (archEuclidean P)}
    (hr : SurfaceRows H (archFiberModel H a.place) (h.placeMap a.place a.over)
      (D.archAxes H a.place) k X L C) :
    (X.degree (T ×ˢ T):ℝ) = 2 * (graphScale k * projectiveDegree P T)^2 *
      arithSurfaceGram (placeSample D H h a ht).mean L C := by
  let B := geoExtension (archFiberEmbedding a.place)
  let G := archFiberModel H a.place
  let e := D.archAxes H a.place
  obtain ⟨ι,_,_,p,hp,hL⟩ := SurfaceRows.realizeOver B H e (h.placeMap a.place a.over)
    (h.placeMap_scale a.place a.over) _ (D.arch_doubling H a.place)
    (D.archAxes_inner H a.place) hr
  have hs := h.placeLocus_proper a.place a.over ht
  have hs' := p.proper (integral_segre_square G hs)
  have hz := (h.placeLocus_dimension a.place a.over T).trans hd
  have h' := pairChange_mass G e (D.archAxes_hermitian H a.place) p hL hs hz
  have he : projectiveDegree p.coords (h.placeLocus a.place a.over T ×ˢ
      h.placeLocus a.place a.over T) = X.degree (T ×ˢ T) := hp T
  rw [metric_cycle_real_degree p.model p.lift p.represents p.axes p.inner
    hs'.closed hs'.integral,he,placeMass D H h a ht,arithSurfaceGram_scale] at h'
  rw [h',placeSample]
  ring

include hd in
theorem squareCut_degree (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    {d : ℕ} {U : Set (A × A)}
    (hf : ProjectiveFlag (squareBase H u W σ k) (T ×ˢ T) U 1 d) :
    let V := polarizationGram (D.realRepresentation H a.place u)
    let Q := (placeSample D H h a ht).mean
    (projectiveDegree (segreSquare P) U : ℝ) =
      d * graphScale k * ((projectiveDegree P T:ℝ)^2 *
        LinearMap.trace ℝ (archEuclidean P) (Q * arithPadded V W.b W.l)) := by
  obtain ⟨ha,hb⟩ := place_surface_rows D H h a u W σ k
  have h₁ := place_surface_degree D H h a ht hd ha
  have h₂ := place_surface_degree D H h a ht hd hb
  have h₃ := place_surface_degree D H h a ht hd (ha.add hb)
  rw [zero_add] at h₃
  exact signedCut_scalar (graphScale_pos k) (placeSample_trace D H h a ht hd)
    h₁ h₂ h₃ (signedCut_polarization H u W σ ht hd hf)

end SchemeBridge
end
