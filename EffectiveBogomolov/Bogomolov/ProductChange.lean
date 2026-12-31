import Bogomolov.ProductSurface
import Bogomolov.MetricPresentation

/-! Symmetry and complex linearity of both blocks follow from the
metric of a polarized re-embedding. -/
open Set Module MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e)
    {J : Type*} [Fintype J] [DecidableEq J]
    (M : MetricPresentation H.squareModel J F)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem squareImag (x y : E) :
    geoImag H.squareModel.toKummerPresentation (squareAxes H e) (WithLp.toLp 2 (x,y)) =
      WithLp.toLp 2 (geoImag H.toKummerPresentation e x,geoImag H.toKummerPresentation e y) := by
  let z := (e.symm x,e.symm y)
  change squareAxes H e (Complex.I • (geoSquareLie H).symm z) = _
  rw [← map_smul]
  change WithLp.toLp 2 ((e.prodCongr e) (geoSquareLie H
    ((geoSquareLie H).symm (Complex.I • z)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem pairChange_inner (x y u v : E) :
    let L := M.change (squareAxes H e)
    let j := geoImag H.toKummerPresentation e
    ⟪L (WithLp.toLp 2 (j x,j y)),L (WithLp.toLp 2 (j u,j v))⟫ =
      ⟪L (WithLp.toLp 2 (x,y)),L (WithLp.toLp 2 (u,v))⟫ := by
  dsimp only
  rw [← squareImag,← squareImag,M.change_rotation,M.change_rotation]
  exact geoImag_inner M.model.toKummerPresentation M.axes M.hermitian _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] in
include he in
theorem pairChange_block {U : Module.End ℝ E}
    (hs : ∀ x y, ⟪x,U y⟫ = ⟪y,U x⟫)
    (ht : ∀ x y, ⟪geoImag H.toKummerPresentation e x,
        U (geoImag H.toKummerPresentation e y)⟫ = ⟪x,U y⟫) :
    U.IsSymmetric ∧ ∀ x, U (geoImag H.toKummerPresentation e x) =
      geoImag H.toKummerPresentation e (U x) := by
  refine ⟨fun x y => (real_inner_comm _ _).trans (hs y x),fun x => ?_⟩
  apply ext_inner_left ℝ
  intro y
  let j := geoImag H.toKummerPresentation e
  obtain ⟨u,rfl⟩ : ∃ u, j u = y := ⟨j (-y),(geoImag_square _ _ _).trans (neg_neg y)⟩
  exact (ht u x).trans (geoImag_inner H.toKummerPresentation e he u (U x)).symm

variable {D C : Module.End ℝ E}
    (h : PairMetric (M.change (squareAxes H e)) D C)

include he h in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem pairChange_blocks :
    (D.IsSymmetric ∧ ∀ x, D (geoImag H.toKummerPresentation e x) =
      geoImag H.toKummerPresentation e (D x)) ∧
    (C.IsSymmetric ∧ ∀ x, C (geoImag H.toKummerPresentation e x) =
      geoImag H.toKummerPresentation e (C x)) := by
  let L := M.change (squareAxes H e)
  unfold PairMetric at h
  constructor
  · apply pairChange_block H e he
    · intro x y
      have hh : ⟪L (WithLp.toLp 2 (x,0)),L (WithLp.toLp 2 (y,0))⟫ =
          ⟪L (WithLp.toLp 2 (y,0)),L (WithLp.toLp 2 (x,0))⟫ := real_inner_comm _ _
      simpa [L,h] using hh
    · intro x y
      simpa [h] using pairChange_inner H e M x 0 y 0
  · apply pairChange_block H e he
    · intro x y
      have hh : ⟪L (WithLp.toLp 2 (x,0)),L (WithLp.toLp 2 (0,y))⟫ =
          ⟪L (WithLp.toLp 2 (0,y)),L (WithLp.toLp 2 (x,0))⟫ := real_inner_comm _ _
      simpa [L,h] using hh
    · intro x y
      simpa [h] using pairChange_inner H e M x 0 0 y


include h in
theorem pairChange_mass {S : Set A} (hs : IntegralProper P S) (hr : dimension P S = 1) :
    geoMass M.model M.axes (S ×ˢ S) =
      2 * (geoMass H e S)^2 * arithSurfaceGram (geoSample H e he hs).mean D C := by
  obtain ⟨⟨hD,hd⟩,hC,hc⟩ := pairChange_blocks H e he M h
  exact pairCurve_gram H e hs he M.model M.axes (M.change (squareAxes H e))
    (fun z => (M.uniform _ z).trans (squareUniform H e z))
    ((M.dimension_eq (integral_segre_square H hs).integral).trans (dim_segre_square H hs))
    hr hD hC hd hc h

end
end Bogomolov
