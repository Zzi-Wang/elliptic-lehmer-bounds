import SchemeBridge.CutDegree

/-! The mass of the signed section on the square is the mixed
integral used in Poincaré–Lelong. -/
open Bogomolov NumberField Set Module MeasureTheory
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    (a : ArithAbove K)

theorem placeSquare_volume {T : Set A} (ht : IntegralProper P T) (hd : dimension P T = 1) :
    let G := (archFiberModel H a.place).squareModel
    let e := squareAxes (archFiberModel H a.place) (D.archAxes H a.place)
    let V := h.placeLocus a.place a.over T
    (metricCellMeasure G e (V ×ˢ V)).real univ = (projectiveDegree P T:ℝ)^2 := by
  have ht' : IntegralProper (segreSquare P) (T ×ˢ T) := by
    refine ⟨geo_segre_closed H.nonzero ht.closed,geo_segre_integral ht.integral,fun h' => ?_⟩
    apply ht.proper
    exact eq_univ_of_forall fun x => (show (x,x) ∈ T ×ˢ T from h'.symm ▸ mem_univ _).1
  obtain ⟨hdim,hdeg⟩ := projective_outer H.nonzero H.nonzero ht.integral.1 ht.integral.1
  change dimension (segreSquare P) (T ×ˢ T) = _ at hdim
  change projectiveDegree (segreSquare P) (T ×ˢ T) = _ at hdeg
  dsimp only
  rw [← h.placeSquare_prod,metricCell_real_volume,placeSquareMass D H h a ht',
    h.placeSquare_dimension,hdim,hdeg,hd]
  norm_num [Nat.choose,Nat.factorial]
  ring

theorem squareCutMass (u : geoEndRing H) (W : SquareWeights) (σ : Bool) :
    SquareCutMass D H h u W σ := by
  refine ⟨fun a _ ht hd => placeSquare_volume D H h a ht hd,?_⟩
  intro a T U k d ht hd hc hf
  obtain ⟨hi,hU⟩ := signedCut_curve H u W σ ht hd hf
  have hu := arith_square_curve_proper H.nonzero hc hi hU
  have hs := h.placeLocus_proper a.place a.over ht
  have ht' := (h.placeLocus_dimension a.place a.over T).trans hd
  have he := (h.placeSquare_dimension a.place a.over U).trans hU
  dsimp only
  rw [metricCellMeasure_mass _ _ he,placeSquareMass D H h a hu,metricBaseBlock,
    cut_square_trace _ _ hs (D.archAxes_hermitian H a.place) ht',placeMass D H h a ht]
  exact squareCut_degree D H h a ht hd u W σ hf

end SchemeBridge
end
