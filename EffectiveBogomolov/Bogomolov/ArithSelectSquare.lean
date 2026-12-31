import Bogomolov.GeoTanCutSelection

/-! Selection of one integral sparse cut of the signed square.
The arithmetic curve is chosen after imposing the estimates at
every extension of every embedding of the base field. -/
namespace Bogomolov
open Set NumberField Filter
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {d : ℕ} (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (h : ActionField H K) (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    {k n : ℕ} {G : InfinitePlace K → ι → GeoTestSpace (GeoSquareSpace P)} {ε : ℝ}
    {T : Set A} {U : Set (A × A)}

theorem arith_square_surface (ht : IntegralProper P T) (hd : dimension P T = 1) :
    dimension (squareBase H u W σ k) (T ×ˢ T) = 2 := by
  have hq := (projective_outer H.nonzero H.nonzero ht.integral.1 ht.integral.1).1
  rw [geo_square_dimension H u W σ k (geo_segre_integral ht.integral)]
  exact hq.trans (by rw [hd])

theorem arith_selected_power (hM : SquareCutMass D H h u W σ)
    (ht : IntegralProper P T) (hd : dimension P T = 1)
    (hu : IntegralProper (segreSquare P) U)
    (f : ArithPowerCut (squareBase H u W σ k) (T ×ˢ T) U n)
    (hsel : ∀ a : ArithAbove K,
      GeoSelected (archFiberModel H a.place).squareModel
        (squareAxes (archFiberModel H a.place) (D.archAxes H a.place))
        (arithPlaceBase H a.place u W σ k) (squareBase H u W σ k)
        (metricBaseBlock (D.realRepresentation H a.place u) σ W) (G a.place)
        k ε (h.placeLocus a.place a.over T ×ˢ h.placeLocus a.place a.over T) n) :
    GeoSquareApprox D H h T U u W σ G k (n^2+1) ε := by
  have h₂ := arith_square_surface H u W σ (k := k) ht hd
  obtain ⟨hdim,hdeg⟩ := f.dims (squareBase_nonzero H u W σ k) (by omega)
  have hi : @IsIrreducible _ (zariski (squareBase H u W σ k)) U := by
    rw [geo_square_topology]; exact hu.integral
  have hdim' : dimension (segreSquare P) (T ×ˢ T) = dimension (segreSquare P) U + 1 := by
    rwa [geo_square_dimension H u W σ k (geo_segre_integral ht.integral),
      geo_square_dimension H u W σ k hu.integral] at hdim
  intro a i
  obtain ⟨_,hv,he,_,_⟩ := h.placeBase_cut a.place a.over u W σ k
    f.degree f.vanish f.nonzero hdim.symm hdeg
  have hs : h.placeSquare a.place a.over U ⊆ h.placeSquare a.place a.over (T ×ˢ T) :=
    arithFiber_subset _ _ f.subset
  have hr := h.placeSquare_dimension a.place a.over (T ×ˢ T)
  rw [h.placeSquare_prod] at hs he hr
  exact hsel a _ _ f a.embedding _ (h.placeSquare_proper a.place a.over hu) hs
    (hr.trans (hdim'.trans (congrArg (· + 1) (h.placeSquare_dimension a.place a.over U).symm)))
    hv he (hM.cut a ht hd hu.closed (f.flag_one hi).flag) i

theorem arith_select_square (hM : SquareCutMass D H h u W σ)
    (hsel : GeoSquareSelected D H h u W σ G k ε)
    (T : Set A) (ht : IntegralProper P T) (hd : dimension P T = 1) :
    ∃ (U : Set (A × A)) (m : ℕ) (c : ℝ),
      IntegralProper (segreSquare P) U ∧ dimension (segreSquare P) U = 1 ∧
      SparseFlag (squareBase H u W σ k) (T ×ˢ T) U 1 m c ∧ c ≤ 1 ∧
      GeoSquareApprox D H h T U u W σ G k m ε := by
  obtain ⟨n,hn,hcost⟩ := ((hsel T ht hd).and (ArithPowerCut.eventually_cost
    (P := squareBase H u W σ k) zero_lt_one)).exists
  have hi : @IsIrreducible _ (zariski (squareBase H u W σ k)) (T ×ˢ T) := by
    rw [geo_square_topology]; exact geo_segre_integral ht.integral
  have hc : @IsClosed _ (zariski (squareBase H u W σ k)) (T ×ˢ T) := by
    rw [geo_square_topology]; exact geo_segre_closed H.nonzero ht.closed
  have h₂ := arith_square_surface H u W σ (k := k) ht hd
  obtain ⟨U,hu,hiu,⟨f⟩⟩ := ArithPowerCut.exists_cut (squareBase_closed H u W σ k)
    (squareBase_nonzero H u W σ k) hi hc h₂.ge n
  have hflag := f.flag_one hiu
  rw [geo_square_topology] at hu hiu
  have hd' : dimension (segreSquare P) U = 1 := by
    rw [← geo_square_dimension H u W σ k hiu]
    exact (hflag.flag.degree (squareBase_nonzero H u W σ k) (r := 1) h₂).1
  have hU := arith_square_curve_proper H.nonzero hu hiu hd'
  exact ⟨U,_,_,hU,hd',hflag,hcost _ _ f,arith_selected_power D H h u W σ hM ht hd hU f hn⟩

end
end Bogomolov
