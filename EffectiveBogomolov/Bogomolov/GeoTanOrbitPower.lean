import Bogomolov.GeoTanChoiceLevel

/-! Degree and mixed-moment control on one orbit hypersurface.
All equations and dimensions are transported to the fixed fibres. -/
namespace Bogomolov
open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    {S T : Set A} {k m : ℕ} {ε : ℝ}
    {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}

omit [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
include H in
theorem geo_orbit_degree_one {d : ℕ} (hs : S.Nonempty) (ht : T.Nonempty)
    (hd : dimension P S = dimension P T + 1)
    (hD : projectiveDegree (orbitPair P k) T = d * projectiveDegree (orbitPair P k) S) :
    (projectiveDegree P T:ℝ) = (d*graphScale k)*projectiveDegree P S := by
  rw [(H.orbitPair_degree ht k).2,(H.orbitPair_degree hs k).2,hd,pow_succ] at hD
  have h : (projectiveDegree P T:ℤ) = d * (↑(1+4^k:ℕ):ℤ) * projectiveDegree P S := by
    apply mul_left_cancel₀ (show (↑(1+4^k:ℕ):ℤ)^dimension P T ≠ 0 by positivity)
    exact hD.trans (by ring)
  rw [h,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem geo_orbit_power_cut (hM : OrbitCutMass D H h)
    (hs : IntegralProper P S) (hd : 0 < dimension P S)
    (ht : IntegralProper P T) (f : ArithPowerCut (orbitPair P k) S T m)
    (hsel : ∀ a : ArithAbove K, GeoSelected (archFiberModel H a.place)
      (D.archAxes H a.place) (orbitPair (arithPlaceCoords H a.place) k)
      (orbitPair P k) 1 (G a.place) k ε (h.placeLocus a.place a.over S) m) :
    dimension P S = dimension P T+1 ∧
    (projectiveDegree P T:ℝ) = ((↑(m^2+1:ℕ):ℝ)*graphScale k)*projectiveDegree P S ∧
    ∀ a : ArithAbove K, ∀ i : ι,
      GeoCutApprox (archFiberModel H a.place) (D.archAxes H a.place)
        (h.placeLocus a.place a.over S) (h.placeLocus a.place a.over T) 1
        (G a.place i) ((↑(m^2+1:ℕ):ℝ)*graphScale k) ε := by
  have hd' : 0 < dimension (orbitPair P k) S := hd.trans_eq (H.orbitPair_degree hs.integral.1 k).1.symm
  obtain ⟨hr,hD⟩ := f.dims (orbitPair_nonzero H.nonzero k) hd'
  have hr' : dimension P S = dimension P T+1 := by
    rwa [← (H.orbitPair_degree hs.integral.1 k).1,← (H.orbitPair_degree ht.integral.1 k).1]
  have hi : @IsIrreducible _ (zariski (orbitPair P k)) T := by
    rw [H.orbitPair_topology]; exact ht.integral
  refine ⟨hr',geo_orbit_degree_one H hs.integral.1 ht.integral.1 hr' hD,fun a => ?_⟩
  have hd₀ := h.placeLocus_dimension a.place a.over S
  have hd₁ := h.placeLocus_dimension a.place a.over T
  obtain ⟨_,hv,hn,_⟩ := h.placeOrbit_cut a.place a.over k f.degree f.vanish f.nonzero hr.symm hD
  exact hsel a S T f a.embedding _ (h.placeLocus_proper a.place a.over ht)
    (arithFiber_subset _ _ f.subset) (hd₀.trans (hr'.trans (congrArg (·+1) hd₁.symm)))
    hv hn (hM.cut a hs ht hr' (f.flag_one hi).flag)

end
end Bogomolov