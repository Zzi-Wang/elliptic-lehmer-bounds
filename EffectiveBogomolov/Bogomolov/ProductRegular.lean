import Bogomolov.ProductAxes
import Bogomolov.ProductPatch
import Bogomolov.GeoTanOrbitFlag
import Bogomolov.MetricCycleImage

/-! Removing the singular loci in either factor for a product of cycles. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S)

include H hs in
omit [Fintype I] [DecidableEq I] in
theorem integral_segre_square : IntegralProper (segreSquare P) (S ×ˢ S) := by
  refine ⟨geo_segre_closed H.nonzero hs.closed,geo_segre_integral hs.integral,?_⟩
  intro h
  apply hs.proper
  exact eq_univ_of_forall fun x => (show (x,x) ∈ S ×ˢ S from h.symm ▸ mem_univ _).1

include H hs in
omit [DecidableEq I] in
theorem dim_segre_square : dimension (segreSquare P) (S ×ˢ S) = 2 * dimension P S := by
  rw [two_mul]
  exact (projective_outer H.nonzero H.nonzero hs.integral.1 hs.integral.1).1

include H hs in
omit [DecidableEq I] in
theorem square_regular_complement :
    let R := geoRegularOpen P S
    @IsClosed _ (zariski (segreSquare P)) (S ×ˢ S \ R ×ˢ R) ∧
      S ×ˢ S \ R ×ˢ R ⊂ S ×ˢ S := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  have h : S ×ˢ S \ geoRegularOpen P S ×ˢ geoRegularOpen P S =
      S ×ˢ S ∩ (Prod.fst ⁻¹' geoBad P S ∪ Prod.snd ⁻¹' geoBad P S) := by
    ext x
    simp only [Set.mem_sdiff,mem_prod,mem_inter_iff,mem_union,mem_preimage,geoRegularOpen,geoBad]
    tauto
  have hb := geoBad_closed P S
  refine ⟨h.symm ▸ (geo_segre_closed H.nonzero hs.closed).inter
    ((hb.preimage (segre_fst H.nonzero)).union (hb.preimage (segre_snd H.nonzero))),
    sdiff_subset,?_⟩
  intro hsub
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset
    (geoBad_strict H.closed H.nonzero hs.closed hs.integral)
  exact (hsub (show (x,x) ∈ S ×ˢ S from ⟨hx,hx⟩)).2 ⟨⟨hx,hx'⟩,⟨hx,hx'⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairSet_lift (B : Set E) (U : Set A) :
    pairSet (B ∩ geoPeriodicLift H e U) (B ∩ geoPeriodicLift H e U) =
      pairSet B B ∩ geoPeriodicLift H.squareModel (squareAxes H e) (U ×ˢ U) := by
  ext z
  simp only [pairSet,mem_preimage,geoPeriodicLift,squareUniform,mem_prod,mem_inter_iff]
  tauto

include hs in
omit [FiniteDimensional ℝ F] in
theorem pairSet_regular (L : planePair E ≃L[ℝ] F) (B : Set E) :
    let R := geoRegularOpen P S
    (geoArea F (2*(2*dimension P S))).restrict (L ''
        pairSet (B ∩ geoPeriodicLift H e S) (B ∩ geoPeriodicLift H e S)) =
      (geoArea F (2*(2*dimension P S))).restrict (L ''
        pairSet (B ∩ geoPeriodicLift H e R) (B ∩ geoPeriodicLift H e R)) := by
  let R := geoRegularOpen P S
  let Z := geoPeriodicLift H.squareModel (squareAxes H e) (S ×ˢ S \ R ×ˢ R)
  obtain ⟨hc,hz⟩ := square_regular_complement H hs
  have hZ : geoArea (planePair E) (2*(2*dimension P S)) Z = 0 := by
    rw [geoArea_apply,geo_proper_subset_null H.squareModel (squareAxes H e)
      (integral_segre_square H hs) hc hz
      (by rw [dim_segre_square H hs]; linarith),mul_zero]
  have hn : geoArea F (2*(2*dimension P S)) (L '' Z) = 0 := by
    apply le_antisymm _ bot_le
    refine (geoArea_lipschitz L.toContinuousLinearMap.lipschitzWith.lipschitzOnWith _).trans ?_
    rw [hZ,mul_zero]
    exact le_rfl
  dsimp only
  rw [pairSet_lift,pairSet_lift]
  apply Measure.restrict_congr_set
  filter_upwards [ae_iff.mpr (show geoArea F (2*(2*dimension P S))
    {x | ¬ x ∉ L '' Z} = 0 by simpa only [not_not,ofPred_mem_eq] using hn)] with x hx
  constructor
  · rintro ⟨y,⟨hy,hs'⟩,rfl⟩
    exact ⟨y,⟨hy,by
      by_contra h
      exact hx ⟨y,⟨hs',h⟩,rfl⟩⟩,rfl⟩
  · rintro ⟨y,⟨hy,hs'⟩,rfl⟩
    exact ⟨y,⟨hy,hs'.1.1,hs'.2.1⟩,rfl⟩

end
end Bogomolov
