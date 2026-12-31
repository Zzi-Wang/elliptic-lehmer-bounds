import Bogomolov.GeoTanCutScale
import Bogomolov.ArithSparsePower
import Bogomolov.MetricCutBase

/-! A subvariety may be defined over a larger field than the
ambient group. Its complex incarnations above a fixed place still
form a finite set. -/
namespace Bogomolov
open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

def geoConjugateLoci (v : InfinitePlace K) (S : Set A) :=
  range fun τ : {τ : F →+* ℂ // τ.comp K.val.toRingHom = v.embedding} =>
    h.placeLocus v τ.prop S

theorem geoConjugateLoci_finite (v : InfinitePlace K) (S : Set A) :
    (geoConjugateLoci H h v S).Finite := by
  obtain ⟨L,⟨_⟩,hL⟩ := cone_field (fun x : S => P x)
  let U := {τ : F →+* ℂ // τ.comp K.val.toRingHom = v.embedding}
  let W := geoConjugateLoci H h v S
  choose τ hτ using fun x : W => (show ∃ τ : U, h.placeLocus v τ.prop S = x.val from x.prop)
  let f : W → L →+* ℂ := fun x => (τ x).val.comp L.val.toRingHom
  refine finite_coe_iff.mp (Finite.of_injective f ?_)
  intro a b hab
  apply Subtype.ext
  rw [← hτ,← hτ]
  have hp := (archFiberModel H v).nonzero
  ext x
  rw [ActionField.placeLocus,ActionField.placeLocus,
    arithFiber_iff (h.placeMap_scale v (τ a).prop) x hp,
    arithFiber_iff (h.placeMap_scale v (τ b).prop) x hp,
    hL.extension_eq (σ := (τ a).val) (τ := (τ b).val) hab]

theorem geo_above_eventually [NumberField K] {S : Set A} (hs : IntegralProper P S)
    (R : ∀ v : InfinitePlace K,
      Set ((geoExtension (archFiberEmbedding v)).points H.toKummerPresentation) → ℕ → Prop)
    (hR : ∀ (v : InfinitePlace K) (U), IntegralProper (arithPlaceCoords H v) U →
      ∀ᶠ n in atTop, R v U n) :
    ∀ᶠ n in atTop, ∀ a : ArithAbove K, R a.place (h.placeLocus a.place a.over S) n := by
  have hall : ∀ᶠ n in atTop, ∀ v : InfinitePlace K, ∀ U ∈ geoConjugateLoci H h v S, R v U n := by
    refine eventually_all.mpr fun v =>
      (eventually_all_finite (geoConjugateLoci_finite H h v S)).mpr ?_
    rintro _ ⟨τ,rfl⟩
    exact hR v _ (h.placeLocus_proper v τ.prop hs)
  exact hall.mono fun _ hn a => hn _ _ ⟨⟨a.embedding,a.over⟩,rfl⟩

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [DecidableEq I] [AddCommGroup A] in
theorem ArithPowerCut.dims {S T : Set A} (f : ArithPowerCut P S T n)
    (hn : ∀ y, P y ≠ 0) (hd : 0 < dimension P S) :
    dimension P S = dimension P T+1 ∧
      projectiveDegree P T = (↑(n^2+1:ℕ):ℤ) * projectiveDegree P S := by
  obtain ⟨x,hx,he⟩ := f.nonzero
  obtain ⟨h₁,h₂⟩ := arith_hypersurface_degree hn f.integral
    (r := dimension P S-1) (by omega) (Nat.succ_pos _) f.degree hx he f.sat
  exact ⟨by omega,h₂⟩

omit [IsAlgClosed F] [DecidableEq I] [AddCommGroup A] in
theorem ArithPowerCut.flag_one {S T : Set A} (f : ArithPowerCut P S T n)
    (ht : @IsIrreducible _ (zariski P) T) :
    SparseFlag P S T 1 (n^2+1) f.cost := by
  simpa using f.flag T 0 1 0 (.nil ht)

end
end Bogomolov