import Bogomolov.MetricTensorPower

/-! Actual polarized models for the graphs of endomorphisms with
arbitrary positive powers of the source and target polarizations.
All models use the original abelian group as their point set. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A B F : Type*} [Field F] [AddCommGroup A] [AddCommGroup B]
    {P : A → I → F} {Q : B → J → F} (f : A →+ B)

def metricRestrictedModel (G : PolarizedModel Q) (hf : Function.Injective f)
    (hc : projectivelyClosed (Q ∘ f)) (hi : @IsIrreducible A (zariski (Q ∘ f)) univ) :
    PolarizedModel (Q ∘ f) := by
  refine ⟨⟨fun x => G.nonzero _,hc,G.forms,G.quadratic,?_⟩,
    fun x y c h he => hf (G.separates _ _ c h he),hi⟩
  intro x y
  obtain ⟨c,hc',he⟩ := G.image (f x) (f y)
  refine ⟨c,hc',?_⟩
  rw [← map_add,← map_sub] at he
  exact he

def metricRestrictionHom (Q : B → J → F) :
    RigidHom (Q ∘ f) Q f 1 where
  forms := X
  homogeneous _ := isHomogeneous_X _ _
  image a := ⟨1,one_ne_zero,by rw [one_smul]; exact funext fun _ => eval_X _⟩
  origin := by rw [Function.comp_apply,map_zero]; exact funext fun _ => eval_X _

variable [CharZero F] [IsAlgClosed F] [Fintype I]
    (H : PolarizedModel P) (u : GeoAlgebraicEnd P) {a b : ℕ}

def metricEndPower (u : GeoAlgebraicEnd P) (a b : ℕ) :=
  scaledDiagonal (P ∘ u.toAddMonoidHom) P a b

def metricEndPair (u : GeoAlgebraicEnd P) : A →+ A × A :=
  u.toAddMonoidHom.prod (AddMonoidHom.id A)

omit [CharZero F] [IsAlgClosed F] [Fintype I] in
theorem metricEndPair_injective : Function.Injective (metricEndPair u) :=
  fun _ _ h => congrArg Prod.snd h

include H in
theorem metricEndPower_closed (a : ℕ) (hb : 0 < b) :
    projectivelyClosed (metricEndPower u a b) ∧ zariski (metricEndPower u a b) = zariski P := by
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  exact metricSeries_scaled h H.closed H.nonzero (fun _ => H.nonzero _) hb

include H in
theorem metricEndPower_dimension (ha : 0 < a) (hb : 0 < b)
    {S : Set A} (hi : @IsIrreducible A (zariski P) S) :
    dimension (metricEndPower u a b) S = dimension P S := by
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  exact metricSeries_scaled_dimension h H.nonzero (fun _ => H.nonzero _) ha hb hi

def metricEndModel (ha : 0 < a) (hb : 0 < b) : PolarizedModel (metricEndPower u a b) :=
  metricRestrictedModel (metricEndPair u) ((H.tensorPower ha).productModel (H.tensorPower hb))
    (metricEndPair_injective u) (metricEndPower_closed H u a hb).1
    (show @IsIrreducible A (zariski (metricEndPower u a b)) univ from by
      rw [(metricEndPower_closed H u a hb).2]
      exact H.integral)

include H in
theorem metricEndPower_proper (a : ℕ) (hb : 0 < b)
    {S : Set A} (hs : IntegralProper P S) : IntegralProper (metricEndPower u a b) S := by
  have ht := (metricEndPower_closed H u a hb).2
  exact ⟨by rw [ht]; exact hs.closed,by rw [ht]; exact hs.integral,hs.proper⟩

end
end Bogomolov
