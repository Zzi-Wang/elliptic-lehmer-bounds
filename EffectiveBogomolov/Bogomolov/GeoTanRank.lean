import Bogomolov.GeoTanGeneric

/-! On a generic family, projection onto a coordinate transcendence
basis identifies the tangent space with the corresponding affine space.
In particular the tangent dimension equals the transcendence degree. -/
namespace Bogomolov
open Filter TrivSqZeroExt MvPolynomial Set Module
noncomputable section
variable {I J Y F : Type*} [Field F] {l : Ultrafilter Y}
    {U : Ideal (MvPolynomial I F)} {Q : Y → I → F} {j : J → I}

theorem JetSection.affine [Finite I] (s : JetSection (l : Filter Y) F)
    (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0) :
    ∀ᶠ y in (l : Filter Y),
      (fun i => (s.vector Q y i).snd) ∈ geoAffineTangent U (Q y) := by
  have hz : ∀ᶠ y in (l : Filter Y), ∀ f ∈ U, aeval (s.vector Q y) f = 0 := by
    obtain ⟨W,hW,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian U)
    have hw : ∀ᶠ y in (l : Filter Y), ∀ f ∈ W, aeval (s.vector Q y) f = 0 :=
      (eventually_all_finite hW).mpr fun f hf =>
        s.equation _ _ fun y => hQ y f (he ▸ Submodule.subset_span hf)
    filter_upwards [hw] with y hy
    have hsub : U ≤ RingHom.ker (aeval (s.vector Q y)).toRingHom := by
      rw [← he]
      exact Ideal.span_le.mpr fun _ hf => hy _ hf
    exact fun _ hf => hsub hf
  exact hz.mono fun _ hy => geoAffineTangent_iff.mpr fun f hf =>
    congrArg TrivSqZeroExt.snd (hy f hf)

variable [Finite I] [CharZero F]

theorem geo_generic_surjective [Finite J]
    (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0)
    (hd : ∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0)
    (hb : AlgebraicIndependent F (geoCoord U ∘ j)) :
    ∀ᶠ y in (l : Filter Y), ∀ w : J → F, ∃ v ∈ geoAffineTangent U (Q y), v ∘ j = w := by
  classical
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  push Not at he
  choose! w hw using fun y
    (h : ∃ w, ∀ v ∈ geoAffineTangent U (Q y), v ∘ j ≠ w) => h
  let p := fun y => Q y ∘ j
  let u := fun y => geoJet (p y) (w y)
  have hrel (f : MvPolynomial J F) (hf : ∀ᶠ y in (l : Filter Y), eval (p y) f = 0) :
      ∀ᶠ y in (l : Filter Y), aeval (u y) f = 0 := by
    have hzero : f = 0 := by
      apply hb.eq_zero_of_aeval_eq_zero
      rw [geoCoord_eval,Ideal.Quotient.eq_zero_iff_mem]
      by_contra hr
      obtain ⟨y,hy,hy'⟩ := (hf.and (hd _ hr)).exists
      exact hy' ((eval_rename j (Q y) f).trans hy)
    simp [hzero]
  obtain ⟨s,hs⟩ := jet_section_exists l p u (fun _ _ => rfl) hrel
  have ht : ∀ᶠ y in (l : Filter Y), ∀ k, s.vector p y k = u y k := eventually_all.mpr hs
  obtain ⟨y,hy,hy',hy''⟩ := (he.and ((s.affine hQ).and ht)).exists
  exact hw y hy _ hy' (funext fun k => congrArg TrivSqZeroExt.snd (hy'' k))

theorem geo_generic_rank [Fintype J] (hu : U.IsPrime)
    (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0)
    (hd : ∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0)
    (hb : IsTranscendenceBasis F (geoCoord U ∘ j)) :
    ∀ᶠ y in (l : Filter Y),
      finrank F (geoAffineTangent U (Q y)) = Fintype.card J := by
  filter_upwards [geo_generic_injective hu hQ hd hb,geo_generic_surjective hQ hd hb.1]
    with y hinj hsurj
  let V := geoAffineTangent U (Q y)
  let m := (LinearMap.funLeft F F j).comp V.subtype
  have hi : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).mpr fun v hv => ?_
    exact Subtype.ext (hinj _ v.prop hv)
  have hs : Function.Surjective m := by
    intro w
    obtain ⟨v,hv,he⟩ := hsurj w
    exact ⟨⟨v,hv⟩,he⟩
  exact (LinearEquiv.ofBijective m ⟨hi,hs⟩).finrank_eq.trans (finrank_pi F)

end
end Bogomolov
