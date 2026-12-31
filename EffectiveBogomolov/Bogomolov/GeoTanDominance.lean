import Bogomolov.GeoTanGerm

/-! A dominant polynomial map in characteristic zero is a submersion
on Zariski tangent spaces over a dense part of its target. The source
may be an arbitrary family of rational points. -/
namespace Bogomolov
open Filter MvPolynomial TrivSqZeroExt Set
noncomputable section
variable {I J Y F A : Type*} [Field F]
    {U : Ideal (MvPolynomial J F)} {Q : Y → J → F}

theorem geo_generic_filter (hU : U.IsPrime)
    (hD : ∀ f ∉ U, ∃ y, eval (Q y) f ≠ 0) :
    ∃ l : Ultrafilter Y, ∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0 := by
  let ι := {f : MvPolynomial J F // f ∉ U}
  let S (i : ι) := {y | eval (Q y) i.val ≠ 0}
  have : Nonempty ι := ⟨⟨1,fun h => hU.ne_top ((Ideal.eq_top_iff_one U).mpr h)⟩⟩
  have hd : Directed (· ⊇ ·) S := by
    intro f g
    have hn : f.val*g.val ∉ U := fun h => (hU.mem_or_mem h).elim f.prop g.prop
    refine ⟨⟨_,hn⟩,?_,?_⟩
    · intro x h
      change eval (Q x) (f.val*g.val) ≠ 0 at h
      rw [map_mul] at h
      exact left_ne_zero_of_mul h
    · intro x h
      change eval (Q x) (f.val*g.val) ≠ 0 at h
      rw [map_mul] at h
      exact right_ne_zero_of_mul h
  let l := ⨅ i : ι, Filter.principal (S i)
  have hb := hasBasis_iInf_principal hd
  have : l.NeBot := hb.neBot_iff.mpr fun {f} _ => hD f.val f.prop
  exact ⟨Ultrafilter.of l,fun f hf => Filter.Eventually.filter_mono (Ultrafilter.of_le l)
    (hb.eventually_iff.mpr ⟨⟨f,hf⟩,trivial,fun _ h => h⟩)⟩

variable [CharZero F]

theorem generic_jet_lift [Finite J] (hU : U.IsPrime)
    (hD : ∀ f ∉ U, ∃ y, eval (Q y) f ≠ 0) (v : Y → J → DualNumber F)
    (hv : ∀ y j, (v y j).fst = Q y j)
    (ht : ∀ y f, f ∈ U → aeval (v y) f = 0) :
    ∃ (l : Ultrafilter Y) (s : JetSection (l : Filter Y) F),
      (∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0) ∧
      ∀ᶠ y in (l : Filter Y), s.vector Q y = v y := by
  obtain ⟨l,hl⟩ := geo_generic_filter hU hD
  obtain ⟨s,hs⟩ := jet_section_exists l Q v hv (by
    intro f hf
    have hu : f ∈ U := by
      by_contra hn
      obtain ⟨x,hx,hx'⟩ := (hf.and (hl f hn)).exists
      exact hx' hx
    exact Eventually.of_forall fun y => ht y f hu)
  exact ⟨l,s,hl,(eventually_all.mpr hs).mono fun y h => funext h⟩

/-- A pointwise submersion, expressed directly on dual numbers. -/
def JetSubmersion (P : A → I → F) (S : Set A) (U : Ideal (MvPolynomial J F))
    (f : J → MvPolynomial I F) (x : A) : Prop :=
  ∀ v : J → DualNumber F, (∀ j, (v j).fst = eval (P x) (f j)) →
    (∀ p ∈ U, aeval v p = 0) →
    ∃ w, ConeJet P S x w ∧ ∀ j, aeval w (f j) = v j

/-- Dominance for sets of points yields surjectivity on tangent vectors.
The conclusion includes a point in every nonempty principal open of
the target, not merely an abstract differential at its function field. -/
theorem jet_submersion_dense [Finite I] [Finite J] (P : A → I → F) (S : Set A)
    (f : J → MvPolynomial I F) (hU : U.IsPrime)
    (hD : ∀ g ∉ U, ∃ x ∈ S, eval (fun j => eval (P x) (f j)) g ≠ 0)
    (g : MvPolynomial J F) (hg : g ∉ U) :
    ∃ x ∈ S, eval (fun j => eval (P x) (f j)) g ≠ 0 ∧ JetSubmersion P S U f x := by
  classical
  let q (x : A) := fun j => eval (P x) (f j)
  let B := {x : S // eval (q x) g ≠ 0}
  let p (x : B) := x.val.val
  have hd : ∀ a ∉ U, ∃ x : B, eval (q (p x)) a ≠ 0 := by
    intro a ha
    obtain ⟨x,hx,h⟩ := hD (a*g) (fun h => (hU.mem_or_mem h).elim ha hg)
    rw [map_mul] at h
    exact ⟨⟨⟨x,hx⟩,right_ne_zero_of_mul h⟩,left_ne_zero_of_mul h⟩
  by_contra hyp
  have hbad (x : B) : ¬ JetSubmersion P S U f (p x) :=
    fun hs => hyp ⟨p x,x.val.prop,x.prop,hs⟩
  unfold JetSubmersion at hbad
  push Not at hbad
  choose v hfst hker hnone using hbad
  obtain ⟨l,s,_,hv⟩ := generic_jet_lift hU hd v hfst hker
  have hj := s.jet P (S := S) p fun x => x.val.prop
  have he : ∀ᶠ x in (l : Filter B), ∀ j, s.vector (q ∘ p) x j =
      aeval (s.vector (P ∘ p) x) (f j) :=
    eventually_all.mpr fun j => s.polynomial (P ∘ p) (f j)
  obtain ⟨x,hx,he',hv'⟩ := (hj.and (he.and hv)).exists
  obtain ⟨j,hj'⟩ := hnone x _ hx
  exact hj' ((he' j).symm.trans (congrFun hv' j))

end
end Bogomolov
