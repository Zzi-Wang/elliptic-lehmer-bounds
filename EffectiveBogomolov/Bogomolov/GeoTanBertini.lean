import Bogomolov.GeoTanIrredSpread

/-! Bertini irreducibility on an affine hypersurface. A single
nonzero polynomial in the slopes and constant term suffices to
exclude all reducible graph sections. -/
namespace Bogomolov
open Set Filter MvPolynomial
noncomputable section
variable {ι J Y F : Type*} [Field F] {l : Ultrafilter Y}

theorem geoGermPoly_map (a : Y → J → F) (p : MvPolynomial ι (MvPolynomial J F)) :
    let ρ := eval₂Hom (geoConst (l : Filter Y))
      (fun i => Germ.ofFun (l := (l : Filter Y)) (fun y => a y i))
    geoGermPoly l (MvPolynomial.map ρ p) =
      Germ.ofFun (fun y => MvPolynomial.map (eval (a y)) p) := by
  intro ρ
  have he (f) : ρ f = Germ.ofFun (fun y => eval (a y) f) := by
    change eval₂ _ _ f = _
    rw [eval₂_eq_eval_map,geo_germ_eval]
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [map_C,he,geoGermPoly,eval₂Hom_C]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul,hp,map_X]
    rw [show geoGermPoly l (X i : MvPolynomial ι (GeoGerm l F)) =
      Germ.const (X i) from eval₂Hom_X' _ _ _]
    rfl

variable [CharZero F] [IsAlgClosed F] [Fintype ι] [Nontrivial ι]

theorem geo_bertini_hypersurface {p : GeoHyperRing ι F} (hp : Irreducible p) :
    ∃ q : GeoHyperRing ι F, q ≠ 0 ∧ ∀ a : Option ι → F, eval a q ≠ 0 →
      Irreducible (geoHyperSection p (RingHom.id F) a) := by
  classical
  by_contra! hn
  let T := {a : Option ι → F | ¬ Irreducible (geoHyperSection p (RingHom.id F) a)}
  let a := (Subtype.val : T → Option ι → F)
  have hd (f : GeoHyperRing ι F) (hf : f ∉ (⊥ : Ideal (GeoHyperRing ι F))) :
      ∃ x : T, eval (a x) f ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hn f hf
    exact ⟨⟨x,hx'⟩,hx⟩
  obtain ⟨l,hl⟩ := geo_generic_filter (Q := a)
    (show (⊥ : Ideal (GeoHyperRing ι F)).IsPrime by infer_instance) hd
  let j := geoConst (l : Filter T) (F := F)
  let v := fun i => Germ.ofFun (l := (l : Filter T)) (fun y => a y i)
  let ρ := eval₂Hom j v
  have hi : Function.Injective ρ := by
    apply (injective_iff_map_eq_zero ρ).mpr
    intro f hf
    by_contra h
    have he : ρ f = Germ.ofFun (fun y => eval (a y) f) := by
      change eval₂ _ _ f = _
      rw [eval₂_eq_eval_map]
      exact geo_germ_eval a f
    exact (geo_germ_nonzero _).mpr (hl _ h) (he.symm.trans hf)
  have hh : Irreducible (MvPolynomial.map ρ (geoHyperSection p C X)) := by
    rw [geoHyperSection_map,show ρ.comp C = j from RingHom.ext (fun c => eval₂Hom_C _ _ _),
      show ρ ∘ X = v from funext fun i => eval₂Hom_X' _ _ _]
    exact geo_hyperplane_generic hp j v hi
  let g := fun y => MvPolynomial.map (eval (a y)) (geoHyperSection p C X)
  have hm (y) : (g y).totalDegree ≤ (geoHyperSection p C X).totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  obtain ⟨y,hy⟩ := (geoGermPoly_irreducible hm (geoGermPoly_map a _) hh).exists
  unfold g at hy
  rw [geoHyperSection_specialize] at hy
  exact y.prop hy

end
end Bogomolov