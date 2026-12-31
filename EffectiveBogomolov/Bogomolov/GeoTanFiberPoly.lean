import Bogomolov.GeoTanSecant

/-! Elementary degree-free bounds for the fibres of a coordinate
projection. The Hilbert dimension forces one homogeneous relation for
each omitted coordinate. After dehomogenization its leading coefficient
cuts out a proper exceptional set in the projection space. -/
namespace Bogomolov
open MvPolynomial Set Filter
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I J F A : Type*} [Field F]

def geoSpecial (a : F) (f : MvPolynomial (Option J) F) : MvPolynomial J F :=
  aeval (fun i => i.elim (C a) X) f

theorem geoSpecial_eval (a : F) (f : MvPolynomial (Option J) F) (x : J → F) :
    eval x (geoSpecial a f) = eval (fun i => i.elim a x) f := by
  rw [geoSpecial,eval_substitute]
  congr 2
  funext i
  cases i with
  | none => exact eval_C _
  | some i => exact eval_X _

theorem geoSpecial_ne [Infinite F] {a : F} (ha : a ≠ 0)
    {f : MvPolynomial (Option J) F} {n : ℕ} (hf : f.IsHomogeneous n) (hn : f ≠ 0) :
    geoSpecial a f ≠ 0 := by
  intro h
  apply hn
  apply MvPolynomial.funext_set (fun _ => univ \ {0}) (fun _ =>
    infinite_univ.sdiff (finite_singleton _))
  intro x hx
  have hx' : x none ≠ 0 := (hx none (mem_univ _)).2
  let c := a / x none
  let y := fun j : J => c * x (some j)
  have he : (fun i : Option J => i.elim a y) = c • x := by
    funext i
    cases i with
    | none => exact (div_mul_cancel₀ _ hx').symm
    | some i => rfl
  have hz := geoSpecial_eval a f y
  rw [h,map_zero,he,hf.eval_smul] at hz
  rw [map_zero]
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (div_ne_zero ha hx'))

variable [Fintype I] {P : A → I → F} {S : Set A}

theorem geo_coordinate_relation [Fintype J] (j : J → I)
    (hd : dimension P S + 1 < Fintype.card J) :
    ∃ (n : ℕ) (f : MvPolynomial J F),
      f.IsHomogeneous n ∧ f ≠ 0 ∧ rename j f ∈ locusIdeal P S := by
  have hi : ¬ AlgebraicIndependent F (geoCoord (locusIdeal P S) ∘ j) :=
    fun h => hd.not_ge (geoCoord_card_le h)
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨f,hf,hne⟩ := hi
  rw [geoCoord_eval,Ideal.Quotient.eq_zero_iff_mem] at hf
  have he : ∃ n, homogeneousComponent n f ≠ 0 := by
    by_contra! h
    exact hne (by rw [← sum_homogeneousComponent f]; simp only [h,Finset.sum_const_zero])
  obtain ⟨n,hn⟩ := he
  refine ⟨n,_,homogeneousComponent_isHomogeneous n f,hn,?_⟩
  rw [rename_homogeneousComponent]
  exact (mem_iff_homogeneousComponent_mem (locus_homogeneous P S) _).mp hf n

theorem geo_fiber_polynomial {P : A → I → ℂ} {S : Set A} {a : ℂ} (ha : a ≠ 0)
    (i : I) (j : Fin (dimension P S) → I) (k : I) :
    ∃ g : Polynomial (MvPolynomial (Fin (dimension P S)) ℂ), g ≠ 0 ∧
      ∀ z ∈ geoSliceSet (locusIdeal P S) i a,
        Polynomial.eval (z k) (g.map (eval (z ∘ j))) = 0 := by
  let J := Fin (dimension P S)
  let t := fun u : Option (Option J) => u.elim i (fun x => x.elim k j)
  obtain ⟨n,f,hf,hn,hm⟩ := geo_coordinate_relation (P := P) (S := S) t (by simp [J])
  let g := optionEquivLeft ℂ J (geoSpecial a f)
  have hg : g ≠ 0 := fun h => geoSpecial_ne ha hf hn
    ((optionEquivLeft ℂ J).injective (h.trans (map_zero _).symm))
  refine ⟨g,hg,fun z hz => ?_⟩
  have he := hz.2 _ hm
  rw [eval_rename] at he
  have he' : z ∘ t = fun u : Option (Option J) => u.elim a (fun x => x.elim (z k) (z ∘ j)) := by
    funext u
    cases u with
    | none => exact hz.1
    | some x => cases x <;> rfl
  rw [he',← geoSpecial_eval,optionEquivLeft_elim_eval] at he
  exact he

theorem geo_fiber_candidates {P : A → I → ℂ} {S : Set A} {a : ℂ} (ha : a ≠ 0)
    (i : I) (j : Fin (dimension P S) → I) (k : I) :
    ∃ (f : MvPolynomial (Fin (dimension P S)) ℂ) (N : ℕ), f ≠ 0 ∧
      ∀ y, eval y f ≠ 0 → ∃ R : Finset ℂ, R.card ≤ N ∧
        ∀ z ∈ geoSliceSet (locusIdeal P S) i a, z ∘ j = y → z k ∈ R := by
  classical
  obtain ⟨g,hg,he⟩ := geo_fiber_polynomial (P := P) (S := S) ha i j k
  refine ⟨g.leadingCoeff,g.natDegree,Polynomial.leadingCoeff_ne_zero.mpr hg,fun y hy => ?_⟩
  let p := g.map (eval y)
  have hp : p ≠ 0 := by
    intro h
    unfold p at h
    apply hy
    change eval y (g.coeff g.natDegree) = _
    rw [← Polynomial.coeff_map,h,Polynomial.coeff_zero]
  refine ⟨p.roots.toFinset,p.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' p).trans Polynomial.natDegree_map_le),fun z hz h => ?_⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
  have h' := he z hz
  rw [h] at h'
  exact h'

end
end Bogomolov