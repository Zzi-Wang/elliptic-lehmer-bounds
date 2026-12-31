import Bogomolov.GeoTanGenericIrreducible
import Bogomolov.GeoTanTransfer

/-! Polynomials of uniformly bounded total degree in an ultrafilter
are genuine polynomials over the field of coefficient germs. In
particular a bad factorization in arbitrarily general fibres gives
a factorization of the generic polynomial. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {ι Y F R S : Type*} [Field F] [CommRing R] [CommRing S] {l : Ultrafilter Y}

def geoGermRing (l : Ultrafilter Y) (f : R →+* S) :
    GeoGerm l R →+* GeoGerm l S where
  toFun := Germ.map f
  map_zero' := congrArg (Germ.const (l := (l : Filter Y))) (map_zero f)
  map_one' := congrArg (Germ.const (l := (l : Filter Y))) (map_one f)
  map_add' x y := by
    induction x,y using Germ.inductionOn₂
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_add f _ _)
  map_mul' x y := by
    induction x,y using Germ.inductionOn₂
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_mul f _ _)

def geoGermPoly (l : Ultrafilter Y) :
    MvPolynomial ι (GeoGerm l F) →+* GeoGerm l (MvPolynomial ι F) :=
  eval₂Hom (geoGermRing l C) (Germ.const ∘ X)

theorem geoGermPoly_coeff (p : MvPolynomial ι (GeoGerm l F)) (m : ι →₀ ℕ) :
    Germ.map (fun q : MvPolynomial ι F => q.coeff m) (geoGermPoly l p) = p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C c =>
    rw [geoGermPoly,eval₂Hom_C,coeff_C]
    induction c using Germ.inductionOn with
    | _ c =>
      by_cases hm : m = 0
      · rw [ite_eq_left hm]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun y => (coeff_C m (c y)).trans (ite_eq_left hm))
      · rw [ite_eq_right hm]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun y => (coeff_C m (c y)).trans (ite_eq_right hm))
  | add p q hp hq =>
    rw [map_add,AddMonoidAlgebra.coeff_add,add_apply,← hp,← hq]
    generalize geoGermPoly l p = a
    generalize geoGermPoly l q = b
    induction a,b using Germ.inductionOn₂
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)
  | mul_X p i hp =>
    rw [map_mul,show geoGermPoly l (X i : MvPolynomial ι (GeoGerm l F)) =
      Germ.const (X i) from eval₂Hom_X' _ _ _,coeff_mul_X',← hp]
    generalize geoGermPoly l p = a
    induction a using Germ.inductionOn with
    | _ a =>
      by_cases h : i ∈ m.support
      · rw [ite_eq_left h]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (coeff_mul_X' _ _ _).trans (ite_eq_left h))
      · rw [ite_eq_right h]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (coeff_mul_X' _ _ _).trans (ite_eq_right h))

theorem geoGermPoly_injective : Function.Injective (geoGermPoly (ι := ι) (F := F) l) := by
  intro p q h
  ext m
  rw [← geoGermPoly_coeff,← geoGermPoly_coeff q,h]

theorem geoGermPoly_monomial (m : ι →₀ ℕ) (a : Y → F) :
    geoGermPoly l (monomial m (Germ.ofFun a)) =
      Germ.ofFun (fun y => monomial m (a y)) := by
  rw [geoGermPoly,eval₂Hom_monomial]
  have h : (m.prod fun i k => (Germ.const (l := (l : Filter Y)) (X i : MvPolynomial ι F))^k) =
      Germ.const (m.prod fun i k => (X i : MvPolynomial ι F)^k) := by
    simp only [Finsupp.prod]
    let φ : MvPolynomial ι F →+* GeoGerm l (MvPolynomial ι F) := {
      toFun := Germ.const
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
    exact (Finset.prod_congr rfl fun i _ => (map_pow φ _ _).symm).trans (map_prod φ _ _).symm
  simp only [Function.comp_apply,h]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => monomial_eq.symm)

theorem geoGermPoly_lift [Finite ι] (p : Y → MvPolynomial ι F)
    {n : ℕ} (hp : ∀ᶠ y in (l : Filter Y), (p y).totalDegree ≤ n) :
    ∃ q : MvPolynomial ι (GeoGerm l F), geoGermPoly l q = Germ.ofFun p := by
  classical
  let s := (Finsupp.finite_of_degree_le (σ := ι) n).toFinset
  refine ⟨∑ i ∈ s, monomial i (Germ.ofFun fun y => (p y).coeff i),?_⟩
  rw [map_sum]
  simp_rw [geoGermPoly_monomial]
  let g := fun i y => monomial i ((p y).coeff i)
  have h : ∑ i ∈ s, Germ.ofFun (l := (l : Filter Y)) (g i) =
      Germ.ofFun (∑ i ∈ s, g i) := (map_sum (Germ.coeRingHom (l : Filter Y)) g s).symm
  refine h.trans (Germ.coe_eq.mpr ?_)
  filter_upwards [hp] with y hy
  rw [Finset.sum_apply]
  conv_rhs => rw [(p y).as_sum]
  symm
  apply Finset.sum_subset
  · intro i hi
    exact (Finsupp.finite_of_degree_le n).mem_toFinset.mpr ((le_totalDegree hi).trans hy)
  · intro i _ hi
    rw [notMem_support_iff.mp hi,map_zero]

theorem geo_germ_units {a : Y → R}
    (h : IsUnit (Germ.ofFun (l := (l : Filter Y)) a)) :
    ∀ᶠ y in (l : Filter Y), IsUnit (a y) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  induction b using Germ.inductionOn with
  | _ b =>
    have he : ∀ᶠ y in (l : Filter Y), a y * b y = 1 := Germ.coe_eq.mp hb
    exact he.mono fun y hy => isUnit_iff_exists_inv.mpr ⟨b y,hy⟩

end
end Bogomolov