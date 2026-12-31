import Bogomolov.GeoTanTensorGeometric
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Generic affine hyperplane sections of a hypersurface. We keep
the substitutions explicit on coefficient rings so that both
specialization and the two-point incidence calculation can be done
before passage to an algebraic closure. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {ι R S F : Type*} [Fintype ι] [CommRing F] [CommRing R] [CommRing S]

def geoAffineLine (a : Option ι → R) (x : ι → R) := a none + ∑ i, a (some i) * x i

def geoHyperPoint (a : Option ι → R) (x : ι → R) : Option ι → R
  | none => geoAffineLine a x
  | some i => x i

def geoHyperSection (p : MvPolynomial (Option ι) F) (ρ : F →+* R) (a : Option ι → R) :=
  eval₂Hom (C.comp ρ) (geoHyperPoint (C ∘ a) (X : ι → MvPolynomial ι R)) p

theorem geoHyperPoint_map (a : Option ι → R) (x : ι → R) (φ : R →+* S) :
    (fun i => φ (geoHyperPoint a x i)) = geoHyperPoint (φ ∘ a) (φ ∘ x) := by
  funext i
  cases i <;> simp [geoHyperPoint,geoAffineLine]

theorem geoHyperSection_eval (p : MvPolynomial (Option ι) F) (ρ : F →+* R)
    (a : Option ι → R) (φ : R →+* S) (x : ι → S) :
    eval₂Hom φ x (geoHyperSection p ρ a) = eval₂Hom (φ.comp ρ) (geoHyperPoint (φ ∘ a) x) p := by
  rw [geoHyperSection,← RingHom.comp_apply,comp_eval₂Hom,geoHyperPoint_map]
  apply eval₂Hom_congr _ _ rfl
  · ext y
    simp only [RingHom.comp_apply,eval₂Hom_C]
  · have h₁ : (eval₂Hom φ x) ∘ C ∘ a = φ ∘ a := funext fun _ => eval₂Hom_C _ _ _
    have h₂ : (eval₂Hom φ x) ∘ X = x := funext fun _ => eval₂Hom_X' _ _ _
    rw [h₁,h₂]

theorem geoHyperSection_map (p : MvPolynomial (Option ι) F) (ρ : F →+* R)
    (a : Option ι → R) (φ : R →+* S) :
    MvPolynomial.map φ (geoHyperSection p ρ a) =
      geoHyperSection p (φ.comp ρ) (φ ∘ a) := by
  rw [geoHyperSection,← RingHom.comp_apply,comp_eval₂Hom,geoHyperPoint_map,geoHyperSection]
  apply eval₂Hom_congr _ _ rfl
  · ext y
    simp only [RingHom.comp_apply,MvPolynomial.map_C]
  · have h₁ : (MvPolynomial.map φ) ∘ C ∘ a = (C : S →+* MvPolynomial ι S) ∘ φ ∘ a :=
      funext fun _ => MvPolynomial.map_C _ _
    have h₂ : (MvPolynomial.map φ) ∘ (X : ι → MvPolynomial ι R) = X :=
      funext fun _ => MvPolynomial.map_X _ _
    rw [h₁,h₂]

theorem geoHyperSection_value (p : MvPolynomial (Option ι) F)
    (a : Option ι → F) (x : ι → F) :
    eval x (geoHyperSection p (RingHom.id F) a) = eval (geoHyperPoint a x) p :=
  geoHyperSection_eval p _ _ (RingHom.id F) _

abbrev GeoHyperRing (ι F : Type*) [CommRing F] := MvPolynomial (Option ι) F

def geoGenericSection (p : GeoHyperRing ι F) (K : Type*) [CommRing K]
    [Algebra (GeoHyperRing ι F) K] :=
  geoHyperSection p ((algebraMap (GeoHyperRing ι F) K).comp C)
    ((algebraMap (GeoHyperRing ι F) K) ∘ X)

theorem geoGenericSection_map (p : GeoHyperRing ι F) (ρ : GeoHyperRing ι F →+* R) :
    MvPolynomial.map ρ (geoHyperSection p C X) = geoHyperSection p (ρ.comp C) (ρ ∘ X) :=
  geoHyperSection_map _ _ _ _

end
end Bogomolov