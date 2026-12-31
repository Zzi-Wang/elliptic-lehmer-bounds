import Bogomolov.ArithSurfacePolynomial
import Bogomolov.ArithOrbitFlag
import Bogomolov.OrbitIndex

/-! Degrees on the two-stage signed section. Polarization on the
surface reduces both degrees to five ordinary projective degrees,
all with a positive copy of the original split system. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [Field F] [IsAlgClosed F]
    {P : A → I → F} {S T : Set A} {U : Set (A × A)} {k m m' : ℕ}
    {M N : SectionFamily A F} {σ : Bool} {a b p q l : ℕ}

omit [IsAlgClosed F] in
theorem signed_surface_dim (hp : ∀ x, P x ≠ 0) (hb : N.RegularOn P)
    (hr : SignedRegular P) (hl : 0 < l) (hT : @IsIrreducible A (zariski P) T)
    (hd : dimension P T = 1) (hi : @IsIrreducible (A × A) (zariski (signedBase P N σ b l))
      (T ×ˢ T)) :
    dimension (signedBase P N σ b l) (T ×ˢ T) = 2 := by
  let R := segreSquare P
  let L := signedBase P N σ b l
  have h₀ : ∀ x, R x ≠ 0 := fun x => outerVector_ne (hp x.1) (hp x.2)
  have h₁ : ∀ x, L x ≠ 0 := signedBase_ne σ b l hp
  obtain ⟨d,hd'⟩ := signedBase_inverse (N := N) σ b l hp hl
  obtain ⟨e,he⟩ := signedBase_regular σ b l hb hr
  have hA := sectionFamily_regular h₁ he
  have hB := (sectionFamily_recovers h₁).compose hd'
  have hR := hd'.locus_integral hi
  have he₁ := hB.dimension hA h₀ hR
  have he₂ : sectionSet (sectionFamily L h₁).coords = sectionSet L :=
    (sectionFamily L h₁).sectionSet_coords
  rw [sectionSet_dimension he₂] at he₁
  have h₂ := (projective_outer hp hp hT.1 hT.1).1
  rw [hd] at h₂
  exact he₁.trans h₂

theorem signed_curve_degrees (hp : ∀ x, P x ≠ 0) (hc : projectivelyClosed P)
    (hr : SignedRegular P) (ha : M.RegularOn P) (hb : N.RegularOn P)
    (hp' : 0 < p) (hq' : 0 < q) (hl : 0 < l)
    (hT : @IsIrreducible A (zariski P) T) (hd : dimension P T = 1)
    (hf : ProjectiveFlag (signedBase P N σ b l) (T ×ˢ T) U 1 m') :
    let Q := sectionFamily P hp
    let X := signedFamily Q M σ a p
    let Y := splitFamily Q M a q
    let Z := signedFamily Q N σ b l
    let S := T ×ˢ T
    2*X.degree U = m'*((X+Z).degree S-X.degree S-Z.degree S) ∧
      2*Y.degree U = m'*((Y+Z).degree S-Y.degree S-Z.degree S) := by
  intro Q X Y Z T₂
  have hL := signedBase_ne (N := N) σ b l hp
  have hL' := signedBase_closed σ b l hp hb hr hc hl
  obtain ⟨d,h₁⟩ := signedBase_inverse (N := N) σ b l hp hl
  obtain ⟨e,h₂⟩ := signedBase_regular σ b l hb hr
  have h₃ := (signedFamily_regular hp σ a p ha hr).compose h₁
  have h₄ := (splitFamily_regular hp a q ha).compose h₁
  have h₅ := (signedFamily_recovers (M := M) hp σ a p hp').compose h₂
  have h₆ := (splitFamily_recovers (M := M) hp a q hq').compose h₂
  have h₇ := signed_surface_dim hp hb hr hl hT hd hf.start_integral
  have he : sectionFamily (signedBase P N σ b l) hL = Z := signedBase_family σ b l hp hL
  exact ⟨SectionFamily.surface_cut_degree h₃ h₅ hL hL' hf h₇ he,
    SectionFamily.surface_cut_degree h₄ h₆ hL hL' hf h₇ he⟩

variable [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (H : PolarizedModel P) (u v : geoEndRing H) (W : SquareWeights) {r : ℕ}

def squareCutFamily (σ : Bool) (k : ℕ) :=
  signedFamily (H.orbitFamily k) (H.orbitEnd k v.val) σ W.b W.l

theorem square_cut_degrees (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) :
    let X := squareLeft H u W σ k
    let Y := squareRight H u W k
    let Z := squareCutFamily H v W σ k
    let T₂ := T ×ˢ T
    2*X.degree U = m'*((X+Z).degree T₂-X.degree T₂-Z.degree T₂) ∧
      2*Y.degree U = m'*((Y+Z).degree T₂-Y.degree T₂-Z.degree T₂) := by
  have ht := (hf.degree (orbitPair_nonzero H.nonzero k)
    ((H.orbitPair_degree hf.start_integral.1 k).1.trans hd)).1
  exact signed_curve_degrees (orbitPair_nonzero H.nonzero k) (H.orbitPair_closed k)
    (H.orbitPair_signedRegular k) (endFamily_regular H u k) (endFamily_regular H v k)
    W.hp W.hq W.hl hf.integral ht hl (a := W.a)

theorem square_cut_degrees_real (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) :
    let X := squareLeft H u W σ k
    let Y := squareRight H u W k
    let Z := squareCutFamily H v W σ k
    let T₂ := T ×ˢ T
    2*(X.degree U:ℝ) = m'*(((X+Z).degree T₂:ℝ)-X.degree T₂-Z.degree T₂) ∧
      2*(Y.degree U:ℝ) = m'*(((Y+Z).degree T₂:ℝ)-Y.degree T₂-Z.degree T₂) := by
  obtain ⟨h₁,h₂⟩ := square_cut_degrees H u v W hf hl hd
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

end
end Bogomolov
