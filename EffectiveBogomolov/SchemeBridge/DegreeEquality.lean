import SchemeBridge.RestrictDegree
import SchemeBridge.DiagonalPower

/-! Comparison between the degree from the Euler-characteristic
intersection number and the Hilbert degree of the projective point set. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Picard
open scoped MonoidalCategory MonObj
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

open Filter Bogomolov AlgebraicGeometry.PaperVExpansion

variable [IsAlgClosed K] (L : Polarization A) {k : ℕ}

theorem coord_intrinsic_degree (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic)
    {Y : Scheme.{u}} (i : Y ⟶ A.left) [IsClosedImmersion i] [IsIntegral Y]
    (hs : (pointsOfImmersion i).Nonempty) (r : ℕ) (hr : topologicalKrullDim Y = r)
    (hD : dimension (coord A φ) (pointsOfImmersion i) = r) :
    L.degreeAt i r hr = geomDegree (coord A φ) (k*L.denominator) (pointsOfImmersion i) := by
  let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  let M := (Scheme.Modules.pullback i).obj L.bundle
  have ha := restrict_ample i L.bundle L.ample
  obtain ⟨p,hp,he⟩ := exists_degree_lt_eventually_finrank_globalSections_eq
    K (i ≫ A.hom) r hr M ha
  let g : ℕ → ℤ := fun b => (Module.finrank K (globalModule (i ≫ A.hom)
    (Scheme.Modules.tensorPowerModules M (b:ℤ))) : ℤ)
  have hg : ∀ᶠ b : ℕ in atTop,
      (g b:ℚ) = (degreeWithRespectTo K (i ≫ A.hom) (𝟙 Y) r hr M ha:ℚ) / (r.factorial:ℚ) *
        (b:ℚ)^r + p.eval (b:ℚ) := by
    filter_upwards [he] with b hb
    dsimp only [g]
    rw [Int.cast_natCast]
    exact hb
  have ht : ∀ᶠ d : ℕ in atTop, hilbert (locusIdeal (coord A φ) (pointsOfImmersion i)) (2*d) =
      g (k*(2*d)) := diagonal_hilbert_power φ i L hφ hs
  rw [normalized_degree_from_subsequence (coord A φ) (pointsOfImmersion i)
    (by decide : 0 < 2) hk hD hp hg ht L.denominator]
  unfold Polarization.degreeAt
  rw [degree_restrict A.hom i L.bundle L.ample]

theorem coord_volume_eq (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic) :
    L.volume = geomDegree (coord A φ) (k*L.denominator) Set.univ := by
  have : IsIntegral A.left := (inferInstance : IsVariety K A.hom).toIsIntegral
  have h := coord_intrinsic_degree φ L hk hφ (𝟙 A.left)
    (by rw [pointsOfImmersion_ambient]; exact Set.univ_nonempty) _ (dim_ambient A)
    (by rw [pointsOfImmersion_ambient,dim_of_equal (coord_dim A φ)]; rfl)
  rw [pointsOfImmersion_ambient] at h
  exact h

theorem coord_degree_eq (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic) (Z : Subvar A.left) :
    L.degree Z = geomDegree (coord A φ) (k*L.denominator) (pointsOn A Z) := by
  have : IsIntegral Z.val.subscheme := Z.property
  have h := coord_intrinsic_degree φ L hk hφ Z.val.subschemeι
    (by rw [pointsOfImmersion_subscheme]; exact (pointsOn_irreducible A Z).1)
    _ (dim_subscheme A Z)
    (by rw [pointsOfImmersion_subscheme,dim_of_equal (coord_subdim A φ Z)])
  rw [pointsOfImmersion_subscheme] at h
  exact h

end SchemeBridge
end

