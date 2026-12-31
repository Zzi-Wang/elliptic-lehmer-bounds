import Bogomolov.MetricFamilyLevi
import Bogomolov.MetricPowerCoordinates

/-! If two finite families have the same sum of adjoint squares, their
canonical metrics have compatible real orthonormal coordinates. This
gives equality of masses for every irreducible cycle. -/

open Set Filter Topology Module MeasureTheory LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A ι κ : Type*} [Fintype I] [AddCommGroup A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem metricFamily_dimension_of_integral {F : Type*} [Field F] {P : A → I → F}
    (H : PolarizedModel P) (u : ι → AddMonoid.End A)
    {d : ℕ} (hR : RegularSeries P (metricFamily P u) d) (h : ∃ i, u i = 1)
    {S : Set A} (hi : @IsIrreducible A (zariski P) S) :
    dimension (metricFamily P u) S = dimension P S := by
  let p : S → A := Subtype.val
  have H₁ := hR.pull p
  have H₂ := (metricFamily_inverse u H.nonzero h).pull p
  have h₁ : @IsIrreducible S (zariski (P ∘ p)) univ := geo_restrict_irreducible hi
  have h₂ := H₁.irreducible h₁
  rw [← slice_dimension,← slice_dimension P]
  exact le_antisymm
    (H₁.dimension_le (fun _ => H.nonzero _) (fun _ => metricFamily_nonzero H.nonzero u _) h₁)
    (H₂.dimension_le (fun _ => metricFamily_nonzero H.nonzero u _) (fun _ => H.nonzero _) h₂)

variable [DecidableEq I] {P : A → I → ℂ} (H : PolarizedModel P)
    (v : ι → GeoAlgebraicEnd P) (w : κ → GeoAlgebraicEnd P)
    (hv : ∃ i, (v i).toAddMonoidHom = AddMonoidHom.id A)
    (hw : ∃ i, (w i).toAddMonoidHom = AddMonoidHom.id A)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {k : ℕ}
    (Q : QuarticLift I ℂ k) (hQ : Q.represents P)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)

def metricFamilyGram (U : ι → Module.End ℝ E) : Module.End ℝ E :=
  ∑ i, adjoint (U i) * U i

omit [DecidableEq ι] in
theorem metricFamilyGram_inner (U : ι → Module.End ℝ E) (x y : E) :
    ⟪x,metricFamilyGram U y⟫ = ∑ i, ⟪U i x,U i y⟫ := by
  simp only [metricFamilyGram,LinearMap.sum_apply,inner_sum,mul_apply_eq_comp,adjoint_inner_right]

def metricFamilyOperator := metricFamilyGram (fun i => geoConjEnd e (geoRepEnd H (v i)))

omit [DecidableEq ι] in
include he in
theorem metricFamilyOperator_inner (x y : geoLie H.toKummerPresentation) :
    ⟪e x,metricFamilyOperator H v e (e y)⟫ =
      ∑ i, canonicalLevi H Q (geoRepEnd H (v i) x) (geoRepEnd H (v i) y) := by
  simp only [metricFamilyOperator,metricFamilyGram_inner,geoConjEnd_apply,e.symm_apply_apply,he]

variable {m n : ℕ} (D : QuarticLift (ι → I) ℂ m) (D' : QuarticLift (κ → I) ℂ n)
    (hD : D.rigid (metricFamily P (fun i => (v i).toAddMonoidHom)))
    (hD' : D'.rigid (metricFamily P (fun i => (w i).toAddMonoidHom)))
    (h : metricFamilyOperator H v e = metricFamilyOperator H w e)

include hQ he hD hD' h in
theorem metricFamily_coordinates :
    let G := metricFamilyAlgebraicModel H v hv
    let G' := metricFamilyAlgebraicModel H w hw
    ∃ (r : geoLie G.toKummerPresentation ≃ₗ[ℝ] archEuclidean P)
      (r' : geoLie G'.toKummerPresentation ≃ₗ[ℝ] archEuclidean P),
      (∀ x y, ⟪r x,r y⟫ = canonicalLevi G D x y) ∧
      (∀ x y, ⟪r' x,r' y⟫ = canonicalLevi G' D' x y) ∧
      (∀ z, geoUniform G' r' z = geoUniform G r z) := by
  intro G G'
  have hd := metricFamily_dimension _ H (metricFamily_algebraic H.toKummerPresentation v).choose_spec hv
  obtain ⟨r,hr⟩ := canonicalRealCoordinates G D hD.1 (congrArg (2*·) hd)
  obtain ⟨L,hL⟩ := metricFamily_equiv H v hv
  obtain ⟨M,hM⟩ := metricFamily_equiv H w hw
  let T := (M.symm.trans L).toLinearEquiv.restrictScalars ℝ
  let r' := T.trans r
  have hT (x) : r' (M x) = r (L x) := by
    change r (L (M.symm (M x))) = _
    rw [M.symm_apply_apply]
  refine ⟨r,r',hr,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := M.surjective x
    obtain ⟨y,rfl⟩ := M.surjective y
    rw [hT,hT,hr,metricFamily_levi H v G L hL Q D hQ hD,
      metricFamily_levi H w G' M hM Q D' hQ hD',
      ← metricFamilyOperator_inner H v e Q he,← metricFamilyOperator_inner H w e Q he,h]
  · intro z
    obtain ⟨x,rfl⟩ := (r.surjective.comp L.surjective) z
    rw [Function.comp_apply,geoUniform_apply G r,r.symm_apply_apply,hL,← hT,
      geoUniform_apply G' r',r'.symm_apply_apply,hM]

theorem metricUniform_mass_equal {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J]
    [DecidableEq K] {R : A → J → ℂ} {R' : A → K → ℂ}
    [MeasurableSpace E] [BorelSpace E] (G : PolarizedModel R) (G' : PolarizedModel R')
    (r : geoLie G.toKummerPresentation ≃ₗ[ℝ] E)
    (r' : geoLie G'.toKummerPresentation ≃ₗ[ℝ] E)
    (ht : ∀ z, geoUniform G' r' z = geoUniform G r z)
    {S : Set A} (hd : dimension R' S = dimension R S) :
    geoMass G' r' S = geoMass G r S := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have hp (z) : L z ∈ geoPeriods G' r' ↔ z ∈ geoPeriods G r := by
    change geoUniform G' r' z = 0 ↔ geoUniform G r z = 0
    rw [ht]
  have hs (z) : geoUniform G' r' (L z) ∈ S ↔ geoUniform G r z ∈ S :=
    (congrArg (· ∈ S) (ht z)).to_iff
  have he := metricChange_cell G G' r r' L hp hs hd
  rw [geoMass,geoMass,hd,Measure.real_def,Measure.real_def,he,
    geoCycleMeasure,Measure.restrict_apply (geoCell_measurable G r)]
  rw [show (L : E → E) = id from rfl,Set.image_id]

end
end Bogomolov
