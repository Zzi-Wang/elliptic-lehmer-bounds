import SchemeBridge.MetricCycle
import Bogomolov.MetricFamilyMixed

/-! Equality of canonical Hermitian forms for two tensor families
implies equality of degrees on all integral subvarieties and of the
two first mixed degrees in positive dimension. -/

open Bogomolov Set Module MeasureTheory LinearMap NumberField
open scoped RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {I A ι κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [Fintype ι] [Fintype κ]

section
variable {P : A → I → ℂ} (H : PolarizedModel P)
    (v : ι → GeoAlgebraicEnd P) (w : κ → GeoAlgebraicEnd P)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {k : ℕ}
    (Q : QuarticLift I ℂ k)

theorem metric_family_complex_degree
    (hv : ∃ i, (v i).toAddMonoidHom = AddMonoidHom.id A)
    (hw : ∃ j, (w j).toAddMonoidHom = AddMonoidHom.id A)
    (hQ : Q.represents P) (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)
    (h : metricFamilyOperator H v e = metricFamilyOperator H w e)
    {S : Set A} (hz : @IsClosed A (zariski P) S) (hi : @IsIrreducible A (zariski P) S) :
    projectiveDegree (metricFamily P (fun i => (v i).toAddMonoidHom)) S =
      projectiveDegree (metricFamily P (fun j => (w j).toAddMonoidHom)) S := by
  classical
  let G := metricFamilyAlgebraicModel H v hv
  let G' := metricFamilyAlgebraicModel H w hw
  obtain ⟨m,D,hD⟩ := G.toKummerPresentation.rigid_lift
  obtain ⟨n,D',hD'⟩ := G'.toKummerPresentation.rigid_lift
  obtain ⟨r,r',hr,hr',hU⟩ := metricFamily_coordinates H v w hv hw e Q hQ he D D' hD hD' h
  have h₁ := (metricFamily_algebraic H.toKummerPresentation v).choose_spec
  have h₂ := (metricFamily_algebraic H.toKummerPresentation w).choose_spec
  have hd := (metricFamily_dimension_of_integral H _ h₂ hw hi).trans
    (metricFamily_dimension_of_integral H _ h₁ hv hi).symm
  have ht := metricFamily_topology _ h₁ hv H.nonzero
  have ht' := metricFamily_topology _ h₂ hw H.nonzero
  have hm := metricUniform_mass_equal G G' r r' hU hd
  rw [metric_cycle_real_degree G D hD.1 r hr (by rw [ht]; exact hz) (by rw [ht]; exact hi),
    metric_cycle_real_degree G' D' hD'.1 r' hr' (by rw [ht']; exact hz) (by rw [ht']; exact hi)] at hm
  exact Int.cast_injective (α := ℝ) hm.symm

end

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : A → I → F} {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P) (v : InfinitePlace K)
    (u : ι → geoEndRing H) (w : κ → geoEndRing H)
    (hu : ∃ i, u i = 1) (hw : ∃ j, w j = 1)
    (h : metricFamilyGram (D.realRepresentation H v ∘ u) =
      metricFamilyGram (D.realRepresentation H v ∘ w))

include hu hw h in
theorem metric_family_degree {S : Set A} (hi : @IsIrreducible A (zariski P) S) :
    projectiveDegree (metricFamily P (fun i => (u i).val)) S =
      projectiveDegree (metricFamily P (fun j => (w j).val)) S := by
  let B := geoExtension (archFiberEmbedding v)
  rw [← B.metricEndFamily_degree H u hu,← B.metricEndFamily_degree H w hw]
  exact metric_family_complex_degree (B.polarized H) _ _ (D.archAxes H v) _
    (B.metricEndFamily_id H u hu) (B.metricEndFamily_id H w hw)
    (D.arch_doubling H v) (D.archAxes_inner H v) h (B.subvar_closed _ S) (B.integral _ hi)

include hu hw h in
theorem metric_family_first_degree {S : Set A} (hi : @IsIrreducible A (zariski P) S)
    (hd : 0 < dimension P S) :
    firstDegree (metricFamily P (fun i => (u i).val)) (metricFamily P (fun j => (w j).val)) S =
      projectiveDegree (metricFamily P (fun j => (w j).val)) S := by
  classical
  let f := fun t : geoEndRing H => t.val
  let R := metricFamily P (f ∘ u)
  let T := metricFamily P (f ∘ w)
  obtain ⟨d,hr⟩ := metricFamily_regular_pair H w u hw
  have ht : @IsIrreducible A (zariski T) S := by
    rw [show zariski T = zariski P from metricFamily_model_topology H w hw]
    exact hi
  have ht' := metricFamily_dimension_of_integral H _
    (metricFamily_regular_geo H w).choose_spec (hw.imp fun _ hj => by rw [hj]; rfl) hi
  change firstDegree R T S = projectiveDegree T S
  rw [firstDegree,← slice_degree T]
  apply metricSeries_first_mixed (hr.pull (Subtype.val : S → A))
    (fun x => (metricFamilyModel H u hu).nonzero x)
    (fun x => (metricFamilyModel H w hw).nonzero x)
    (arith_restrict_integral ht) (hd.trans_eq ((slice_dimension T S).trans ht').symm)
  intro n hn
  change projectiveDegree (arith_slice (scaledDiagonal R T 1 n) S) univ =
    projectiveDegree (arith_slice (seriesPower T (1+n)) S) univ
  rw [slice_degree,slice_degree]
  exact (metricRepeatedUnion_degree P u w f 1 n S).symm.trans
    ((metric_family_degree D H v (metricRepeatedUnion u w 1 n) (metricRepeated w (1+n))
      (metricRepeatedUnion_id hw hn) (metricRepeated_id hw (by omega))
      (metricRepeatedUnion_eq (D.realRepresentation H v) u w 1 n h) hi).trans
      (metricRepeated_degree P w f (1+n) S))

include hu hw h in
theorem metric_family_comparison (hd : 0 < ambientDim P) :
    let R := metricFamily P (fun i => (u i).val)
    let T := metricFamily P (fun j => (w j).val)
    projectiveDegree R univ = projectiveDegree T univ ∧
      projectiveMixed R T 1 = projectiveDegree T univ ∧
      projectiveMixed T R 1 = projectiveDegree R univ ∧
      (∃ d, RegularSeries R T d) ∧ (∃ d, RegularSeries T R d) := by
  classical
  intro R T
  have hi₁ := (metricFamilyModel H u hu).integral
  have hi₂ := (metricFamilyModel H w hw).integral
  have hdim₁ : 0 < dimension R univ := hd.trans_eq (metricFamily_model_dim H u hu).symm
  have hdim₂ : 0 < dimension T univ := hd.trans_eq (metricFamily_model_dim H w hw).symm
  have hd₁ := (metricFamilyModel H u hu).nonzero
  have hd₂ := (metricFamilyModel H w hw).nonzero
  obtain ⟨a,ha⟩ := metricFamily_regular_pair H u w hu
  obtain ⟨b,hb⟩ := metricFamily_regular_pair H w u hw
  refine ⟨metric_family_degree D H v u w hu hw h H.integral,
    metricSeries_first_mixed hb hd₁ hd₂ hi₂ hdim₂ ?_,
    metricSeries_first_mixed ha hd₂ hd₁ hi₁ hdim₁ ?_,⟨a,ha⟩,⟨b,hb⟩⟩
  · intro n hn
    let f := fun t : geoEndRing H => t.val
    exact (metricRepeatedUnion_degree P u w f 1 n univ).symm.trans
      ((metric_family_degree D H v (metricRepeatedUnion u w 1 n) (metricRepeated w (1+n))
        (metricRepeatedUnion_id hw hn) (metricRepeated_id hw (by omega))
        (metricRepeatedUnion_eq (D.realRepresentation H v) u w 1 n h) H.integral).trans
        (metricRepeated_degree P w f (1+n) univ))
  · intro n hn
    let f := fun t : geoEndRing H => t.val
    exact (metricRepeatedUnion_degree P w u f 1 n univ).symm.trans
      ((metric_family_degree D H v (metricRepeatedUnion w u 1 n) (metricRepeated u (1+n))
        (metricRepeatedUnion_id hu hn) (metricRepeated_id hu (by omega))
        (metricRepeatedUnion_eq (D.realRepresentation H v) w u 1 n h.symm) H.integral).trans
        (metricRepeated_degree P u f (1+n) univ))

include hu in
theorem metric_family_power_comparison (hd : 0 < ambientDim P) {c : ℕ} (hc : 0 < c)
    (he : metricFamilyGram (D.realRepresentation H v ∘ u) =
      (c:ℝ) • (1 : Module.End ℝ (archEuclidean P))) :
    let R := metricFamily P (fun i => (u i).val)
    let T := seriesPower P c
    projectiveDegree R univ = projectiveDegree T univ ∧
      projectiveMixed R T 1 = projectiveDegree T univ ∧
      projectiveMixed T R 1 = projectiveDegree R univ ∧
      (∃ d, RegularSeries R T d) ∧ (∃ d, RegularSeries T R d) := by
  let z := fun _ : Fin c => (1 : geoEndRing H)
  have hz : ∃ i, z i = 1 := ⟨⟨0,hc⟩,rfl⟩
  have h' : metricFamilyGram (D.realRepresentation H v ∘ u) =
      metricFamilyGram (D.realRepresentation H v ∘ z) := by
    simp only [z,Function.comp_def,map_one,metricFamilyGram_identity]
    exact he
  exact metric_family_comparison D H v u z hu hz h' hd

end SchemeBridge
end

