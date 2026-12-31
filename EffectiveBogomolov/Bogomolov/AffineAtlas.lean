import Bogomolov.Crofton
import Bogomolov.GeoTanCompact

/-! A countable Borel partition by complex analytic charts, with
homogeneous coordinates normalized at one fixed ambient pivot. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {I A : Type*} [Fintype I] {P : A → I → ℂ} {S T : Set A}
    {N d : ℕ}

structure AffineAtlas (P : A → I → ℂ) (T : Set A) (e : Fin (N+1) ≃ I) (d : ℕ) where
  piece : ℕ → Set (Fin d → ℂ)
  point : ℕ → (Fin d → ℂ) → A
  affine : ℕ → (Fin d → ℂ) → Fin N → ℂ
  measurable : ∀ n, MeasurableSet (piece n)
  smooth : ∀ n x, x ∈ piece n → ContDiffAt ℂ 1 (affine n) x
  injective : ∀ n, InjOn (point n) (piece n)
  disjoint : Pairwise (Function.onFun Disjoint (fun n => point n '' piece n))
  normalized : ∀ n x, x ∈ piece n → ∃ c : ℂ, c ≠ 0 ∧
    (P (point n x)) ∘ e = c • Fin.cons 1 (affine n x)
  cover : (⋃ n, point n '' piece n) = T

theorem geo_chart_partition {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [Nonempty Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (Q : Y → I → ℂ)
    (h : ∀ x : Y, ∃ C : OpenPartialHomeomorph Y (Fin d → ℂ), x ∈ C.source ∧ GeoPatch Q C) :
    ∃ (V : ℕ → Set Y) (C : ℕ → OpenPartialHomeomorph Y (Fin d → ℂ)),
      (⋃ n, V n) = univ ∧ Pairwise (Function.onFun Disjoint V) ∧
      (∀ n, MeasurableSet (V n)) ∧ (∀ n, V n ⊆ (C n).source) ∧ ∀ n, GeoPatch Q (C n) := by
  let p (U : Set Y) := ∃ C : OpenPartialHomeomorph Y (Fin d → ℂ),
    U ⊆ C.source ∧ GeoPatch Q C
  have h0 : p ∅ := by
    obtain ⟨C,_,hp⟩ := h (Classical.arbitrary Y)
    exact ⟨C,empty_subset _,hp⟩
  have h1 (x : Y) (_ : x ∈ (univ : Set Y)) :
      ∃ U ∈ 𝓝 x, ∀ t ⊆ U, MeasurableSet t → p t := by
    obtain ⟨C,hC,hp⟩ := h x
    exact ⟨C.source,C.open_source.mem_nhds hC,fun _ ht _ => ⟨C,ht,hp⟩⟩
  obtain ⟨V,he,hd,hm,hp⟩ := geo_measurable_pieces MeasurableSet.univ p h0 h1
  choose C hc hq using hp
  exact ⟨V,C,he,hd,hm,hc,hq⟩

def affinePart (e : Fin (N+1) ≃ I) (v : I → ℂ) (i : Fin N) :=
  geoScale (e 0) 1 v (e i.succ)

omit [Fintype I] in
theorem affinePart_eq (e : Fin (N+1) ≃ I) (v : I → ℂ) (h : v (e 0) ≠ 0) :
    v ∘ e = v (e 0) • Fin.cons 1 (affinePart e v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Function.comp_apply,Pi.smul_apply,Fin.cons_succ,smul_eq_mul,
      affinePart,geoScale]
    field_simp

theorem atlas_of_local [TopologicalSpace A] [SecondCountableTopology A]
    (e : Fin (N+1) ≃ I) (hnt : T.Nonempty) (hp : ∀ x ∈ T, P x (e 0) ≠ 0)
    (h : ∀ x : T, ∃ C : OpenPartialHomeomorph T (Fin d → ℂ),
        x ∈ C.source ∧ GeoPatch (P ∘ Subtype.val) C) :
    Nonempty (AffineAtlas P T e d) := by
  let _ : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  have : Nonempty T := hnt.to_subtype
  obtain ⟨V,C,hcov,hd,hm,hs,hC⟩ := geo_chart_partition (P ∘ Subtype.val) h
  let s (n) := ((C n).symm ⁻¹' V n) ∩ (C n).target
  let u (n) := fun z => ((C n).symm z).val
  have he (n) : u n '' s n = Subtype.val '' V n := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz.1,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have h' := hs n hy
      refine ⟨C n y,⟨?_,(C n).map_source h'⟩,?_⟩
      · rwa [mem_preimage,(C n).left_inv h']
      · exact congrArg Subtype.val ((C n).left_inv h')
  refine ⟨⟨s,u,fun n z => affinePart e (P (u n z)),?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun n => geo_preimage_measurable (C n).open_target.measurableSet
      (C n).symm.continuousOn (hm n)
  · intro n z hz
    have ht := ((hC n).2 z hz.2).normalized 1 (i := e 0)
      (hp (u n z) ((C n).symm z).prop)
    have ha : AnalyticAt ℂ (fun w => affinePart e (P (u n w))) z :=
      (analyticAt_pi_iff (f := fun i w => affinePart e (P (u n w)) i)).mpr fun i =>
        geo_analytic_coord ht (e i.succ)
    exact ha.contDiffAt
  · exact fun n x hx y hy h =>
      (C n).symm.injOn hx.2 hy.2 (Subtype.val_injective h)
  · intro i j hij
    change Disjoint (u i '' s i) (u j '' s j)
    rw [he,he]
    exact disjoint_image_of_injective Subtype.val_injective (hd hij)
  · exact fun n z _ => ⟨_,hp (u n z) ((C n).symm z).prop,affinePart_eq e _
      (hp (u n z) ((C n).symm z).prop)⟩
  · simp_rw [he]
    rw [← image_iUnion,hcov,image_univ,Subtype.range_coe]

end
end Bogomolov
