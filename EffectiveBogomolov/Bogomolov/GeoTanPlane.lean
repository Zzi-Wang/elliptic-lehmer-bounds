import Bogomolov.GeoTanRegular
import Bogomolov.Eigenframe

/-! The real tangent planes in an arbitrary real linear frame of
the complex Lie algebra. Every proper linear subspace misses tangent
directions on a nonempty principal open inside the regular locus. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I A E : Type*} [AddCommGroup A] {P : A → I → ℂ} {S : Set A}
    (H : KummerPresentation P) [AddCommGroup E] [Module ℝ E]

def geoLiePlane (S : Set A) (x : A) : Submodule ℂ (geoLie H) :=
  (geoTangent H S x).comap (geoLie H).subtype

def geoPlane (e : geoLie H ≃ₗ[ℝ] E) (S : Set A) (x : A) : Submodule ℝ E :=
  ((geoLiePlane H S x).restrictScalars ℝ).map e.toLinearMap

theorem geoLiePlane_map {x : A} (hx : x ∈ S) :
    (geoLiePlane H S x).map (geoLie H).subtype = geoTangent H S x := by
  rw [geoLiePlane,Submodule.map_comap_subtype,inf_eq_right.mpr (geoTangent_le H hx)]

theorem geoPlane_iff (e : geoLie H ≃ₗ[ℝ] E) {x : A} {u : E} :
    u ∈ geoPlane H e S x ↔ (e.symm u).val ∈ geoTangent H S x := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
    exact hv
  · intro h
    exact ⟨_,h,e.apply_symm_apply _⟩

theorem geo_real_double (B : Type*) [AddCommGroup B] [Module ℂ B] [Module ℝ B]
    [IsScalarTower ℝ ℂ B] : finrank ℝ B = 2 * finrank ℂ B := by
  rw [← finrank_mul_finrank ℝ ℂ B,Complex.finrank_real_complex]

section
variable [Finite I]

theorem geoLie_real_rank (D : PolarizedModel P) :
    finrank ℝ (geoLie D.toKummerPresentation) = 2 * ambientDim P := by
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,geoLie_rank D]

theorem geoPlane_rank (e : geoLie H ≃ₗ[ℝ] E) {x : A} (hx : x ∈ geoRegular P S) :
    finrank ℝ (geoPlane H e S x) = 2 * dimension P S := by
  rw [geoPlane,LinearEquiv.finrank_map_eq]
  let V := geoLiePlane H S x
  let g := (Submodule.restrictScalarsEquiv ℝ ℂ (geoLie H) V).restrictScalars ℝ
  refine g.finrank_eq.trans ?_
  rw [geo_real_double V,
    ← Submodule.finrank_map_subtype_eq (geoLie H) V,geoLiePlane_map H hx.1,
    geoTangent_regular H hx]

end
variable [Fintype I] (D : PolarizedModel P)

theorem geoPlane_sup (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (hs : IntegralProper P S) (ht : transverse P S)
    {T : Set A} (hT : T ⊆ S) (hd : S ⊆ @closure _ (zariski P) T) :
    (⨆ x : T, geoPlane D.toKummerPresentation e S x.val) = ⊤ := by
  have hl : (⨆ x : T, geoLiePlane D.toKummerPresentation S x.val) = ⊤ := by
    apply Submodule.map_injective_of_injective (geoLie D.toKummerPresentation).subtype_injective
    rw [Submodule.map_iSup,Submodule.map_top,Submodule.range_subtype]
    simp_rw [fun x : T => geoLiePlane_map D.toKummerPresentation (hT x.prop)]
    exact transverse_tangent_sup D hs ht hT hd
  unfold geoPlane
  rw [← Submodule.map_iSup,← Submodule.restrictScalars_iSup,hl,Submodule.restrictScalars_top]
  exact Submodule.map_eq_top_iff.mpr rfl

theorem geoPlane_avoids (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (hs : IntegralProper P S) (ht : transverse P S) {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    ∃ n : ℕ, ∃ f : MvPolynomial I ℂ, f.IsHomogeneous n ∧
      (∃ x ∈ S, eval (P x) f ≠ 0) ∧
      ∀ x ∈ S, eval (P x) f ≠ 0 → x ∈ geoRegular P S ∧
        ¬ geoPlane D.toKummerPresentation e S x ≤ W := by
  let _ := zariski P
  let T := {x | x ∈ S ∧ geoPlane D.toKummerPresentation e S x ≤ W}
  have hn : ¬ S ⊆ closure T := by
    intro h
    have hs' := geoPlane_sup D e hs ht (show T ⊆ S from fun _ hx => hx.1) h
    apply hW
    exact top_unique (hs' ▸ (show (⨆ x : T, geoPlane D.toKummerPresentation e S x.val) ≤ W
      from iSup_le fun x => x.prop.2))
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  have hd := geoRegularOpen_dense D.closed D.nonzero hs.integral hs.closed
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hd hx) _ (isClosed_closure (s := T)).isOpen_compl hx'
  let U := (closure T)ᶜ ∩ (closure (S \ geoRegular P S))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl
  obtain ⟨n,f,hf,hne,he⟩ := hU y ⟨hy,hy'.2⟩
  refine ⟨n,f,hf,⟨y,hy'.1,hne⟩,fun z hz hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := he z hh
  exact ⟨geoRegularOpen_subset P S ⟨hz,h₂⟩,fun hm => h₁ (subset_closure ⟨hz,hm⟩)⟩

end
end Bogomolov
