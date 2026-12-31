import Bogomolov.ArithActionPoint

/-! The point map to a fixed geometric fibre is additive and
intertwines every endomorphism. Only the graphs of integral
generators are used to define the field of coefficients. -/
namespace Bogomolov
open Set NumberField MvPolynomial
noncomputable section
variable {A I F Y : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {σ τ : F →+* ℂ} {l : Ultrafilter Y}
    (h : ActionField H K) (B : GeoExtension σ l)
    (he : τ.comp K.val.toRingHom = σ.comp K.val.toRingHom)

def ActionField.fiberPoint (x : A) : B.points H.toKummerPresentation :=
  (h.representative he B x).choose

theorem ActionField.fiberPoint_coords (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x = c • B.coords H.toKummerPresentation (h.fiberPoint B he x) :=
  (h.representative he B x).choose_spec

def ActionField.fiberMap : A →+ B.points H.toKummerPresentation :=
  AddMonoidHom.mk' (h.fiberPoint B he) (arith_reparam_add H (B.polarized H)
    (h.fiberPoint B he) (h.fiberPoint_coords B he) (h.law_map he))

theorem ActionField.fiberMap_coords (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x = c • B.coords H.toKummerPresentation (h.fiberMap B he x) :=
  h.fiberPoint_coords B he x

theorem ActionField.fiberMap_scale (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ B.coords H.toKummerPresentation (h.fiberMap B he x) = c • (τ ∘ P x) := by
  obtain ⟨c,hc,he'⟩ := h.fiberMap_coords B he x
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [he',inv_smul_smul₀ hc]⟩

theorem ActionField.fiberMap_generator (u : geoEndRing H) (hu : u ∈ generatingEnds H) (x : A) :
    B.extendEnd H.toKummerPresentation (geoAlgEnd H u) (h.fiberMap B he x) =
      h.fiberMap B he (u.val x) := by
  let v := geoAlgEnd H u
  let a : v.toAddMonoidHom.graph := ⟨(x,u.val x),
    AddMonoidHom.mem_graph.mpr (congrArg (fun f : A →+ A => f x) (geoAlgEnd_eq H u))⟩
  have hn : metricEndGraph v a ≠ 0 := geo_segre_nonzero H.nonzero _
  have hx := (h.ends u hu).solution he (x := a) hn
  have hm : MetricEndSolution v σ (τ ∘ P x) (τ ∘ P (u.val x)) := by
    refine ⟨h.group.solution he (H.nonzero x),h.group.solution he (H.nonzero (u.val x)),?_⟩
    rw [← boxCoords_map]
    exact hx
  obtain ⟨c,hc,h₁⟩ := h.fiberMap_coords B he x
  obtain ⟨d,hd,h₂⟩ := h.fiberMap_coords B he (u.val x)
  exact Subtype.ext (hm.over H.toKummerPresentation B hc hd h₁ h₂)

theorem GeoExtension.end_eval_formula (H : PolarizedModel P) (u : geoEndRing H)
    (z : geoLie (B.polarized H).toKummerPresentation) :
    geoExp (B.polarized H) (B.archEnd H u z) =
      B.extendEnd H.toKummerPresentation (geoAlgEnd H u) (geoExp (B.polarized H) z) := by
  rw [B.archEnd_apply,geoRepEnd_spec]
  rfl

theorem ActionField.fiberMap_intertwines (u : geoEndRing H) (x : A) :
    B.extendEnd H.toKummerPresentation (geoAlgEnd H u) (h.fiberMap B he x) =
      h.fiberMap B he (u.val x) := by
  obtain ⟨z,hz⟩ := geoExp_surjective (B.polarized H) (h.fiberMap B he x)
  let a : geoEndRing H →+ A := {
    toFun u := u.val x
    map_zero' := rfl
    map_add' _ _ := rfl }
  let b : geoEndRing H →+ B.points H.toKummerPresentation := {
    toFun u := geoExp (B.polarized H) (B.archEnd H u z)
    map_zero' := by rw [map_zero,LinearMap.zero_apply,map_zero]
    map_add' i j := by rw [map_add,LinearMap.add_apply,map_add] }
  have h₀ (v : geoEndRing H) : b v =
      B.extendEnd H.toKummerPresentation (geoAlgEnd H v) (h.fiberMap B he x) := by
    change geoExp (B.polarized H) (B.archEnd H v z) = _
    rw [B.end_eval_formula,hz]
  rw [← h₀]
  change b u = h.fiberMap B he (a u)
  have hu : u ∈ Submodule.span ℤ (generatingEnds H : Set (geoEndRing H)) := by
    rw [generatingEnds,(endRing_generators H).choose_spec];exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem y hy => exact (h₀ y).trans (h.fiberMap_generator B he y hy x)
  | zero => rw [map_zero,map_zero,map_zero]
  | add y z _ _ hy hz => rw [map_add,map_add,map_add,hy,hz]
  | smul n y _ hy => rw [map_zsmul,map_zsmul,map_zsmul,hy]

end
end Bogomolov
