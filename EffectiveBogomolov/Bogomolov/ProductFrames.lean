import Bogomolov.ProductPatch

/-! The ordered product of two orthonormal tangent frames. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

def blockFrame (u v : κ → E) : κ ⊕ κ → planePair E :=
  Sum.elim (fun i => WithLp.toLp 2 (u i,0)) (fun i => WithLp.toLp 2 (0,v i))

theorem blockFrame_orthonormal {u v : κ → E} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) : Orthonormal ℝ (blockFrame u v) := by
  classical
  rw [orthonormal_iff_ite] at hu hv ⊢
  intro i j
  cases i <;> cases j <;> simp [blockFrame,WithLp.prod_inner_apply,hu,hv]

omit [InnerProductSpace ℝ E] in
theorem blockFrame_measurable [MeasurableSpace E] {T : E → κ → E}
    (ht : ∀ i, Measurable (fun z => T z i)) (i : κ ⊕ κ) :
    Measurable (fun z : planePair E => blockFrame (T z.ofLp.1) (T z.ofLp.2) i) := by
  have h := (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  have h' := (MeasurableEquiv.toLp 2 (E × E)).measurable
  cases i with
  | inl i => exact h'.comp (((ht i).comp h.fst).prodMk measurable_const)
  | inr i => exact h'.comp (measurable_const.prodMk ((ht i).comp h.snd))

theorem blockFrame_span {u v : κ → E} {U V : W →L[ℝ] E}
    (hu : Submodule.span ℝ (range u) = LinearMap.range U.toLinearMap)
    (hv : Submodule.span ℝ (range v) = LinearMap.range V.toLinearMap) :
    Submodule.span ℝ (range (blockFrame u v)) =
      LinearMap.range (pairLinear U V).toLinearMap := by
  let S := Submodule.span ℝ (range (blockFrame u v))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (hu ▸
        (show u i ∈ Submodule.span ℝ (range u) from Submodule.subset_span (mem_range_self i)) :
        u i ∈ LinearMap.range U.toLinearMap)
      refine ⟨WithLp.toLp 2 (x,0),?_⟩
      change U x = u i at hx
      simp [pairLinear_apply,hx,blockFrame]
    | inr i =>
      obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (hv ▸
        (show v i ∈ Submodule.span ℝ (range v) from Submodule.subset_span (mem_range_self i)) :
        v i ∈ LinearMap.range V.toLinearMap)
      refine ⟨WithLp.toLp 2 (0,x),?_⟩
      change V x = v i at hx
      simp [pairLinear_apply,hx,blockFrame]
  · let L := (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap
    have h₁ : LinearMap.range U.toLinearMap ≤ S.comap (L.comp (LinearMap.inl ℝ E E)) := by
      rw [← hu]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (mem_range_self (f := blockFrame u v) (Sum.inl i))
    have h₂ : LinearMap.range V.toLinearMap ≤ S.comap (L.comp (LinearMap.inr ℝ E E)) := by
      rw [← hv]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (mem_range_self (f := blockFrame u v) (Sum.inr i))
    rintro _ ⟨x,rfl⟩
    have a : L (U x.ofLp.1,0) ∈ S := h₁ (LinearMap.mem_range_self _ _)
    have b : L (0,V x.ofLp.2) ∈ S := h₂ (LinearMap.mem_range_self _ _)
    have h := S.add_mem a b
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add] at h
    exact h

end
end Bogomolov
