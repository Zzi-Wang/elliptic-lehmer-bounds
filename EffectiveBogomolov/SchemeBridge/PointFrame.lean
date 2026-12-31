import SchemeBridge.BiFiber

/-! Detection of a section by its values on closed points. -/
open CategoryTheory AlgebraicGeometry Faltings TopologicalSpace
open Stacks.ProjectiveFromSections (resT resO nvOpen eq_of_smul_eq_smul div_smul)
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {Y : Scheme.{u}}

theorem pointEval_detect [IsAlgClosed K] [IsReduced Y]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] {U : Y.Opens} (s : Γ(Y,U))
    (h : ∀ (t : Spec (.of K) ⟶ Y), t ≫ f = 𝟙 _ → ∀ ht : ⊤ ≤ t ⁻¹ᵁ U, pointEval t U ht s = 0) :
    s = 0 := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hd : Dense (closedPoints Y) := dense_iff_closure_eq.mpr closure_closedPoints
  apply (basicOpen_eq_bot_iff s).mp
  rw [← Opens.not_nonempty_iff_eq_bot]
  intro hn
  obtain ⟨x,hx,hc⟩ := dense_iff_inter_open.mp hd _ (Y.basicOpen s).isOpen hn
  let t := pointOfClosedPoint f x hc
  have ht : ⊤ ≤ t ⁻¹ᵁ U := by
    intro a _
    change t a ∈ U
    rw [show t a = x from pointOfClosedPoint_apply _ _ _ _]
    exact Y.basicOpen_le s hx
  have hz : t.appLE U ⊤ ht s = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective
    rw [map_zero]
    exact h t (pointOfClosedPoint_comp _ _ _) ht
  have ho := Scheme.basicOpen_appLE t ⊤ U ht s
  rw [hz,Scheme.basicOpen_zero,top_inf_eq] at ho
  have hm : IsLocalRing.closedPoint K ∈ t ⁻¹ᵁ Y.basicOpen s := by
    change t (IsLocalRing.closedPoint K) ∈ Y.basicOpen s
    rw [show t (IsLocalRing.closedPoint K) = x from pointOfClosedPoint_apply _ _ _ _]
    exact hx
  rw [← ho] at hm
  exact hm

variable {M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y M]

structure PointFrame (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M] (t : Spec (.of K) ⟶ Y) where
  U : Y.Opens
  mem : ⊤ ≤ t ⁻¹ᵁ U
  basis : Γ(M,⊤)
  trivializes : U ≤ nvOpen M basis

variable {t : Spec (.of K) ⟶ Y} (E : PointFrame M t)

def PointFrame.coeff (s : Γ(M,⊤)) : Γ(Y,E.U) :=
  Stacks.ProjectiveFromSections.div E.basis E.trivializes (resT E.U s)

theorem PointFrame.eq_smul (s : Γ(M,⊤)) :
    resT E.U s = E.coeff s • resT E.U E.basis :=
  (div_smul E.basis E.trivializes _).symm

def PointFrame.value (s : Γ(M,⊤)) : K := pointEval t E.U E.mem (E.coeff s)

theorem PointFrame.value_of_smul {s : Γ(M,⊤)} {a : Γ(Y,E.U)}
    (h : resT E.U s = a • resT E.U E.basis) :
    E.value s = pointEval t E.U E.mem a :=
  congrArg (pointEval t E.U E.mem) (eq_of_smul_eq_smul E.basis E.trivializes
    ((E.eq_smul s).symm.trans h))

theorem PointFrame.change (D : PointFrame M t) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : Γ(M,⊤), D.value s = c * E.value s := by
  obtain ⟨c,hc,he⟩ := transport_chart_scalars (Iso.refl M) (U := E.U) (s := E.basis)
    E.trivializes D.trivializes t E.mem D.mem
  exact ⟨c,hc,fun s => he _ _ _ _ (E.eq_smul s) (D.eq_smul s) rfl⟩


abbrev RationalPoint (f : Y ⟶ Spec (.of K)) :=
  {p : Spec (.of K) ⟶ Y // p ≫ f = 𝟙 _}

theorem PointFrame.detect [IsAlgClosed K] [IsIntegral Y]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] (p : RationalPoint f)
    (D : ∀ q : RationalPoint f, PointFrame M q.val)
    (s : Γ(M,⊤)) (h : ∀ q : RationalPoint f, (D q).value s = 0) : s = 0 := by
  let B := D p
  have hcoeff : B.coeff s = 0 := by
    apply pointEval_detect f
    intro t ht hw
    let B' : PointFrame M t := ⟨B.U,hw,B.basis,B.trivializes⟩
    obtain ⟨c,_,he⟩ := (D ⟨t,ht⟩).change B'
    exact (he s).trans (by rw [h,mul_zero])
  have hn : (B.U : Set Y).Nonempty :=
    ⟨p.val (IsLocalRing.closedPoint K),B.mem (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)⟩
  refine Faltings.eq_zero_of_res_eq_zero M hn s ((B.eq_smul _).trans ?_)
  rw [hcoeff,zero_smul]

end SchemeBridge
end

