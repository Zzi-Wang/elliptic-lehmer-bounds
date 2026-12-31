import Bogomolov.MetricJointOperator
import Bogomolov.MetricJointPresentation
import Bogomolov.ProductChange
import Bogomolov.ArithExtensionProduct

/-! Joint presentations of section families over the ground field
and their relative quadratic forms at an archimedean place. -/
open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A B F E : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] [AddCommGroup B] {P : A → I → F} {R : B → I → ℂ}
    (H : PolarizedModel P) (G : PolarizedModel R)
    (f : A →+ B)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E)

def SurfaceRows (k : ℕ) (M : SectionFamily (A × A) F) (D C : Module.End ℝ E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u : ι → (A × A) →+ A) (v : ι → (B × B) →+ B)
    (U : ι → planePair E →ₗ[ℝ] E),
    sectionFamily (metricJoint P u) (metricJoint_nonzero u H.nonzero) = M ∧
    (∀ i (x : A × A), v i (f x.1,f x.2) = f (u i x)) ∧
    (∀ i, ∃ d, RegularSeries (segreSquare R) (R ∘ v i) d) ∧
    (∃ i j, i ≠ j ∧ v i = AddMonoidHom.fst B B ∧ v j = AddMonoidHom.snd B B) ∧
    (∀ i z, geoUniform G e (U i z) = v i (geoUniform G.squareModel (squareAxes G e) z)) ∧
    ∀ x y z w, (∑ i, ⟪U i (WithLp.toLp 2 (x,y)),U i (WithLp.toLp 2 (z,w))⟫) =
      graphScale k * (⟪x,D z⟫ + ⟪y,D w⟫ + ⟪x,C w⟫ + ⟪y,C z⟫)

variable {H G f e} {M N : SectionFamily (A × A) F} {D C D' C' : Module.End ℝ E} {k : ℕ}

omit [FiniteDimensional ℝ E] in
theorem SurfaceRows.add (ha : SurfaceRows H G f e k M D C)
    (hb : SurfaceRows H G f e k N D' C') :
    SurfaceRows H G f e k (M+N) (D+D') (C+C') := by
  obtain ⟨ι,a,a',u,v,U,rfl,hf,hr,⟨i,j,hij,h₁,h₂⟩,hu,hh⟩ := ha
  obtain ⟨κ,b,b',s,t,V,rfl,hg,hs,_,hv,he⟩ := hb
  refine ⟨ι ⊕ κ,inferInstance,inferInstance,Sum.elim u s,Sum.elim v t,Sum.elim U V,
    ?_,?_,?_,⟨.inl i,.inl j,by simp [hij],h₁,h₂⟩,?_,?_⟩
  · simp only [metricJoint_sections H,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  · exact Sum.rec hf hg
  · exact Sum.rec hr hs
  · exact Sum.rec hu hv
  · intro x y z w
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,LinearMap.add_apply,inner_add_right,hh,he]
    ring

end
end Bogomolov
