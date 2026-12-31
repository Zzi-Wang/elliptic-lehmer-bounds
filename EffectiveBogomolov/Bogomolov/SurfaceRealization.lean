import Bogomolov.SurfaceMaps

/-! Geometric realization of a joint presentation in the chosen
archimedean fibre, preserving all square degrees. -/

open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace Pointwise
namespace Bogomolov
noncomputable section

variable {I A E F Y : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie (B.kummer H.toKummerPresentation) ≃ₗ[ℝ] E)

variable {ι : Type*} [Fintype ι] {τ : F →+* ℂ}
    (φ : A →+ B.points H.toKummerPresentation)
    (hφ : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ B.coords H.toKummerPresentation (φ x) = c • (τ ∘ P x))

include hφ in
omit [DecidableEq I] in
theorem surfaceRows_coords (u : ι → (A × A) →+ A)
    (v : ι → B.points H.toKummerPresentation × B.points H.toKummerPresentation →+
      B.points H.toKummerPresentation)
    (hf : ∀ i (x : A × A), v i (Prod.map φ φ x) =
        φ (u i x))
    (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧ metricJoint (B.coords H.toKummerPresentation) v
        (Prod.map φ φ x) = c • (τ ∘ metricJoint P u x) := by
  choose c hc h using fun i => hφ (u i x)
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),?_⟩
  funext w
  rw [Pi.smul_apply,Function.comp_apply,metricJoint,metricJoint,map_prod,smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hf,h]
  rfl

variable {m k : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents (B.coords H.toKummerPresentation))
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi (B.polarized H) Q x y)
    {M : SectionFamily (A × A) F} {D C : Module.End ℝ E}

include hQ he hφ in
theorem SurfaceRows.realizeOver
    (h : SurfaceRows H (B.polarized H) φ e k M D C) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (p : MetricPresentation (B.polarized H).squareModel (ι → I)
        (archEuclidean (segreSquare (B.coords H.toKummerPresentation)))),
      (∀ S : Set A, projectiveDegree p.coords
        (arithFiber (B.coords H.toKummerPresentation) φ S ×ˢ arithFiber (B.coords H.toKummerPresentation) φ S) =
          M.degree (S ×ˢ S)) ∧
      PairMetric (p.change (squareAxes (B.polarized H) e)) (graphScale k • D) (graphScale k • C) := by
  obtain ⟨κ,_,_,u,v,U,rfl,hf,hr,⟨i,j,hij,h₁,h₂⟩,hu,hh⟩ := h
  let G := B.polarized H
  obtain ⟨p,hp,_,hi⟩ := metricJoint_presentation G G.squareModel (squareAxes G e)
    e v Q hQ he U hu hr (metricJoint_rows _ _ hij h₁ h₂)
  refine ⟨κ,inferInstance,inferInstance,p,fun S => ?_,?_⟩
  · rw [sectionFamily_degree]
    have ha : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ p.coords (Prod.map φ φ x) = c • (τ ∘ metricJoint P u x) := by
      rw [hp]
      exact surfaceRows_coords B H φ hφ u v hf
    have h' := arithFiber_secondary_hilbert p.regular.choose_spec.continuous ha (S ×ˢ S)
    rw [arithFiber,arith_pair_image,arith_segre_closure (B.coords_ne _)] at h'
    exact congrArg degreeOf h'
  · intro x y z w
    rw [hi,hh]
    simp only [LinearMap.smul_apply,real_inner_smul_right,mul_add]

include hQ he in
theorem SurfaceRows.realize
    (h : SurfaceRows H (B.polarized H) (B.embed H.toKummerPresentation) e k M D C) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (p : MetricPresentation (B.polarized H).squareModel (ι → I)
        (archEuclidean (segreSquare (B.coords H.toKummerPresentation)))),
      (∀ S : Set A, projectiveDegree p.coords
        (B.subvar H.toKummerPresentation S ×ˢ B.subvar H.toKummerPresentation S) =
          M.degree (S ×ˢ S)) ∧
      PairMetric (p.change (squareAxes (B.polarized H) e)) (graphScale k • D) (graphScale k • C) := by
  exact SurfaceRows.realizeOver B H e _ (B.coords_embed H.toKummerPresentation) Q hQ he h

omit [FiniteDimensional ℝ E] in
theorem arithSurfaceGram_scale (Q D C : Module.End ℝ E) (s : ℝ) :
    arithSurfaceGram Q (s • D) (s • C) = s^2 * arithSurfaceGram Q D C := by
  simp only [arithSurfaceGram,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
  ring

end
end Bogomolov
