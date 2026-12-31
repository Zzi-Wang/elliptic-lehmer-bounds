import Bogomolov.MetricLineTarget

/-! Adjacent tests on one actual complex fibre. Both coordinate
systems use the same test. Its curvature admissibility is controlled
by a single ambient Hessian bound. -/

open Set Module MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {U : Module.End ℝ E} {T : WithLp 2 (E × E) → ℝ} {k N i : ℕ}
    {σ : Bool} {W : SquareWeights} {C B t a : ℝ}
    {S : Set (A × A)} (hs : IntegralProper (segreSquare P) S)
    (hd : dimension (segreSquare P) S = 1)
    (hT : ContDiff ℝ 2 T) (hp : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ x, T (g+x) = T x)
    (hC : MetricSecondBound T C) (hB : ∀ x, |T x| ≤ B)
    (ht : |t| * C ≤ Real.pi * (graphScale k * (2*(N:ℝ))))

include hs hd hT hC ht in
theorem metricNode_admissible {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (D : MetricPresentation H.squareModel J V)
    (hD : ∀ z, ‖D.change (squareAxes H e) z‖^2 = graphScale k * metricNodeEnergy U σ W N i z) :
    ∀ᵐ x ∂metricCellMeasure D.model D.axes S, 0 ≤
      metricCurveCurvature D.model D.axes S (T ∘ (D.change (squareAxes H e)).symm) t x := by
  apply D.admissible (squareAxes H e) hs hd hT hC _ ht
  intro z
  rw [hD,mul_assoc]
  exact mul_le_mul_of_nonneg_left (metricNodeEnergy_lower U σ W N i z) (graphScale_pos k).le

variable {Y F : Type*} [Field F] [AddCommGroup Y] {R : Y → I → F}
    [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)
    (u : GeoAlgebraicEnd P)
    (hU : ∀ z, geoUniform H e (U z) = u.toAddMonoidHom (geoUniform H e z))
    (τ : F →+* ℂ) (f : Y →+ A) (v : Y →+ Y)
    (hf : ∀ x, u.toAddMonoidHom (f x) = f (v x))
    (hR : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ P (f x) = c • (τ ∘ R x))
    (X : Set (Y × Y)) (hS : S = @closure _ (zariski (segreSquare P))
      (range (metricPairExtension f X)))

include hs hd hT hp hC hB ht hQ he hU hf hR hS in
theorem metricNode_pair (hn : 0 < N) (hi : i+2 ≤ 2*N) (ha : metricNodeError Q W N ≤ a) :
    ∃ D : MetricCurvePlace
        (arith_slice (metricJoint R (metricNodeMap k v σ W N (i+2))) X) τ
        (A × A) (archEuclidean (segreSquare P)),
      ∃ D' : MetricCurvePlace
        (arith_slice (metricJoint R (metricNodeMap k v σ W N i)) X) τ
        (A × A) (archEuclidean (segreSquare P)),
      D.Pairs D' ∧ D.error a ∧ D'.error a ∧ D.nonneg t ∧ D'.nonneg (-t) ∧
      (∀ x, |D.test x| ≤ B) ∧ (∀ x, |D'.test x| ≤ B) ∧
      D.variation t + D'.variation (-t) = metricLineTarget H e S U σ W k T t := by
  have h₀ : GeoHermitian H.toKummerPresentation e := by
    intro z
    rw [← canonicalRotation_apply H Q e he,LinearIsometryEquiv.norm_map]
  obtain ⟨D,h,hg,hb⟩ := metricNode_extension H e Q hQ he u hU τ f v hf hR k σ W hn hi X
  obtain ⟨D',h',hg',hb'⟩ := metricNode_extension H e Q hQ he u hU τ f v hf hR k σ W hn
    (show i ≤ 2*N by omega) X
  let b := squareAxes H e
  refine ⟨D.place b hs hd hS h hT hp,D'.place b hs hd hS h' hT hp,?_,
    fun y _ => (hg y).trans ha,fun y _ => (hg' y).trans ha,?_,?_,
    fun _ => hB _,fun _ => hB _,?_⟩
  · exact D.paired b hs hd hS h hT hp D' h'
  · exact metricNode_admissible H e hs hd hT hC ht D hb
  · exact metricNode_admissible H e hs hd hT hC (t := -t) (by rw [abs_neg]; exact ht) D' hb'
  · exact metricNode_variation e h₀ D D' hi hb hb' hs hd hT hp t

end
end Bogomolov
