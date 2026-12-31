import Bogomolov.ProductLevi

/-! Compatibility of the product frame with any representative of
the chosen quartic lift, independently of its rigidification. -/
open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {m n : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)

include hQ in
theorem canonicalLevi_adjust {c : ℂ} (hc : c ≠ 0)
    (x y : geoLie H.toKummerPresentation) :
    canonicalLevi H (Q.adjust c) x y = canonicalLevi H Q x y := by
  let f := Q.green complexValue ∘ metricOriginFrame H
  have hs := metricOriginFrame_spec H
  have hf : ContDiffAt ℝ 2 f 0 := (hs.green_smooth H Q hQ hs).of_le (by simp)
  have h := metricLevi_affine hf hf
    (h := (Q.adjust c).green complexValue ∘ metricOriginFrame H)
    (a := 1) (b := 0) (c := Real.log (complexValue c)/3)
    (hs.near.mono fun z hz => by
      rw [one_mul,zero_mul,add_zero]
      exact Q.adjust_green hc complexValue (hz.valid Q hQ)) x y
  rw [one_mul,zero_mul,add_zero] at h
  exact h

include hQ in
theorem squareAxes_metric (Z : QuarticLift (I × I) ℂ n) (hZ : Z.rigid (segreSquare P))
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y) (x y) :
    ⟪squareAxes H e x,squareAxes H e y⟫ = canonicalLevi H.squareModel Z x y := by
  obtain ⟨c,hc,hR⟩ := Q.rigid_adjust hQ
  exact squareAxes_inner H e (Q.adjust c) Z hR hZ
    (fun u v => (he u v).trans (canonicalLevi_adjust H Q hQ hc u v).symm) x y

end
end Bogomolov
