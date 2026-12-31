import Bogomolov.MetricProductGreen
import Bogomolov.MetricPullback

/-! The local parallelogram identity on the full product. The
normalization at (0,0) removes the scalar ambiguity of the
addition-difference map. Its pullback metric equals the square of the
exterior product metric. -/

open MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J K L A B : Type*} [Field K] [Field L] {m d : ℕ}
    {P : A → I → K} {T : B → J → K}

theorem metricCone_unbox {z : I × J → K} (hz : z ∈ metricCone (segreProduct P T)) :
    ∃ x ∈ metricCone P, ∃ y ∈ metricCone T, z = boxCoords x y := by
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hz.1
  change z (i,j) ≠ 0 at hij
  have hx : (fun a => z (a,j)) ∈ metricCone P := by
    refine ⟨Function.ne_iff.mpr ⟨i,hij⟩,?_⟩
    rintro f ⟨⟨e,he⟩,hf⟩
    have h := hz.2 (rename (fun a => (a,j)) f)
      ⟨⟨e,he.rename_isHomogeneous⟩,by
        rintro ⟨a,b⟩
        rw [eval_rename]
        change eval (fun k => P a k * T b j) f = 0
        rw [show (fun k => P a k * T b j) = T b j • P a from funext fun _ => mul_comm ..,
          he.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h
    exact h
  have hy : (fun b => z (i,b)) ∈ metricCone T := by
    refine ⟨Function.ne_iff.mpr ⟨j,hij⟩,?_⟩
    rintro f ⟨⟨e,he⟩,hf⟩
    have h := hz.2 (rename (fun b => (i,b)) f)
      ⟨⟨e,he.rename_isHomogeneous⟩,by
        rintro ⟨a,b⟩
        rw [eval_rename]
        change eval (P a i • T b) f = 0
        rw [he.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h
    exact h
  refine ⟨_,hx,_,metricCone_scale hy (inv_ne_zero hij),?_⟩
  funext ⟨k,l⟩
  have h := hz.2 (X (k,l) * X (i,j) - X (k,j) * X (i,l))
    ⟨⟨1+1, ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
      ((isHomogeneous_X K _).mul (isHomogeneous_X K _))⟩,by
        rintro ⟨a,b⟩
        simp only [segreProduct,boxCoords,map_sub,map_mul,eval_X]
        ring⟩
  simp only [map_sub,map_mul,eval_X,sub_eq_zero] at h
  change z (k,l) = z (k,j) * ((z (i,j))⁻¹ * z (i,l))
  field_simp
  linear_combination h

variable [AddCommGroup A]

def metricSumDiff (A : Type*) [AddCommGroup A] : A × A →+ A × A where
  toFun x := (x.1+x.2,x.1-x.2)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> abel

def KummerPresentation.rigidAddition (H : KummerPresentation P) :
    RigidHom (segreSquare P) (segreSquare P) (metricSumDiff A) 2 := by
  let h := metric_normalize_forms (P := segreSquare P) (T := segreSquare P)
    (u := metricSumDiff A) (map_zero _) H.forms H.quadratic (fun x => H.image x.1 x.2)
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

variable [Fintype I] [IsAlgClosed K] (H : PolarizedModel P)
    (Q : QuarticLift I K m) (hQ : Q.rigid P) (σ : K →+* L) (w : AbsoluteValue L ℝ)
    {x y : I → L}

include hQ

theorem PolarizedModel.sumDiff_metric {n : ℕ} (D : QuarticLift (I × I) K n)
    (hD : D.rigid (segreSquare P)) (hx : x ∈ metricCone (fun a => σ ∘ P a))
    (hy : y ∈ metricCone (fun a => σ ∘ P a)) :
    (D.map σ).green w ((H.rigidAddition.map σ).act (boxCoords x y)) =
      2 * ((Q.map σ).green w x + (Q.map σ).green w y) := by
  have h : boxCoords x y ∈ metricCone (fun a => σ ∘ segreSquare P a) := by
    change boxCoords x y ∈ metricCone (fun a : A × A => σ ∘ boxCoords (P a.1) (P a.2))
    simp only [boxCoords_map]
    exact metricCone_box (P := fun a => σ ∘ P a) (R := fun a => σ ∘ P a) hx hy
  rw [H.rigidAddition.green_pullback H.squareModel D D hD hD σ w h,
    rigid_product_green (P := P) (T := P) Q Q D hQ hQ hD H H σ w hx hy]
  norm_num

theorem PolarizedModel.metric_parallelogram (hx : x ∈ metricCone (fun a => σ ∘ P a))
    (hy : y ∈ metricCone (fun a => σ ∘ P a)) :
    ∃ a ∈ metricCone (fun z => σ ∘ P z), ∃ b ∈ metricCone (fun z => σ ∘ P z),
      (H.rigidAddition.map σ).act (boxCoords x y) = boxCoords a b ∧
      (Q.map σ).green w a + (Q.map σ).green w b =
        2 * ((Q.map σ).green w x + (Q.map σ).green w y) ∧
      (Q.map σ).weight w a * (Q.map σ).weight w b =
        ((Q.map σ).weight w x * (Q.map σ).weight w y)^2 := by
  obtain ⟨n,D,hD⟩ := H.squareModel.rigid_lift
  have he : (fun a => σ ∘ segreSquare P a) =
      segreProduct (fun z => σ ∘ P z) (fun z => σ ∘ P z) :=
    funext fun a => boxCoords_map σ (P a.1) (P a.2)
  have h : boxCoords x y ∈ metricCone (fun a => σ ∘ segreSquare P a) := by
    rw [he]
    exact metricCone_box hx hy
  have hv := H.rigidAddition.act_cone_extension H.squareModel σ hD.1.1 h
  change (H.rigidAddition.map σ).act (boxCoords x y) ∈
    metricCone (fun a => σ ∘ segreSquare P a) at hv
  have hv' := (congrArg (fun g => (H.rigidAddition.map σ).act (boxCoords x y) ∈
    metricCone g) he).mp hv
  obtain ⟨a,ha,b,hb,hab⟩ := metricCone_unbox hv'
  have hg := H.sumDiff_metric Q hQ σ w D hD hx hy
  rw [hab,rigid_product_green (P := P) (T := P) Q Q D hQ hQ hD H H σ w ha hb] at hg
  refine ⟨a,ha,b,hb,hab,hg,?_⟩
  unfold QuarticLift.weight
  rw [← Real.exp_add,← Real.exp_add,← neg_add,← neg_add,hg,← mul_neg,
    ← Real.exp_natCast_mul]
  norm_num


include H in
theorem PolarizedModel.green_square {n : ℕ} (D : QuarticLift (I × I) K n)
    (hD : D.rigid (segreSquare P)) (v : AbsoluteValue K ℝ) (a b : A) :
    D.green v (segre P a b) = Q.green v (P a) + Q.green v (P b) := by
  let ι := RingHom.id K
  have ha := metricCone_mk (Q.represents_map hQ.1 ι).1 a
  have hb := metricCone_mk (Q.represents_map hQ.1 ι).1 b
  have h := rigid_product_green (P := P) (T := P) Q Q D hQ hQ hD H H ι v ha hb
  exact h

theorem PolarizedModel.local_parallelogram (a b : A) :
    ∃ c : K, c ≠ 0 ∧ H.rigidAddition.act (segre P a b) =
      c • segre P (a+b) (a-b) ∧ ∀ v : AbsoluteValue K ℝ,
      Real.log (v c) + (Q.green v (P (a+b)) + Q.green v (P (a-b))) =
        2 * (Q.green v (P a) + Q.green v (P b)) := by
  obtain ⟨n,D,hD⟩ := H.squareModel.rigid_lift
  obtain ⟨c,hc,he⟩ := H.rigidAddition.image (a,b)
  change H.rigidAddition.act (segre P a b) = c • segre P (a+b) (a-b) at he
  refine ⟨c,hc,he,fun v => ?_⟩
  have hg := H.rigidAddition.green_point H.squareModel D D hD hD v (a,b)
  change D.green v (H.rigidAddition.act (segre P a b)) =
    (↑(2:ℕ):ℝ) * D.green v (segre P a b) at hg
  have hv : D.valid (segre P (a+b) (a-b)) :=
    D.valid_of_represents hD.1 (a+b,a-b)
  rw [he,D.green_scale v hv hc,H.green_square Q hQ D hD,H.green_square Q hQ D hD,
    Nat.cast_ofNat] at hg
  exact hg

end
end Bogomolov
