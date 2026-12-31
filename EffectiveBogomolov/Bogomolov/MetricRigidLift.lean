import Bogomolov.MetricRigidity
import Bogomolov.MetricCone
import Bogomolov.GeometricIndex

/-! Rigidification at the specified nonzero vector over the identity.
Both the quartic lift on the cone and its Green function are independent
of polynomial choices and of the degree of the certificate. -/

open MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J K L A B : Type*} [Field K] [Field L] {m n d : ℕ}
    {P : A → I → K} {T : B → J → K}

theorem metric_normalize_forms [Zero A] [Zero B] {u : A → B} (hu : u 0 = 0)
    (f : J → MvPolynomial I K) (hf : ∀ j, (f j).IsHomogeneous d)
    (he : ∀ x, ∃ c : K, c ≠ 0 ∧ (fun j => eval (P x) (f j)) = c • T (u x)) :
    ∃ g : J → MvPolynomial I K, (∀ j, (g j).IsHomogeneous d) ∧
      (∀ x, ∃ c : K, c ≠ 0 ∧ (fun j => eval (P x) (g j)) = c • T (u x)) ∧
      (fun j => eval (P 0) (g j)) = T 0 := by
  obtain ⟨c,hc,h₀⟩ := he 0
  let g := fun j => C c⁻¹ * f j
  have h (x : A) : (fun j => eval (P x) (g j)) = c⁻¹ • (fun j => eval (P x) (f j)) := by
    ext; simp [g]
  refine ⟨g,fun j => (hf j).C_mul _,fun x => ?_,by rw [h,h₀,hu,inv_smul_smul₀ hc]⟩
  obtain ⟨a,ha,hx⟩ := he x
  exact ⟨_,mul_ne_zero (inv_ne_zero hc) ha,by rw [h,hx,smul_smul]⟩

variable [Fintype I] [AddCommGroup A]

def QuarticLift.rigid (Q : QuarticLift I K m) (P : A → I → K) : Prop :=
  Q.represents P ∧ Q.step (P 0) = P 0

theorem QuarticLift.rigid_map (Q : QuarticLift I K m) (h : Q.rigid P) (σ : K →+* L) :
    (Q.map σ).rigid (fun a => σ ∘ P a) :=
  ⟨Q.represents_map h.1 σ,by rw [Q.step_map,h.2]⟩

theorem QuarticLift.green_origin (Q : QuarticLift I K m) (h : Q.rigid P)
    (v : AbsoluteValue K ℝ) : Q.green v (P 0) = 0 := by
  have e := Q.green_step v (Q.valid_of_represents h.1 0)
  rw [h.2] at e
  linarith

theorem QuarticLift.green_congr (Q : QuarticLift I K m) (R : QuarticLift I K n)
    (h : Q.represents P) (he : ∀ x ∈ metricCone P, Q.step x = R.step x)
    (v : AbsoluteValue K ℝ) {x : I → K} (hx : x ∈ metricCone P) :
    Q.green v x = R.green v x := by
  have hi (k : ℕ) : Q.step^[k] x = R.step^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        he _ (Q.iterate_cone h hx k),ih]
  unfold QuarticLift.green QuarticLift.stage
  simp only [hi]

variable [IsAlgClosed K]

theorem rigid_lift_of_forms (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (p : I → MvPolynomial I K) (hp : ∀ i, (p i).IsHomogeneous 4)
    (he : ∀ x, ∃ c : K, c ≠ 0 ∧ (fun i => eval (P x) (p i)) = c • P (2 • x))
    (h₀ : (fun i => eval (P 0) (p i)) = P 0) :
    ∃ m, ∃ Q : QuarticLift I K m, Q.rigid P ∧
      ∀ x, Q.step x = (fun i => eval x (p i)) := by
  obtain ⟨m,q,hq,hc'⟩ := homogeneous_certificate hc p hp (by
    intro x
    obtain ⟨c,hc,h⟩ := he x
    rw [h]
    exact smul_ne_zero hc (hn _))
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  obtain ⟨b,hb⟩ := homogeneousEval_of_poly q hq
  let Q : QuarticLift I K m := ⟨a,b⟩
  have hQ (x) : Q.step x = (fun i => eval x (p i)) := funext (ha x)
  refine ⟨m,Q,⟨⟨hn,fun x i => ?_,fun x => ?_⟩,(hQ _).trans h₀⟩,hQ⟩
  · simpa only [Q,QuarticLift.step,ha,hb] using hc' x i
  · rw [hQ]
    exact he x

theorem KummerPresentation.rigid_lift (H : KummerPresentation P) :
    ∃ m, ∃ Q : QuarticLift I K m, Q.rigid P := by
  obtain ⟨p,hp,he⟩ := H.quartic
  obtain ⟨g,hg,he',h₀⟩ := metric_normalize_forms
    (P := P) (T := P) (u := fun x => 2 • x) (by simp) p hp he
  obtain ⟨m,Q,hQ,_⟩ := rigid_lift_of_forms H.closed H.nonzero g hg he' h₀
  exact ⟨m,Q,hQ⟩

theorem PolarizedModel.rigid_step (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift I K n)
    (hQ : Q.rigid P) (hR : R.rigid P) (a : A) :
    Q.step (P a) = R.step (P a) := by
  have hn (x : A) : (fun i => eval (P x) (R.forms i)) ≠ 0 := by
    rw [R.eval_forms]
    exact (R.valid_step (R.valid_of_represents hR.1 x)).1
  have he (x : A) : ∃ c : K, (fun i => eval (P x) (Q.forms i)) =
      c • (fun i => eval (P x) (R.forms i)) := by
    obtain ⟨c,_,hc⟩ := hQ.1.2.2 x
    obtain ⟨e,he,he'⟩ := hR.1.2.2 x
    exact ⟨c*e⁻¹,by rw [Q.eval_forms,R.eval_forms,hc,he',mul_smul,inv_smul_smul₀ he]⟩
  have h₀ : (fun i => eval (P 0) (Q.forms i)) = (fun i => eval (P 0) (R.forms i)) := by
    rw [Q.eval_forms,R.eval_forms,hQ.2,hR.2]
  rw [← Q.eval_forms,← R.eval_forms]
  exact funext (projective_rigidity H.nonzero H.closed H.integral Q.forms_homogeneous
    R.forms_homogeneous hn he 0 (congrFun h₀) a)

theorem PolarizedModel.rigid_step_extension (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift I K n)
    (hQ : Q.rigid P) (hR : R.rigid P) (σ : K →+* L) {x : I → L}
    (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (Q.map σ).step x = (R.map σ).step x := by
  rw [← (Q.map σ).eval_forms,← (R.map σ).eval_forms]
  refine funext fun i => metricCone_eval hx ((Q.map σ).forms_homogeneous i)
    ((R.map σ).forms_homogeneous i) fun a => ?_
  apply congrFun (show (fun j => eval (σ ∘ P a) ((Q.map σ).forms j)) =
      (fun j => eval (σ ∘ P a) ((R.map σ).forms j)) from ?_)
  rw [QuarticLift.eval_forms,QuarticLift.eval_forms,Q.step_map,R.step_map,
    H.rigid_step Q R hQ hR]

theorem PolarizedModel.rigid_green (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift I K n)
    (hQ : Q.rigid P) (hR : R.rigid P) (σ : K →+* L) (v : AbsoluteValue L ℝ)
    {x : I → L} (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (Q.map σ).green v x = (R.map σ).green v x :=
  (Q.map σ).green_congr _ (Q.represents_map hQ.1 σ)
    (fun _ hy => H.rigid_step_extension Q R hQ hR σ hy) v hx

end
end Bogomolov
