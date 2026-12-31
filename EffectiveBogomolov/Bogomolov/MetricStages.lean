import Bogomolov.MetricModelAdelic
import Bogomolov.MetricFormBounds

/-! Homogeneous polynomial systems for the approximating metrics. Each
stage is a normalized pullback of the maximum norm by a base-point-free
system of degree 4^n. At good places every stage agrees with the
original model on all valued extensions. -/

open MvPolynomial Filter Topology NumberField
namespace Bogomolov
noncomputable section

variable {I K L : Type*} [Fintype I] [Field K] [Field L] {m : ℕ}
    (Q : QuarticLift I K m)

def QuarticLift.iterForms (Q : QuarticLift I K m) : ℕ → I → MvPolynomial I K
  | 0 => X
  | n + 1 => fun i => aeval (Q.iterForms n) (Q.forms i)

theorem QuarticLift.iterForms_homogeneous (n : ℕ) (i : I) :
    (Q.iterForms n i).IsHomogeneous (4^n) := by
  induction n generalizing i with
  | zero => rw [QuarticLift.iterForms,pow_zero]; exact isHomogeneous_X _ _
  | succ n ih =>
    rw [QuarticLift.iterForms,pow_succ]
    exact (Q.forms_homogeneous i).aeval _ ih

theorem QuarticLift.iterForms_eval (x : I → K) (n : ℕ) :
    formsEval (Q.iterForms n) x = Q.step^[n] x := by
  induction n with
  | zero => exact funext fun i => eval_X i
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih,← Q.eval_forms]
    exact funext fun i => eval_substitute (Q.iterForms n) x (Q.forms i)

theorem QuarticLift.iterForms_map (σ : K →+* L) (n : ℕ) :
    MvPolynomial.map σ ∘ Q.iterForms n = (Q.map σ).iterForms n := by
  induction n with
  | zero => exact funext fun i => MvPolynomial.map_X _ _
  | succ n ih =>
    funext i
    rw [Function.comp_apply,QuarticLift.iterForms,QuarticLift.iterForms]
    have h (p : MvPolynomial I K) : MvPolynomial.map σ (aeval (Q.iterForms n) p) =
        aeval ((Q.map σ).iterForms n) (MvPolynomial.map σ p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
      | mul_X p j hp =>
        have hj : MvPolynomial.map σ (Q.iterForms n j) = (Q.map σ).iterForms n j :=
          congrFun ih j
        rw [map_mul,map_mul,hp,map_mul,map_mul,aeval_X,hj,MvPolynomial.map_X,aeval_X]
    rw [h,QuarticLift.forms,tensorPolynomial_map]
    rfl

def supPotential (w : AbsoluteValue L ℝ) (d : ℕ) (p : I → MvPolynomial I L)
    (x : I → L) := coordLog w (formsEval p x) / d

theorem QuarticLift.stage_forms (σ : K →+* L) (w : AbsoluteValue L ℝ) (n : ℕ) (x : I → L) :
    supPotential w (4^n) (MvPolynomial.map σ ∘ Q.iterForms n) x =
      (Q.map σ).stage w x n := by
  rw [supPotential,Q.iterForms_map,QuarticLift.iterForms_eval,QuarticLift.stage,
    Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,div_eq_mul_inv,mul_comm]

theorem QuarticLift.stage_good (w : AbsoluteValue K ℝ) (hg : Q.good w)
    {x : I → K} (hx : Q.valid x) (n : ℕ) :
    Q.stage w x n = coordLog w x := by
  rw [QuarticLift.stage,← Q.green_good w hg (Q.valid_iterate hx n),Q.green_iterate w hx,
    ← mul_assoc,← mul_pow,Q.green_good w hg hx]
  norm_num

variable {A F : Type*} [AddCommGroup A] [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {E : IntermediateField ℚ F} (D : ProjectiveMetricModel P E m)

theorem ProjectiveMetricModel.systems (σ : E →+* L) (w : AbsoluteValue L ℝ) :
    let p := fun n => MvPolynomial.map σ ∘ D.lift.iterForms n
    (∀ n i, (p n i).IsHomogeneous (4^n)) ∧
    (∀ n, ∀ x ∈ D.cone σ, formsEval (p n) x ≠ 0) ∧
    TendstoUniformlyOn (fun n => supPotential w (4^n) (p n))
      ((D.lift.map σ).green w) atTop (D.cone σ) := by
  refine ⟨fun n i => (D.lift.iterForms_homogeneous n i).map σ,fun n x hx => ?_,?_⟩
  · dsimp only
    rw [D.lift.iterForms_map,QuarticLift.iterForms_eval]
    exact ((D.lift.map σ).valid_iterate (D.valid σ hx) n).1
  · have h : (fun n => supPotential w (4^n) (MvPolynomial.map σ ∘ D.lift.iterForms n)) =
        (fun n x => (D.lift.map σ).stage w x n) :=
      funext fun n => funext fun x => D.lift.stage_forms σ w n x
    rw [h]
    exact ((D.lift.map σ).green_uniform w).mono fun _ hx => D.valid σ hx

theorem ProjectiveMetricModel.systems_good [NumberField E] :
    ∀ᶠ v : FinitePlace E in cofinite, ∀ (σ : E →+* L) (w : AbsoluteValue L ℝ),
      (∀ c, w (σ c) = v.val c) → ∀ n, ∀ x ∈ D.cone σ,
      supPotential w (4^n) (MvPolynomial.map σ ∘ D.lift.iterForms n) x = coordLog w x := by
  filter_upwards [D.lift.good_outside] with v hv
  intro σ w hσ n x hx
  rw [D.lift.stage_forms]
  exact (D.lift.map σ).stage_good w (D.lift.good_map _ hv _ _ hσ) (D.valid σ hx) n

end
end Bogomolov
