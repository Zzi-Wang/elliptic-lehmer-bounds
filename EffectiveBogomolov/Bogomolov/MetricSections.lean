import Bogomolov.MetricDescent
import Bogomolov.MetricFiber

/-! Homogeneous sections with tensor powers of the canonical metric.
For a section avoiding a point, the sum of the negative logarithms of
its norms computes the degree times the canonical point height. -/

open Filter NumberField MvPolynomial Projectivization
namespace Bogomolov
noncomputable section

variable {I K : Type*} [Fintype I] [Field K] {m d e : ℕ}
    (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)

def QuarticLift.sectionNorm (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)
    (d : ℕ) (s : MvPolynomial I K) (p : Projectivization K (I → K)) :=
  v (eval p.rep s) * Q.weight v p.rep ^ d

theorem QuarticLift.sectionNorm_mk {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) :
    Q.sectionNorm v d s (Projectivization.mk K x hx.1) =
      v (eval x s) * Q.weight v x ^ d := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K x hx.1
  have h : (a:K) • x = (Projectivization.mk K x hx.1).rep := ha
  rw [QuarticLift.sectionNorm,← h,hs.eval_smul,map_mul,map_pow,mul_comm (v (a:K) ^ d),
    mul_assoc,← mul_pow,Q.weight_scale v hx a.ne_zero]

theorem QuarticLift.sectionNorm_mul (s t : MvPolynomial I K)
    (p : Projectivization K (I → K)) :
    Q.sectionNorm v (d+e) (s*t) p = Q.sectionNorm v d s p * Q.sectionNorm v e t p := by
  simp only [QuarticLift.sectionNorm,map_mul,pow_add]
  ring

theorem QuarticLift.sectionNorm_pow (s : MvPolynomial I K) (n : ℕ)
    (p : Projectivization K (I → K)) :
    Q.sectionNorm v (d*n) (s^n) p = (Q.sectionNorm v d s p)^n := by
  rw [QuarticLift.sectionNorm,map_pow,map_pow,pow_mul,QuarticLift.sectionNorm,mul_pow]

theorem QuarticLift.sectionNorm_coord (i : I) (p : Projectivization K (I → K)) :
    Q.sectionNorm v 1 (X i) p =
      Q.fiberNorm v p ((LinearMap.proj i).domRestrict p.submodule) := by
  rw [QuarticLift.sectionNorm,eval_X,pow_one]
  rfl

theorem QuarticLift.sectionNorm_continuous [TopologicalSpace K] [IsTopologicalRing K]
    (hv : Continuous v) {s : MvPolynomial I K} (hs : s.IsHomogeneous d) :
    ContinuousOn (Q.sectionNorm v d s) Q.locus := by
  apply Q.locus_continuousOn _ (g := fun x => v (eval x s) * Q.weight v x ^ d)
    _ (fun x hx => Q.sectionNorm_mk v hs hx)
  exact (hv.comp s.continuous_eval).continuousOn.mul ((Q.weight_continuous v hv).pow d)

theorem QuarticLift.sectionLog_mk {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) (he : eval x s ≠ 0) :
    - Real.log (Q.sectionNorm v d s (Projectivization.mk K x hx.1)) =
      d * Q.green v x - Real.log (v (eval x s)) := by
  rw [Q.sectionNorm_mk v hs hx,Real.log_mul (v.ne_zero_iff.mpr he)
    (pow_ne_zero _ (Q.weight_pos v x).ne'),Real.log_pow,QuarticLift.weight,Real.log_exp]
  ring

variable [NumberField K]

theorem QuarticLift.section_unit_outside {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) (he : eval x s ≠ 0) :
    ∀ᶠ v : FinitePlace K in cofinite,
      Q.sectionNorm v.val d s (Projectivization.mk K x hx.1) = 1 := by
  filter_upwards [Q.good_outside,norm_outside hx.1,unit_outside he] with v hg hn hu
  rw [Q.sectionNorm_mk v.val hs hx,Q.weight_good v.val hg hx,hn,hu,inv_one,one_pow,one_mul]

theorem QuarticLift.sectionMean {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) (he : eval x s ≠ 0) :
    placeMean (fun v => - Real.log (Q.sectionNorm v d s (Projectivization.mk K x hx.1))) =
      d * Q.globalHeight x := by
  have hf : finiteLocalSupport (fun v : AbsoluteValue K ℝ => Real.log (v (eval x s))) := by
    unfold finiteLocalSupport
    filter_upwards [unit_outside he] with v h
    rw [h,Real.log_one]
  simp_rw [fun v => Q.sectionLog_mk v hs hx he]
  rw [placeMean_sub ((Q.green_support hx).mul _) hf,placeMean_mul,placeMean_principal he,sub_zero]
  rfl

variable {F A : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] {P : A → I → F}

theorem KummerPresentation.section_height (H : KummerPresentation P)
    (R : QuarticLift I F m) (hR : R.represents P) (a : A)
    {s : MvPolynomial I (R.pointField (P a))} (hs : s.IsHomogeneous d)
    (he : eval (R.pointCoords (P a)) s ≠ 0) (k : ℕ) :
    let y := R.pointCoords (P a)
    let M := R.pointModel (P a)
    let p := Projectivization.mk (R.pointField (P a)) y
      (H.height_over_pointField R k hR a).1.1
    placeMean (fun v => - Real.log (M.sectionNorm v d s p)) / k = d * canonical P k a := by
  obtain ⟨hv,hc⟩ := H.height_over_pointField R k hR a
  dsimp only
  rw [(R.pointModel (P a)).sectionMean hs hv he,hc,mul_div_assoc]

end
end Bogomolov
