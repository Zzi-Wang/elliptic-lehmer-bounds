import Bogomolov.MetricContinuous

/-! A metric on the actual dual tautological line. The formula for a
fiber is independent of a chosen vector on the line. Its ambient linear
sections vary continuously on the closed projective locus. -/

open Projectivization
namespace Bogomolov
noncomputable section

variable {I K : Type*} [Fintype I] [Field K] {m : ℕ}
    (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)

def lineGenerator (p : Projectivization K (I → K)) : p.submodule :=
  ⟨p.rep, by rw [p.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩

def QuarticLift.weight (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ) (x : I → K) :=
  Real.exp (-Q.green v x)

def QuarticLift.fiberNorm (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)
    (p : Projectivization K (I → K)) (s : Module.Dual K p.submodule) :=
  v (s (lineGenerator p)) * Q.weight v p.rep

theorem QuarticLift.weight_pos (x : I → K) : 0 < Q.weight v x :=
  Real.exp_pos _

theorem QuarticLift.weight_scale {x : I → K} (hx : Q.valid x) {c : K} (hc : c ≠ 0) :
    v c * Q.weight v (c • x) = Q.weight v x := by
  unfold QuarticLift.weight
  rw [Q.green_scale v hx hc,neg_add,Real.exp_add,← mul_assoc,Real.exp_neg,
    Real.exp_log (v.pos_iff.mpr hc),mul_inv_cancel₀ (v.ne_zero_iff.mpr hc),one_mul]

theorem QuarticLift.weight_iterate {x : I → K} (hx : Q.valid x) (n : ℕ) :
    Q.weight v (Q.step^[n] x) = Q.weight v x ^ (4^n) := by
  unfold QuarticLift.weight
  rw [Q.green_iterate v hx,← Real.exp_natCast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_neg]

theorem QuarticLift.weight_good (hg : Q.good v) {x : I → K} (hx : Q.valid x) :
    Q.weight v x = (coordNorm v x)⁻¹ := by
  rw [QuarticLift.weight,Q.green_good v hg hx,coordLog,Real.exp_neg,
    Real.exp_log (coordNorm_pos v hx.1)]

variable (p : Projectivization K (I → K))

omit [Fintype I] in
theorem lineGenerator_spans (y : p.submodule) : ∃ c : K, c • lineGenerator p = y := by
  have h : y.val ∈ Submodule.span K {p.rep} := (congrArg (fun W : Submodule K (I → K) =>
    y.val ∈ W) p.submodule_eq).mp y.property
  rw [Submodule.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,Subtype.ext hc⟩

theorem QuarticLift.fiberNorm_nonneg (s : Module.Dual K p.submodule) :
    0 ≤ Q.fiberNorm v p s :=
  mul_nonneg (v.nonneg _) (Q.weight_pos v _).le

theorem QuarticLift.fiberNorm_eq_zero (s : Module.Dual K p.submodule) :
    Q.fiberNorm v p s = 0 ↔ s = 0 := by
  rw [QuarticLift.fiberNorm,mul_eq_zero,or_iff_left (Q.weight_pos v _).ne',v.eq_zero]
  constructor
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨c,rfl⟩ := lineGenerator_spans p y
    rw [map_smul,h,smul_zero]
    rfl
  · rintro rfl
    rfl

theorem QuarticLift.fiberNorm_smul (c : K) (s : Module.Dual K p.submodule) :
    Q.fiberNorm v p (c • s) = v c * Q.fiberNorm v p s := by
  rw [QuarticLift.fiberNorm,LinearMap.smul_apply,smul_eq_mul,map_mul,mul_assoc]
  rfl

theorem QuarticLift.fiberNorm_add (s t : Module.Dual K p.submodule) :
    Q.fiberNorm v p (s+t) ≤ Q.fiberNorm v p s + Q.fiberNorm v p t := by
  unfold QuarticLift.fiberNorm
  rw [LinearMap.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (Q.weight_pos v _).le

theorem QuarticLift.fiberNorm_ultra (hu : IsNonarchimedean v) :
    IsNonarchimedean (Q.fiberNorm v p) := by
  intro s t
  unfold QuarticLift.fiberNorm
  rw [LinearMap.add_apply,← max_mul_of_nonneg _ _ (Q.weight_pos v _).le]
  exact mul_le_mul_of_nonneg_right (hu _ _) (Q.weight_pos v _).le

theorem QuarticLift.fiberNorm_repr (hp : p ∈ Q.locus) (s : Module.Dual K p.submodule)
    {y : p.submodule} (hy : y ≠ 0) :
    Q.fiberNorm v p s = v (s y) * Q.weight v y.val := by
  obtain ⟨c,rfl⟩ := lineGenerator_spans p y
  have hc : c ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
  rw [map_smul,smul_eq_mul,map_mul,mul_comm (v c),mul_assoc]
  change _ = _ * (v c * Q.weight v (c • p.rep))
  rw [Q.weight_scale v hp hc]
  rfl

theorem QuarticLift.linear_norm (s : Module.Dual K (I → K)) {x : I → K} (hx : Q.valid x) :
    let p := Projectivization.mk K x hx.1
    Q.fiberNorm v p (s.domRestrict p.submodule) = v (s x) * Q.weight v x := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K x hx.1
  let p := Projectivization.mk K x hx.1
  change v (s p.rep) * Q.weight v p.rep = _
  have h : (a:K) • x = p.rep := ha
  rw [← h,map_smul,smul_eq_mul,map_mul,mul_comm (v (a:K)),mul_assoc,Q.weight_scale v hx a.ne_zero]

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem QuarticLift.weight_continuous (hv : Continuous v) :
    ContinuousOn (Q.weight v) {x | Q.valid x} := 
  Real.continuous_exp.comp_continuousOn (Q.green_continuous v hv).neg

theorem QuarticLift.linear_norm_continuous (hv : Continuous v) (s : Module.Dual K (I → K)) :
    ContinuousOn (fun p => Q.fiberNorm v p (s.domRestrict p.submodule)) Q.locus := by
  apply Q.locus_continuousOn _ (g := fun x => v (s x) * Q.weight v x)
    _ (fun x hx => Q.linear_norm v s hx)
  exact (hv.comp s.continuous_on_pi).continuousOn.mul (Q.weight_continuous v hv)

end
end Bogomolov
