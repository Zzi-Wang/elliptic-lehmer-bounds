import Bogomolov.MetricMorphism

/-! Functoriality for a homogeneous homomorphism. The pullback of the
canonical metric is the stated tensor power, including the norm of each
homogeneous section on every point of the extended projective variety. -/

open MvPolynomial Filter Topology
namespace Bogomolov
noncomputable section

variable {I J K L A B : Type*} [Fintype I] [Fintype J]
    [Field K] [Field L] [IsAlgClosed K] [AddCommGroup A] [AddCommGroup B]
    {d e m n : ℕ} {P : A → I → K} {T : B → J → K} {u : A →+ B}
    (f : RigidHom P T u d) (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift J K n)
    (hQ : Q.rigid P) (hR : R.rigid T) (σ : K →+* L) (w : AbsoluteValue L ℝ)
    {x : I → L}

include H in
theorem RigidHom.act_cone_extension (hn : ∀ b, T b ≠ 0)
    (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (f.map σ).act x ∈ metricCone (fun b => σ ∘ T b) := by
  obtain ⟨m,q,_,he⟩ := forms_certificate_extension H.closed f.homogeneous (f.nonzero hn) σ
  exact (f.map σ).act_cone hx (forms_nonzero hx.1 (he x hx))

include H hQ hR

theorem RigidHom.iterate_extension (hx : x ∈ metricCone (fun a => σ ∘ P a)) (k : ℕ) :
    (f.map σ).act ((Q.map σ).step^[k] x) = (R.map σ).step^[k] ((f.map σ).act x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      f.commutes_extension H Q R hQ hR σ
        ((Q.map σ).iterate_cone (Q.represents_map hQ.1 σ) hx k),ih]

theorem RigidHom.green_pullback (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (R.map σ).green w ((f.map σ).act x) = d * (Q.map σ).green w x := by
  have ha := (Q.map σ).green_limit w (Q.valid_cone_map hQ.1 σ hx)
  have hb := (R.map σ).green_limit w (R.valid_cone_map hR.1 σ
    (f.act_cone_extension H σ hR.1.1 hx))
  obtain ⟨C,hC⟩ := forms_extension_bound H.closed f.homogeneous (f.nonzero hR.1.1) σ w
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (hb.sub (ha.const_mul (d:ℝ)))
  apply squeeze_zero_norm (a := fun k : ℕ => (1/4:ℝ)^k * C)
  · intro k
    dsimp only [QuarticLift.stage]
    rw [← f.iterate_extension H Q R hQ hR σ hx k,mul_left_comm (d:ℝ),← mul_sub,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (1/4:ℝ)^k)]
    have hk := (Q.map σ).iterate_cone (Q.represents_map hQ.1 σ) hx k
    exact mul_le_mul_of_nonneg_left (hC _ hk).2 (by positivity)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const C

theorem RigidHom.weight_pullback (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (R.map σ).weight w ((f.map σ).act x) = (Q.map σ).weight w x ^ d := by
  rw [QuarticLift.weight,QuarticLift.weight,f.green_pullback H Q R hQ hR σ w hx,
    ← Real.exp_natCast_mul,mul_neg]

theorem RigidHom.section_pullback (hx : x ∈ metricCone (fun a => σ ∘ P a))
    {s : MvPolynomial J L} (hs : s.IsHomogeneous e) :
    let y := (f.map σ).act x
    let hy := f.act_cone_extension H σ hR.1.1 hx
    (Q.map σ).sectionNorm w (d*e) (aeval (f.map σ).forms s)
      (Projectivization.mk L x hx.1) =
    (R.map σ).sectionNorm w e s (Projectivization.mk L y hy.1) := by
  have hy := f.act_cone_extension H σ hR.1.1 hx
  dsimp only
  rw [(Q.map σ).sectionNorm_mk w (hs.aeval _ (f.map σ).homogeneous)
    (Q.valid_cone_map hQ.1 σ hx),
    (R.map σ).sectionNorm_mk w hs (R.valid_cone_map hR.1 σ hy),eval_substitute,
    f.weight_pullback H Q R hQ hR σ w hx,pow_mul]
  rfl

theorem RigidHom.green_point (v : AbsoluteValue K ℝ) (a : A) :
    R.green v (f.act (P a)) = d * Q.green v (P a) := by
  let ι := RingHom.id K
  have h := f.green_pullback H Q R hQ hR ι v
    (metricCone_mk (P := fun a => ι ∘ P a) (Q.represents_map hQ.1 ι).1 a)
  rw [f.act_map,R.green_extension v ι v (fun _ => rfl),Q.green_extension v ι v (fun _ => rfl)] at h
  exact h

end
end Bogomolov
