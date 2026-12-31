import Bogomolov.MetricModelAdelic

/-! Variation of the metric by a vertical factor at the archimedean
places. Finite-place norms are unchanged. The height of a point varies
by the weighted evaluations of the function, independently of the
section used to compute the point height. -/

open NumberField Module Projectivization MvPolynomial
namespace Bogomolov
noncomputable section

variable {I K : Type*} [Field K]

def verticalNorm (v : AbsoluteValue K ℝ) (t : ℝ) (a : K) := v a * Real.exp (-t)

theorem verticalNorm_one (v : AbsoluteValue K ℝ) (t : ℝ) :
    -Real.log (verticalNorm v t 1) = t := by
  rw [verticalNorm,map_one,one_mul,Real.log_exp,neg_neg]

theorem verticalNorm_smul (v : AbsoluteValue K ℝ) (t : ℝ) (a b : K) :
    verticalNorm v t (a*b) = v a * verticalNorm v t b := by
  rw [verticalNorm,map_mul,mul_assoc]
  rfl

theorem verticalNorm_eq_zero (v : AbsoluteValue K ℝ) (t : ℝ) (a : K) :
    verticalNorm v t a = 0 ↔ a = 0 := by
  rw [verticalNorm,mul_eq_zero,or_iff_left (Real.exp_pos _).ne',v.eq_zero]

theorem verticalNorm_add (v : AbsoluteValue K ℝ) (t : ℝ) (a b : K) :
    verticalNorm v t (a+b) ≤ verticalNorm v t a + verticalNorm v t b := by
  unfold verticalNorm
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (Real.exp_pos _).le

theorem verticalNorm_tensor (v : AbsoluteValue K ℝ) (t u : ℝ) (a b : K) :
    verticalNorm v (t+u) (a*b) = verticalNorm v t a * verticalNorm v u b := by
  simp only [verticalNorm,map_mul,neg_add,Real.exp_add]
  ring

def metricArchPoint (v : InfinitePlace K) {x : I → K} (hx : x ≠ 0) :
    Projectivization ℂ (I → ℂ) :=
  Projectivization.mk ℂ (v.embedding ∘ x) (by simpa [Function.ne_iff] using hx)

theorem metricArchPoint_scale (v : InfinitePlace K) {x : I → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    metricArchPoint v (smul_ne_zero hc hx) = metricArchPoint v hx := by
  apply (Projectivization.mk_eq_mk_iff' ..).mpr
  exact ⟨v.embedding c,by ext; simp⟩

variable [NumberField K]

def archWeight (v : InfinitePlace K) : ℝ := (v.mult:ℝ) / finrank ℚ K

theorem archWeight_pos (v : InfinitePlace K) : 0 < archWeight v :=
  div_pos (Nat.cast_pos.mpr InfinitePlace.mult_pos) (Nat.cast_pos.mpr finrank_pos)

theorem archWeight_sum (K : Type*) [Field K] [NumberField K] :
    ∑ v : InfinitePlace K, archWeight v = 1 := by
  unfold archWeight
  rw [← Finset.sum_div,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  exact div_self (Nat.cast_pos.mpr finrank_pos).ne'

def archMean (φ : InfinitePlace K → ℝ) := ∑ v, archWeight v * φ v

theorem archMean_const (a : ℝ) : archMean (fun _ : InfinitePlace K => a) = a := by
  rw [archMean,← Finset.sum_mul,archWeight_sum,one_mul]

theorem archMean_bound {φ : InfinitePlace K → ℝ} {B : ℝ} (h : ∀ v, |φ v| ≤ B) :
    |archMean φ| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← archMean_const (K := K) B]
  exact Finset.sum_le_sum fun v _ => by
    rw [abs_mul,abs_of_pos (archWeight_pos v)]
    exact mul_le_mul_of_nonneg_left (h v) (archWeight_pos v).le

theorem archMean_div (φ : InfinitePlace K → ℝ) :
    archMean φ = (∑ v, (v.mult:ℝ)*φ v) / finrank ℚ K := by
  rw [archMean,Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => div_mul_eq_mul_div ..

variable [Fintype I] {m d : ℕ} (Q : QuarticLift I K m)
    (W : InfinitePlace K → Projectivization ℂ (I → ℂ) → ℝ)

def QuarticLift.twistedFiber (v : InfinitePlace K) (p : Projectivization ℂ (I → ℂ))
    (s : Module.Dual ℂ p.submodule) :=
  (Q.map v.embedding).fiberNorm (NormedField.toAbsoluteValue ℂ) p s * Real.exp (-W v p)

def QuarticLift.twistedSection (v : InfinitePlace K) (d : ℕ) (s : MvPolynomial I ℂ)
    (p : Projectivization ℂ (I → ℂ)) :=
  (Q.map v.embedding).sectionNorm (NormedField.toAbsoluteValue ℂ) d s p *
    Real.exp (-(d * W v p))

def QuarticLift.twistedSectionHeight (d : ℕ) (s : MvPolynomial I K)
    {x : I → K} (hx : x ≠ 0) :=
  ((∑ v : InfinitePlace K, (v.mult:ℝ) *
      (-Real.log (Q.twistedSection W v d (MvPolynomial.map v.embedding s) (metricArchPoint v hx)))) +
    ∑ᶠ v : FinitePlace K, -Real.log (Q.sectionNorm v.val d s (Projectivization.mk K x hx))) /
      finrank ℚ K

def QuarticLift.twistedHeight {x : I → K} (hx : x ≠ 0) :=
  Q.globalHeight x + archMean (fun v => W v (metricArchPoint v hx))

omit [NumberField K] in
theorem QuarticLift.twisted_coord (v : InfinitePlace K) (p : Projectivization ℂ (I → ℂ)) (i : I) :
    Q.twistedSection W v 1 (X i) p =
      Q.twistedFiber W v p ((LinearMap.proj i).domRestrict p.submodule) := by
  rw [QuarticLift.twistedSection,QuarticLift.sectionNorm_coord,Nat.cast_one,one_mul]
  rfl

omit [NumberField K] in
theorem QuarticLift.twist_local (v : InfinitePlace K)
    {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) (he : eval x s ≠ 0) :
    -Real.log (Q.twistedSection W v d (MvPolynomial.map v.embedding s) (metricArchPoint v hx.1)) =
      -Real.log (Q.sectionNorm v.val d s (Projectivization.mk K x hx.1)) +
      d * W v (metricArchPoint v hx.1) := by
  have hn : Q.sectionNorm v.val d s (Projectivization.mk K x hx.1) ≠ 0 := by
    rw [Q.sectionNorm_mk v.val hs hx]
    exact mul_ne_zero (v.val.ne_zero_iff.mpr he) (pow_ne_zero _ (Q.weight_pos _ _).ne')
  unfold QuarticLift.twistedSection metricArchPoint
  rw [Q.section_extension v.val v.embedding (NormedField.toAbsoluteValue ℂ)
      v.norm_embedding_eq hs hx,Real.log_mul hn (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem QuarticLift.twist_height (W : InfinitePlace K → Projectivization ℂ (I → ℂ) → ℝ)
    {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) (he : eval x s ≠ 0) :
    Q.twistedSectionHeight W d s hx.1 = d * Q.twistedHeight W hx.1 := by
  rw [QuarticLift.twistedSectionHeight,QuarticLift.twistedHeight,mul_add,
    ← Q.sectionMean hs hx he,placeMean,archMean_div]
  simp_rw [fun v => Q.twist_local W v hs hx he,mul_add,Finset.sum_add_distrib,
    mul_left_comm (_:ℝ) (d:ℝ),← Finset.mul_sum]
  ring

theorem QuarticLift.twist_scale {x : I → K} (hx : Q.valid x) {c : K} (hc : c ≠ 0) :
    Q.twistedHeight W (smul_ne_zero hc hx.1) = Q.twistedHeight W hx.1 := by
  unfold QuarticLift.twistedHeight
  simp_rw [fun v => metricArchPoint_scale v hx.1 hc,Q.global_scale hx hc]

theorem QuarticLift.twist_bound {B : ℝ} {x : I → K} (hx : x ≠ 0)
    (h : ∀ v, |W v (metricArchPoint v hx)| ≤ B) :
    |Q.twistedHeight W hx - Q.globalHeight x| ≤ B := by
  rw [QuarticLift.twistedHeight,add_sub_cancel_left]
  exact archMean_bound h

end
end Bogomolov
