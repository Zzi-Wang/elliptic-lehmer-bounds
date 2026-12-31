import Bogomolov.MetricLocal

/-! Canonical logarithmic potentials for O(1) with a quartic doubling lift.
Convergence is uniform on the full domain of the certificate. -/
open Filter Topology
namespace Bogomolov
noncomputable section
variable {I K L : Type*} [Fintype I] [Field K] [Field L] {m : ℕ}
    (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)

def QuarticLift.stage (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ) (x : I → K) (n : ℕ) :=
  (1/4:ℝ)^n * coordLog v (Q.step^[n] x)

def QuarticLift.green (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ) (x : I → K) :=
  limUnder atTop (Q.stage v x)

theorem QuarticLift.stage_dist {x : I → K} (hx : Q.valid x) (n : ℕ) :
    dist (Q.stage v x n) (Q.stage v x (n+1)) ≤
      Real.log (Q.factor v) / 4 * (1/4)^n := by
  have he : Q.stage v x (n+1) - Q.stage v x n =
      (1/4:ℝ)^n / 4 * (coordLog v (Q.step (Q.step^[n] x)) - 4*coordLog v (Q.step^[n] x)) := by
    rw [QuarticLift.stage,QuarticLift.stage,Function.iterate_succ_apply',pow_succ]
    ring
  rw [dist_comm,Real.dist_eq,he,abs_mul,abs_of_pos (by positivity : 0 < (1/4:ℝ)^n / 4)]
  exact (mul_le_mul_of_nonneg_left (Q.log_error v (Q.valid_iterate hx n))
    (by positivity)).trans (le_of_eq (by ring))

theorem QuarticLift.green_limit {x : I → K} (hx : Q.valid x) :
    Tendsto (Q.stage v x) atTop (𝓝 (Q.green v x)) :=
  (cauchySeq_of_le_geometric _ _ (by norm_num : (1/4:ℝ) < 1)
    (Q.stage_dist v hx)).tendsto_limUnder

theorem QuarticLift.green_error {x : I → K} (hx : Q.valid x) (n : ℕ) :
    |Q.stage v x n - Q.green v x| ≤ Real.log (Q.factor v) / 3 * (1/4)^n := by
  have h := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/4:ℝ) < 1)
    (Q.stage_dist v hx) (Q.green_limit v hx) n
  rw [Real.dist_eq] at h
  exact h.trans (le_of_eq (by ring))

theorem QuarticLift.green_uniform :
    TendstoUniformlyOn (fun n x => Q.stage v x n) (Q.green v) atTop {x | Q.valid x} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have h : Tendsto (fun n : ℕ => Real.log (Q.factor v) / 3 * (1/4)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul (Real.log (Q.factor v)/3)
  filter_upwards [h.eventually_lt_const he] with n hn
  intro x hx
  rw [dist_comm,Real.dist_eq]
  exact (Q.green_error v hx n).trans_lt hn

theorem QuarticLift.stage_scale {x : I → K} (hx : Q.valid x) {c : K} (hc : c ≠ 0) (n : ℕ) :
    Q.stage v (c • x) n = Real.log (v c) + Q.stage v x n := by
  rw [QuarticLift.stage,QuarticLift.stage,Q.iterate_scale,
    coordLog_scale v (pow_ne_zero _ hc) (Q.valid_iterate hx n).1,map_pow,Real.log_pow]
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_add,← mul_assoc,← mul_pow]
  norm_num

theorem QuarticLift.green_scale {x : I → K} (hx : Q.valid x) {c : K} (hc : c ≠ 0) :
    Q.green v (c • x) = Real.log (v c) + Q.green v x := by
  apply tendsto_nhds_unique (Q.green_limit v (Q.valid_scale hx hc))
  exact ((Q.green_limit v hx).const_add _).congr' (Eventually.of_forall fun n =>
    (Q.stage_scale v hx hc n).symm)

theorem QuarticLift.green_step {x : I → K} (hx : Q.valid x) :
    Q.green v (Q.step x) = 4*Q.green v x := by
  apply tendsto_nhds_unique (Q.green_limit v (Q.valid_step hx))
  refine (((Q.green_limit v hx).comp (tendsto_add_atTop_nat 1)).const_mul 4).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,QuarticLift.stage,Function.iterate_succ_apply,pow_succ]
  ring

theorem QuarticLift.green_iterate {x : I → K} (hx : Q.valid x) (n : ℕ) :
    Q.green v (Q.step^[n] x) = 4^n*Q.green v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Q.green_step v (Q.valid_iterate hx n),ih,pow_succ']
    ring

theorem QuarticLift.green_unique (g : (I → K) → ℝ)
    (step : ∀ x, Q.valid x → g (Q.step x) = 4 * g x)
    (bounded : ∃ B, ∀ x, Q.valid x → |g x - coordLog v x| ≤ B)
    {x : I → K} (hx : Q.valid x) : g x = Q.green v x := by
  obtain ⟨B,hB⟩ := bounded
  have he (n : ℕ) : g x = (1/4:ℝ)^n * g (Q.step^[n] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',step _ (Q.valid_iterate hx n),pow_succ]
      exact ih.trans (by ring)
  have h : Tendsto (fun n => g x - Q.stage v x n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (1/4:ℝ)^n * B)
    · intro n
      rw [he n,QuarticLift.stage,← mul_sub,Real.norm_eq_abs,abs_mul,
        abs_of_pos (by positivity : 0 < (1/4:ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (hB _ (Q.valid_iterate hx n)) (by positivity)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const B
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds (x := g x) |>.sub (Q.green_limit v hx)) h)

theorem QuarticLift.green_good (hg : Q.good v) {x : I → K} (hx : Q.valid x) :
    Q.green v x = coordLog v x := by
  symm
  apply Q.green_unique v (coordLog v) _ ⟨0,fun _ _ => by simp⟩ hx
  intro y hy
  rw [coordLog,Q.good_step v hy hg,Real.log_pow]
  norm_num [coordLog]

theorem QuarticLift.stage_map (σ : K →+* L) (w : AbsoluteValue L ℝ)
    (x : I → K) (n : ℕ) :
    (Q.map σ).stage w (σ ∘ x) n = Q.stage (w.comp σ.injective) x n := by
  rw [QuarticLift.stage,Q.iterate_map]
  rfl

theorem QuarticLift.green_map (σ : K →+* L) (w : AbsoluteValue L ℝ) (x : I → K) :
    (Q.map σ).green w (σ ∘ x) = Q.green (w.comp σ.injective) x := by
  unfold QuarticLift.green
  rw [funext (Q.stage_map σ w x)]

theorem QuarticLift.green_power (σ : K →+* L) (w : AbsoluteValue L ℝ)
    {r : ℕ} (h : ∀ c : K, w (σ c) = (v c)^r) {x : I → K} (hx : Q.valid x) :
    (Q.map σ).green w (σ ∘ x) = r * Q.green v x := by
  apply tendsto_nhds_unique ((Q.map σ).green_limit w ((Q.valid_map_iff σ x).mpr hx))
  refine ((Q.green_limit v hx).const_mul (r:ℝ)).congr' (Eventually.of_forall fun n => ?_)
  have hn : coordNorm w (σ ∘ Q.step^[n] x) = coordNorm v (Q.step^[n] x ^ r) := by
    simp [coordNorm,h]
  rw [QuarticLift.stage,QuarticLift.stage,Q.iterate_map,coordLog,coordLog,hn,
    coordNorm_power v (Q.valid_iterate hx n).1,Real.log_pow]
  ring

end
end Bogomolov
