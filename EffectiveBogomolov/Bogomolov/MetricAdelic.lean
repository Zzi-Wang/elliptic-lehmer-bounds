import Bogomolov.MetricPlaces

/-! Adelicity, exact global height and base change. The exceptional set of
finite places for the metric is independent of the point. For a fixed lift
of a point, one finite set works simultaneously for every stage of the
limit. -/
open Filter Topology NumberField
namespace Bogomolov
noncomputable section
variable {I K L : Type*} [Fintype I] [Field K] [NumberField K]
    [Field L] [NumberField L] {m : ℕ} (Q : QuarticLift I K m)

theorem QuarticLift.good_outside :
    ∀ᶠ v : FinitePlace K in cofinite, Q.good v.val := by
  filter_upwards [coordinates_integral Q.coeff,coordinates_integral Q.inverse] with v hp hq
  exact ⟨v.add_le,hp,hq⟩

theorem QuarticLift.model_outside :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ x, Q.valid x → Q.green v.val x = coordLog v.val x :=
  Q.good_outside.mono fun v h _ hx => Q.green_good v.val h hx

theorem QuarticLift.green_support {x : I → K} (hx : Q.valid x) :
    finiteLocalSupport (fun v => Q.green v x) := by
  unfold finiteLocalSupport
  filter_upwards [Q.model_outside,coordLog_support hx.1] with v h h'
  exact (h x hx).trans h'

theorem QuarticLift.stage_support {x : I → K} (hx : Q.valid x) :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ n, Q.stage v.val x n = 0 := by
  filter_upwards [Q.model_outside,Q.green_support hx] with v h h'
  intro n
  change Q.green v.val x = 0 at h'
  rw [QuarticLift.stage, ← h _ (Q.valid_iterate hx n),Q.green_iterate v.val hx,h']
  ring

def QuarticLift.globalHeight (Q : QuarticLift I K m) (x : I → K) :=
  placeMean (fun v => Q.green v x)

theorem QuarticLift.global_limit {x : I → K} (hx : Q.valid x) :
    Tendsto (fun n : ℕ => (1/4:ℝ)^n * normalizedHeight (Q.step^[n] x))
      atTop (𝓝 (Q.globalHeight x)) := by
  have h := placeMean_tendsto (fun n v => Q.stage v x n)
    (fun v => Q.green v x) (fun v => Q.green_limit v hx) (Q.stage_support hx)
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  change placeMean (fun v => (1/4:ℝ)^n * coordLog v (Q.step^[n] x)) = _
  rw [placeMean_mul, placeMean_coordLog (Q.valid_iterate hx n).1]

theorem QuarticLift.global_nonneg {x : I → K} (hx : Q.valid x) :
    0 ≤ Q.globalHeight x := by
  apply ge_of_tendsto (Q.global_limit hx)
  exact Eventually.of_forall fun n => mul_nonneg (by positivity)
    (div_nonneg (Height.logHeight_nonneg _) (by positivity))

theorem QuarticLift.global_scale {x : I → K} (hx : Q.valid x) {c : K} (hc : c ≠ 0) :
    Q.globalHeight (c • x) = Q.globalHeight x := by
  have h : finiteLocalSupport (fun v : AbsoluteValue K ℝ => Real.log (v c)) := by
    unfold finiteLocalSupport
    filter_upwards [unit_outside hc] with v hv
    rw [hv,Real.log_one]
  unfold QuarticLift.globalHeight
  simp_rw [fun v => Q.green_scale v hx hc]
  rw [placeMean_add h (Q.green_support hx),placeMean_principal hc,zero_add]

theorem QuarticLift.global_step {x : I → K} (hx : Q.valid x) :
    Q.globalHeight (Q.step x) = 4 * Q.globalHeight x := by
  unfold QuarticLift.globalHeight
  simp_rw [fun v => Q.green_step v hx]
  exact placeMean_mul _ _

theorem QuarticLift.global_map (σ : K →+* L) {x : I → K} (hx : Q.valid x) :
    (Q.map σ).globalHeight (σ ∘ x) = Q.globalHeight x := by
  let _ := σ.toAlgebra
  apply tendsto_nhds_unique ((Q.map σ).global_limit ((Q.valid_map_iff σ x).mpr hx))
  apply (Q.global_limit hx).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [Q.iterate_map]
  exact congrArg (fun u => (1/4:ℝ)^n * u)
    (normalizedHeight_baseChange L (Q.step^[n] x)).symm

theorem QuarticLift.global_error {x : I → K} (hx : Q.valid x) :
    Q.globalHeight x - normalizedHeight x =
      placeMean (fun v => Q.green v x - coordLog v x) := by
  rw [placeMean_sub (Q.green_support hx) (coordLog_support hx.1),
    placeMean_coordLog hx.1,QuarticLift.globalHeight]

theorem QuarticLift.stage_global_error {x : I → K} (hx : Q.valid x) (n : ℕ) :
    Q.globalHeight x - (1/4:ℝ)^n * normalizedHeight (Q.step^[n] x) =
      placeMean (fun v => Q.green v x - Q.stage v x n) := by
  unfold QuarticLift.stage
  rw [placeMean_sub (Q.green_support hx)
      ((coordLog_support (Q.valid_iterate hx n).1).mul ((1/4:ℝ)^n))]
  rw [QuarticLift.globalHeight,placeMean_mul,placeMean_coordLog (Q.valid_iterate hx n).1]

end
end Bogomolov
