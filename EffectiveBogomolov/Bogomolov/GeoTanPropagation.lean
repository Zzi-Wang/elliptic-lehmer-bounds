import Bogomolov.GeoTanInverse

/-! Holomorphic propagation of all cone equations. Along an inverse
image of a tangent line, differentiation followed by multiplication
by a unit preserves the equations. Hence every restricted equation
has infinite order at the centre, and vanishes on the entire disk. -/
namespace Bogomolov
open Set Filter Module MvPolynomial Metric
open scoped Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
    {U : Ideal (MvPolynomial I ℂ)} {p : I → ℂ} {i : I} (N : GeoNormal U p i)

theorem GeoNormal.line_derivative {z : ℂ → I → ℂ} (hz : AnalyticAt ℂ z 0)
    {v : I → ℂ} (he : (geoPoly N.G ∘ z) =ᶠ[𝓝 0] (fun t => geoPoly N.G p + t • v))
    (f : MvPolynomial I ℂ) :
    (fun t => eval (z t) (N.liftDeriv v f)) =ᶠ[𝓝 0]
      (fun t => eval (z t) N.jac) * deriv (fun t => eval (z t) f) := by
  filter_upwards [hz.eventually_analyticAt,he.deriv] with t ht he'
  have hc := ht.differentiableAt.hasDerivAt
  rw [(geo_curve_poly hc N.G).deriv,(geo_curve_line _ v t).deriv] at he'
  rw [Pi.mul_apply,(geo_curve_eval hc f).deriv]
  exact N.liftDeriv_eval _ _ _ he' _

theorem GeoNormal.line_zero (hN : N.Stable) (hp : ∀ f ∈ U, eval p f = 0)
    {z : ℂ → I → ℂ} (hz : AnalyticAt ℂ z 0) (hc : z 0 = p)
    {v : I → ℂ} (hv : v ∈ geoAffineTangent U p)
    (he : (geoPoly N.G ∘ z) =ᶠ[𝓝 0] (fun t => geoPoly N.G p + t • v)) :
    ∀ f ∈ U, ∀ᶠ t in 𝓝 (0:ℂ), eval (z t) f = 0 := by
  let A := fun (f : MvPolynomial I ℂ) (t : ℂ) => eval (z t) f
  have ha (f) : AnalyticAt ℂ (A f) 0 := (geo_analytic_eval f (z 0)).comp hz
  have hj : analyticOrderAt (A N.jac) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by unfold A; rw [hc,N.jac_initial]; exact one_ne_zero))
  have hh (n : ℕ) (f) (hf : f ∈ U) : n ≤ analyticOrderAt (A f) 0 := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← analyticOrderAt_deriv_ge_iff (ha f) (by unfold A; rw [hc,hp _ hf])]
      have hd : analyticOrderAt (A (N.liftDeriv v f)) 0 =
          analyticOrderAt (A N.jac * deriv (A f)) 0 :=
        analyticOrderAt_congr (N.line_derivative hz he f)
      rw [analyticOrderAt_mul (ha N.jac) (ha f).deriv,hj,zero_add] at hd
      rw [← hd]
      exact ih _ (hN v hv _ hf)
  intro f hf
  exact analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr (fun n => hh n f hf))

theorem GeoNormal.inverse_cone (hN : N.Stable) (hp : ∀ f ∈ U, eval p f = 0) :
    ∀ᶠ v in 𝓝 (0 : I → ℂ), v ∈ geoAffineTangent U p →
      ∀ f ∈ U, eval (N.inverse (geoPoly N.G p + v)) f = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp N.inverse_analytic.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0 : I → ℂ) (half_pos hr)] with v hv
  rw [mem_ball,dist_zero_right] at hv
  intro ht f hf
  let L := fun t : ℂ => geoPoly N.G p + t • v
  let z := N.inverse ∘ L
  have hL (t : ℂ) : AnalyticAt ℂ L t :=
    analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have h0 : L 0 = geoPoly N.G p := by simp [L]
  have h1 : L 1 = geoPoly N.G p + v := by simp [L]
  have hz : AnalyticOnNhd ℂ z (ball (0:ℂ) 2) := by
    intro t h
    rw [mem_ball,dist_zero_right] at h
    refine (hb (y := L t) ?_).comp (hL _)
    rw [dist_eq_norm]
    change ‖geoPoly N.G p + t • v - geoPoly N.G p‖ < _
    rw [add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right h.le (norm_nonneg _)).trans_lt (by linarith)
  have hm : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have hc : z 0 = p := by simp only [z,Function.comp_apply,h0,N.inverse_center]
  have he : geoPoly N.G ∘ z =ᶠ[𝓝 (0:ℂ)] L := by
    have hl : Tendsto L (𝓝 0) (𝓝 (geoPoly N.G p)) := h0 ▸ (hL 0).continuousAt
    exact hl.eventually N.inverse_right
  have hz' := N.line_zero hN hp (hz 0 hm) hc ht he f hf
  have hA : AnalyticOnNhd ℂ (fun t => eval (z t) f) (ball (0:ℂ) 2) :=
    fun t h => (geo_analytic_eval f _).comp (hz t h)
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hm hz'
  have he' := heq (show (1:ℂ) ∈ ball (0:ℂ) 2 by rw [mem_ball,dist_zero_right,norm_one]; norm_num)
  simpa only [z,Function.comp_apply,h1,Pi.zero_apply] using he'

end
end Bogomolov
