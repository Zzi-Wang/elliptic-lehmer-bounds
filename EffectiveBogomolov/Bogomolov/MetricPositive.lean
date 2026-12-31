import Bogomolov.MetricPeak

/-! Strict positivity of the translation-invariant canonical curvature.
If a complex direction had nonpositive Levi value, the local minimum
principle at the peak of a degree-one section would force the covering
map to be constant on a small disc in that direction. -/

open Filter Topology InnerProductSpace MvPolynomial
open scoped Laplacian ContDiff
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

theorem metric_disc_constant {a u : geoLie H.toKummerPresentation}
    (he : ∀ᶠ t : ℂ in 𝓝 0, geoExp H (a + t • u) = geoExp H a) : u = 0 := by
  let _ := geoTopology H.toKummerPresentation
  obtain ⟨e,ha,h⟩ := (geoExp_covering H).isLocalHomeomorph a
  have ht : Tendsto (fun t : ℂ => a + t • u) (𝓝 0) (𝓝 a) := by
    simpa using (metric_affine_analytic a u 0).continuousAt.tendsto
  have hm := ht.eventually (e.open_source.eventually_mem ha)
  have hu : ∀ᶠ t : ℂ in 𝓝 0, t • u = 0 := by
    filter_upwards [hm,he] with t h₁ h₂
    rw [h] at h₂
    exact add_left_cancel ((e.injOn h₁ ha h₂).trans (add_zero _).symm)
  have hn : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨t,ht',ht''⟩ := (hn.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact (smul_eq_zero.mp ht'').resolve_left ht'

variable (hQ : Q.represents P)
include hQ

theorem metric_disc_rigidity {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous 1)
    (a u : geoLie H.toKummerPresentation)
    (ha : 0 < metricLocalSection H Q s 1 a)
    (hm : ∀ b, metricLocalSection H Q s 1 b ≤ metricLocalSection H Q s 1 a)
    (hu : canonicalLevi H Q u u ≤ 0) :
    ∀ᶠ t : ℂ in 𝓝 0, metricLocalSection H Q s 1 (a+t • u) = metricLocalSection H Q s 1 a := by
  let p (z : ℂ) := a + z • u
  let f := fun z => metricPotential H Q s 1 (p z)
  have hp : p 0 = a := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 a) := hp ▸ (metric_affine_analytic a u 0).continuousAt.tendsto
  have hn := (metricLocalSection_nonzero H Q hQ hs a).mp ha
  have hv := ht.eventually (metric_nonzero_near H hs hn)
  have hd : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 f z ∧ Δ f z =
      2*Real.pi*((↑(1:ℕ):ℝ)*canonicalLevi H Q u u) := by
    filter_upwards [hv] with z hz
    refine ⟨?_,metricPotential_laplacian H Q hQ hs a u hz⟩
    have hc : ContDiffAt ℝ 2 p z :=
      ((metric_affine_analytic a u z).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact ((metricPotential_smooth H Q hQ hs hz).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp z hc
  have hl : IsLocalMin f 0 := by
    filter_upwards [hv] with z hz
    change -Real.log (metricLocalSection H Q s 1 (p 0)) ≤
      -Real.log (metricLocalSection H Q s 1 (p z))
    rw [hp]
    exact neg_le_neg (Real.log_le_log ((metricLocalSection_nonzero H Q hQ hs _).mpr hz) (hm _))
  have hc := metric_minimum_rigidity hd hl
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using hu))
  filter_upwards [hv,hc] with z hz he
  unfold f metricPotential at he
  rw [hp,neg_inj] at he
  exact Real.log_injOn_pos ((metricLocalSection_nonzero H Q hQ hs _).mpr hz) ha he

theorem canonicalLevi_pos (u : geoLie H.toKummerPresentation) (hu : u ≠ 0) :
    0 < canonicalLevi H Q u u := by
  by_contra! h
  obtain ⟨s,hs,x,hx,he⟩ := metric_peak_section H Q hQ
  obtain ⟨a,rfl⟩ := geoExp_surjective H x
  have hd := metric_disc_rigidity H Q hQ hs a u hx (fun b => (he (geoExp H b)).1) h
  exact hu (metric_disc_constant H (a := a)
    (hd.mono fun t ht => (he (geoExp H (a+t • u))).2 ht))

end
end Bogomolov
