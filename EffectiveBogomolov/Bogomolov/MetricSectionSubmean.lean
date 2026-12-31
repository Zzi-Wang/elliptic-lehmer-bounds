import Bogomolov.MetricUniformization
import Bogomolov.MetricSubmean

/-! Semipositivity in projective frames on the actual uniformization.
On any sufficiently small holomorphic disc, a nonvanishing homogeneous
section has subharmonic negative logarithmic norm. -/

open Filter Topology Metric Real MvPolynomial NumberField
namespace Bogomolov
noncomputable section

variable {I : Type*} [Fintype I] {m d : ℕ} {c : ℂ} {R : ℝ}

theorem QuarticLift.section_submean (Q : QuarticLift I ℂ m)
    {p : ℂ → I → ℂ} {γ : ℂ → Projectivization ℂ (I → ℂ)}
    (hp : ∀ i, AnalyticOnNhd ℂ (fun z => p z i) (closedBall c |R|)) (hR : 0 < R)
    (hv : ∀ z ∈ closedBall c |R|, Q.valid (p z))
    (hγ : ∀ z, ∀ h : z ∈ closedBall c |R|, γ z = Projectivization.mk ℂ (p z) (hv z h).1)
    {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (hne : ∀ z ∈ closedBall c |R|, eval (p z) s ≠ 0) :
    -Real.log (Q.sectionNorm complexValue d s (γ c)) ≤
      circleAverage (fun z => -Real.log (Q.sectionNorm complexValue d s (γ z))) c R := by
  let g (z : ℂ) := Q.green complexValue (p z)
  let u (z : ℂ) := eval (p z) s
  have he (z : ℂ) (hz : z ∈ closedBall c |R|) :
      -Real.log (Q.sectionNorm complexValue d s (γ z)) = d * g z - Real.log ‖u z‖ := by
    rw [hγ z hz,Q.sectionLog_mk complexValue hs (hv z hz) (hne z hz)]
    rfl
  have hu : AnalyticOnNhd ℂ u (closedBall c |R|) := metric_disc_polynomial hp s
  have hg : ContinuousOn g (closedBall c |R|) :=
    (Q.green_continuous complexValue continuous_norm).comp
      (continuousOn_pi.mpr fun i => (hp i).continuousOn) hv
  have hi : CircleIntegrable (fun z => (d:ℝ) * g z) c R :=
    ContinuousOn.circleIntegrable hR.le ((continuousOn_const.mul hg).mono
      (by rw [abs_of_pos hR]; exact sphere_subset_closedBall))
  have hj : CircleIntegrable (fun z => Real.log ‖u z‖) c R :=
    (hu.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hav := circleAverage_fun_smul (c := c) (R := R) (a := (d:ℝ)) (f := g)
  simp only [smul_eq_mul] at hav
  rw [he c (by simp),circleAverage_congr_sphere
    (f₂ := fun z => (d:ℝ)*g z - Real.log ‖u z‖)
    (fun z hz => he z (sphere_subset_closedBall hz)),
    circleAverage_fun_sub hi hj,hav,hu.circleAverage_log_norm_of_ne_zero hne]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Q.green_submean hp hR hv)
    (Nat.cast_nonneg d)) le_rfl

variable {A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [DecidableEq I] [AddCommGroup A] {P : A → I → F}
    {K : IntermediateField ℚ F} (D : ProjectiveMetricModel P K m)
    (H : PolarizedModel P) (v : InfinitePlace K)

theorem ProjectiveMetricModel.cover_lift {γ : ℂ → archTangent H v} (hγ : AnalyticAt ℂ γ c) :
    ∃ p : ℂ → I → ℂ, AnalyticAt ℂ p c ∧ ∀ᶠ z in 𝓝 c,
      ∃ h : p z ∈ D.cone v.embedding,
        (D.cover H v (γ z)).val = Projectivization.mk ℂ (p z) h.1 := by
  let U := archFiberModel H v
  obtain ⟨p,hp,he⟩ := (geoExp_holomorphic U (γ c)).comp hγ
  refine ⟨p,hp,?_⟩
  filter_upwards [he] with z hz
  obtain ⟨a,ha,he'⟩ := hz
  have hn : p z ≠ 0 := he'.symm ▸ smul_ne_zero ha (U.nonzero _)
  have h : (D.cover H v (γ z)).val = Projectivization.mk ℂ (p z) hn := by
    unfold ProjectiveMetricModel.cover
    rw [D.archHomeomorph_apply]
    exact ((Projectivization.mk_eq_mk_iff' ..).mpr ⟨a,he'.symm⟩).symm
  exact ⟨(D.mk_mem _ hn).mp (h ▸ (D.cover H v (γ z)).property),h⟩

theorem ProjectiveMetricModel.arch_submean {γ : ℂ → archTangent H v} (hγ : AnalyticAt ℂ γ c)
    {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (hne : eval (D.cover H v (γ c)).val.rep s ≠ 0) :
    let N := (D.lift.map v.embedding).sectionNorm complexValue d s
    ∃ ε > 0, ∀ R, 0 < R → R ≤ ε →
      -Real.log (N (D.cover H v (γ c))) ≤
        circleAverage (fun z => -Real.log (N (D.cover H v (γ z)))) c R := by
  obtain ⟨p,hp,he⟩ := D.cover_lift H v hγ
  obtain ⟨hc,hc'⟩ := he.self_of_nhds
  rw [hc'] at hne
  have hn := (s.continuous_eval.continuousAt.comp hp.continuousAt).eventually_ne
    ((geo_projective_nonzero hs hc.1).mp hne)
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hp.eventually_analyticAt.and he).and hn)
  refine ⟨ε,hε,fun t ht htε => ?_⟩
  have hts := closedBall_subset_closedBall (x := c) (show |t| ≤ ε by rwa [abs_of_pos ht])
  exact (D.lift.map v.embedding).section_submean
    (γ := fun z => (D.cover H v (γ z)).val) (p := p)
    (fun i _ hz => geo_analytic_coord (hb (hts hz)).1.1 i) ht
    (fun _ hz => D.valid _ (hb (hts hz)).1.2.choose)
    (fun _ hz => (hb (hts hz)).1.2.choose_spec) hs (fun _ hz => (hb (hts hz)).2)

end
end Bogomolov
