import Bogomolov.MetricAnalyticLift
import Bogomolov.MetricDefect

/-! Functorial lifts to the complex Lie spaces for maps locally given
by homogeneous coordinates. The polynomial description is needed only
near the identity, so distinct projective polarizations are allowed. -/

open Set Filter Topology Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J K A B C : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {P : A → I → ℂ} {Q : B → J → ℂ} {R : C → K → ℂ}
    (H : PolarizedModel P) (G : PolarizedModel Q) (D : PolarizedModel R)
    (f : A →+ B) (g : B →+ C)

def MetricAnalyticAtZero (Q : B → J → ℂ) (f : A →+ B) : Prop :=
  GeoHolomorphic Q (f ∘ geoExp H) 0

def metricTangentMap :
    geoLie H.toKummerPresentation →L[ℂ] geoLie G.toKummerPresentation :=
  metricAnalyticLift G (f.comp (geoExp H))

theorem metricTangentMap_exp (hf : MetricAnalyticAtZero H Q f)
    (x : geoLie H.toKummerPresentation) :
    geoExp G (metricTangentMap H G f x) = f (geoExp H x) :=
  metricAnalyticLift_exp G (f.comp (geoExp H)) hf x

theorem metricTangentMap_unique
    (L : geoLie H.toKummerPresentation →L[ℂ] geoLie G.toKummerPresentation)
    (hL : ∀ x, geoExp G (L x) = f (geoExp H x)) : metricTangentMap H G f = L :=
  metricAnalyticLift_unique G (f.comp (geoExp H)) L hL

theorem metricTangentMap_id :
    metricTangentMap H H (AddMonoidHom.id A) = ContinuousLinearMap.id ℂ _ :=
  metricTangentMap_unique H H _ _ fun _ => rfl

theorem metricTangentMap_add (f' : A →+ B) (hf : MetricAnalyticAtZero H Q f)
    (hf' : MetricAnalyticAtZero H Q f') :
    metricTangentMap H G (f + f') = metricTangentMap H G f + metricTangentMap H G f' := by
  apply metricTangentMap_unique
  intro x
  change geoExp G (metricTangentMap H G f x + metricTangentMap H G f' x) = _
  rw [map_add,metricTangentMap_exp H G f hf,
    metricTangentMap_exp H G f' hf',AddMonoidHom.add_apply]

theorem metricTangentMap_comp (hf : MetricAnalyticAtZero H Q f)
    (hg : MetricAnalyticAtZero G R g) :
    metricTangentMap H D (g.comp f) = (metricTangentMap G D g).comp (metricTangentMap H G f) := by
  apply metricTangentMap_unique
  intro x
  rw [ContinuousLinearMap.comp_apply,metricTangentMap_exp G D g hg,
    metricTangentMap_exp H G f hf,AddMonoidHom.comp_apply]

theorem metricTangentMap_equivalence (u : A ≃+ B)
    (hu : MetricAnalyticAtZero H Q u.toAddMonoidHom)
    (hv : MetricAnalyticAtZero G P u.symm.toAddMonoidHom) :
    ∃ L : geoLie H.toKummerPresentation ≃L[ℂ] geoLie G.toKummerPresentation,
      ∀ x, geoExp G (L x) = u (geoExp H x) := by
  let L := metricTangentMap H G u.toAddMonoidHom
  let M := metricTangentMap G H u.symm.toAddMonoidHom
  have hL (x) : geoExp G (L x) = u (geoExp H x) :=
    metricTangentMap_exp H G _ hu x
  have hM (x) : geoExp H (M x) = u.symm (geoExp G x) :=
    metricTangentMap_exp G H _ hv x
  have h₁ : M.comp L = ContinuousLinearMap.id ℂ _ := by
    rw [← metricTangentMap_id]
    symm
    exact metricTangentMap_unique H H _ _ fun x => by
      rw [ContinuousLinearMap.comp_apply,hM,hL,u.symm_apply_apply,AddMonoidHom.id_apply]
  have h₂ : L.comp M = ContinuousLinearMap.id ℂ _ := by
    rw [← metricTangentMap_id]
    symm
    exact metricTangentMap_unique G G _ _ fun x => by
      rw [ContinuousLinearMap.comp_apply,hL,hM,u.apply_symm_apply,AddMonoidHom.id_apply]
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap L M h₂ h₁,hL⟩

def MetricAlgebraicAtZero (P : A → I → ℂ) (Q : B → J → ℂ) (f : A →+ B) : Prop :=
  ∃ (d : ℕ) (p : J → MvPolynomial I ℂ), (∀ j, (p j).IsHomogeneous d) ∧
    formsEval p (P 0) ≠ 0 ∧ ∀ a, ∃ c : ℂ, formsEval p (P a) = c • Q (f a)

omit [DecidableEq J] in
theorem metricAlgebraic_analytic (hf : MetricAlgebraicAtZero P Q f) :
    MetricAnalyticAtZero H Q f := by
  obtain ⟨d,p,hp,h₀,h⟩ := hf
  obtain ⟨u,hu,he⟩ := geoExp_holomorphic_zero H
  let v := formsEval p ∘ u
  have hv : AnalyticAt ℂ v 0 := analyticAt_pi_iff.mpr fun i =>
    metric_analytic_poly (fun j => geo_analytic_coord hu j) (p i)
  have hn : v 0 ≠ 0 := by
    obtain ⟨c,hc,h'⟩ := he.self_of_nhds
    rw [show v 0 = formsEval p (u 0) from rfl,h',map_zero,formsEval_scale hp]
    exact smul_ne_zero (pow_ne_zero _ hc) h₀
  refine ⟨v,hv,?_⟩
  filter_upwards [he,hv.continuousAt.eventually_ne hn] with x hx hn'
  obtain ⟨b,hb,hx'⟩ := hx
  obtain ⟨c,hc⟩ := h (geoExp H x)
  have hz : v x = (b^d*c) • Q (f (geoExp H x)) := by
    rw [show v x = formsEval p (u x) from rfl,hx',formsEval_scale hp,hc,mul_smul]
  exact ⟨_,fun h₀' => hn' (by rw [hz,h₀',zero_smul]),hz⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem RigidHom.algebraicAtZero {d : ℕ} (R : RigidHom P Q f d) (hQ : Q 0 ≠ 0) :
    MetricAlgebraicAtZero P Q f := by
  refine ⟨d,R.forms,R.homogeneous,by rw [R.origin]; exact hQ,fun a => ?_⟩
  obtain ⟨c,_,hc⟩ := R.image a
  exact ⟨c,hc⟩

end
end Bogomolov
