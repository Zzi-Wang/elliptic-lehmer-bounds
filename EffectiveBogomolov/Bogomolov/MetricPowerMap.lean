import Bogomolov.MetricPowerGreen
import Bogomolov.MetricTangentMap
import Bogomolov.GeoTanAnalyticRep

/-! An isomorphism of complex universal covers for a graph embedding,
and its local frame expressed in the coordinates of the original model. -/

open Set Filter Topology Module
namespace Bogomolov
noncomputable section

variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {R : A → J → ℂ} (H : PolarizedModel P)
    {a b d : ℕ} (u : GeoAlgebraicEnd P)

theorem metricSeries_analytic (h : RegularSeries P R d) (hr : R 0 ≠ 0) :
    MetricAnalyticAtZero H R (AddMonoidHom.id A) := by
  obtain ⟨p,c,hp,hc,he⟩ := metricSeries_chart h 0
  have h₀ : formsEval p (P 0) = c 0 • R 0 := funext (he 0)
  exact metricAlgebraic_analytic H _ ⟨d,p,hp,by rw [h₀]; exact smul_ne_zero hc hr,
    fun x => ⟨c x,funext (he x)⟩⟩

theorem metricEndPower_equiv (ha : 0 < a) (hb : 0 < b) :
    ∃ L : geoLie H.toKummerPresentation ≃L[ℂ]
        geoLie (metricEndModel H u ha hb).toKummerPresentation,
      ∀ z, geoExp (metricEndModel H u ha hb) (L z) = geoExp H z := by
  let G := metricEndModel H u ha hb
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  have h₁ := (h.power a).diagonal ((RegularSeries.refl P).power b)
  have h₂ := (metricSeries_inverse hb H.nonzero).pad
    (Q := seriesPower (P ∘ u.toAddMonoidHom) a) (fun x => veronese_ne _ (H.nonzero _))
  exact metricTangentMap_equivalence H G (AddEquiv.refl A)
    (metricSeries_analytic H h₁ (G.nonzero 0)) (metricSeries_analytic G h₂ (H.nonzero 0))

def metricEndFrame (a b : ℕ) (z : geoLie H.toKummerPresentation) :=
  boxCoords (veronese a (metricOriginFrame H (geoRepEnd H u z)))
    (veronese b (metricOriginFrame H z))

theorem metricEndFrame_analytic (a b : ℕ) : AnalyticAt ℂ (metricEndFrame H u a b) 0 := by
  let U := LinearMap.toContinuousLinearMap (geoRepEnd H u)
  have h₀ := (metricOriginFrame_spec H).1
  have h₁ := geo_veronese_analytic (h₀.comp_of_eq (U.analyticAt 0) (map_zero _)) a
  have h₂ := geo_veronese_analytic h₀ b
  exact analyticAt_pi_iff.mpr fun k => (geo_analytic_coord h₁ k.1).fun_mul
    (geo_analytic_coord h₂ k.2)

theorem metricEndFrame_scale (a b : ℕ) :
    ∀ᶠ z in 𝓝 0, ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧
      metricEndFrame H u a b z = boxCoords
        (veronese a (s • P (u.toAddMonoidHom (geoExp H z))))
        (veronese b (t • P (geoExp H z))) := by
  let U := LinearMap.toContinuousLinearMap (geoRepEnd H u)
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa using (U.continuous.continuousAt (x := 0)).tendsto
  have h₀ := (metricOriginFrame_spec H).2
  filter_upwards [ht.eventually h₀,h₀] with z hz hz'
  obtain ⟨s,hs,he⟩ := hz
  obtain ⟨t,ht,he'⟩ := hz'
  refine ⟨s,t,hs,ht,?_⟩
  change metricOriginFrame H (geoRepEnd H u z) = s • P (geoExp H (geoRepEnd H u z)) at he
  rw [metricEndFrame,he,he',geoRepEnd_spec]

theorem metricEndFrame_spec (G : PolarizedModel (metricEndPower u a b))
    (L : geoLie H.toKummerPresentation ≃L[ℂ] geoLie G.toKummerPresentation)
    (hL : ∀ z, geoExp G (L z) = geoExp H z) :
    metricFrame (metricEndPower u a b) (geoExp G) (metricEndFrame H u a b ∘ L.symm) 0 := by
  refine ⟨(metricEndFrame_analytic H u a b).comp_of_eq (L.symm.analyticAt 0) (map_zero _),?_⟩
  have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using (L.symm.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (metricEndFrame_scale H u a b)] with z hz
  obtain ⟨s,t,hs,ht,he⟩ := hz
  refine ⟨s^a*t^b,mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht),?_⟩
  rw [Function.comp_apply,he,veronese_scalar,veronese_scalar,boxCoords_scale,← hL,L.apply_symm_apply]
  rfl

end
end Bogomolov
