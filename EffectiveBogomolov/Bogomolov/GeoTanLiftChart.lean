import Bogomolov.GeoTanLog

/-! Local holomorphic charts on the full inverse image under the
exponential. They parametrize the entire lifted variety near each
regular point, including when several translates of a chart occur. -/
namespace Bogomolov
open Filter Set Topology Module
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) {S : Set A} {x : A}
    (C : GeoChart D.toKummerPresentation S x)

def GeoChart.inLie (u : geoTangent D.toKummerPresentation S x) :=
  geoLog D (C.pointMap u - x)

theorem GeoChart.inLie_zero : C.inLie D 0 = 0 := by
  rw [GeoChart.inLie,C.point_center D,sub_self,geoLog_zero]

theorem GeoChart.inLie_analytic : AnalyticAt ℂ (C.inLie D) 0 := by
  let f := fun u => C.pointMap u - x
  have h0 : f 0 = 0 := by simp only [f,C.point_center D,sub_self]
  have hf : GeoHolomorphic P f 0 :=
    C.point_holomorphic.sub D.toKummerPresentation (geo_holomorphic_const P _ _)
  have hi : P (f 0) (D.entry 0) ≠ 0 := by rw [h0]; exact D.entry_ne _
  have ha : AnalyticAt ℂ (geoVec D ∘ f) 0 :=
    (geoAmbientChart D 0).vector_holomorphic hf hi
  exact (geoLogChart_analytic D).comp_of_eq ha (by rw [C.point_center D,sub_self,geoVec_zero])

theorem GeoChart.exp_inLie :
    ∀ᶠ u in 𝓝 0, geoExp D (C.inLie D u) = C.pointMap u - x := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  have ht := (C.point_continuous.self_of_nhds.sub (continuousAt_const (y := x))).tendsto
  rw [Pi.sub_apply,C.point_center D,sub_self] at ht
  exact ht.eventually (geoExp_log D)

theorem GeoChart.inLie_lift_mem (hs : @IsClosed _ (zariski P) S)
    {a : geoLie D.toKummerPresentation} (ha : geoExp D a = x) :
    ∀ᶠ u in 𝓝 0, geoExp D (a + C.inLie D u) ∈ S := by
  filter_upwards [C.exp_inLie D,C.point_mem hs] with u hu hm
  rw [map_add,ha,hu,add_sub_cancel]
  exact hm

theorem GeoChart.inLie_vector :
    ∀ᶠ v in 𝓝 0, x + geoExp D v ∈ S →
      C.inLie D (C.vectorMap (x + geoExp D v)) = v := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  have ht : Tendsto (fun v => x + geoExp D v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun v => x + geoExp D v) := continuous_const.add (geoExp_continuous D)
    simpa only [map_zero,add_zero] using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (C.point_vector D),geoLog_exp D] with v hv hl
  intro h
  rw [GeoChart.inLie,hv h,add_sub_cancel_left,hl]

end
end Bogomolov
