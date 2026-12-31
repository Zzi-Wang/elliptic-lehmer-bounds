import Bogomolov.GeoTanChart

/-! The holomorphic parametrization gives all nearby normalized complex
points, has the prescribed invariant derivative, and satisfies the
entire homogeneous ideal simultaneously. -/
namespace Bogomolov
open Set Filter MvPolynomial Module
open scoped Topology
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {S : Set A} {x : A} {H : KummerPresentation P}
    (C : GeoChart H S x)

theorem GeoChart.normal_center : geoPoly C.normal.G (P x) = P x := by
  rw [C.normal.coincide _ (fun _ hf => locus_eval P hf C.point),
    C.normal.fixes _ (geoAffineTangent_radial C.point)]

def GeoChart.param (v : geoTangent H S x) := C.normal.inverse (P x + C.lift v)

theorem GeoChart.param_zero : C.param 0 = P x := by
  rw [GeoChart.param,map_zero,add_zero]
  have h := C.normal.inverse_center
  rwa [C.normal_center] at h

theorem GeoChart.param_analytic : AnalyticAt ℂ C.param 0 := by
  have h := C.normal.inverse_analytic
  have he : geoPoly C.normal.G (P x) = P x + C.lift 0 := by
    rw [C.normal_center,map_zero,add_zero]
  rw [he] at h
  exact h.comp (f := fun v => P x + C.lift v) (analyticAt_const.fun_add (C.lift.toContinuousLinearMap.analyticAt _))

theorem GeoChart.param_strict :
    HasStrictFDerivAt C.param C.lift.toContinuousLinearMap 0 := by
  have h := C.normal.inverse_strict
  have he : geoPoly C.normal.G (P x) = P x + C.lift 0 := by
    rw [C.normal_center,map_zero,add_zero]
  rw [he] at h
  exact h.comp 0 (C.lift.toContinuousLinearMap.hasStrictFDerivAt.const_add (P x))

theorem GeoChart.param_velocity (u : geoTangent H S x) :
    geoInvariant H x (fderiv ℂ C.param 0 u) = u.val := by
  rw [C.param_strict.hasFDerivAt.fderiv]
  exact C.lift_velocity u

theorem GeoChart.param_equations :
    ∀ᶠ v in 𝓝 (0 : geoTangent H S x), ∀ f ∈ locusIdeal P S, eval (C.param v) f = 0 := by
  have h := C.normal.inverse_cone C.stable (fun _ hf => locus_eval P hf C.point)
  rw [C.normal_center] at h
  have hl : Tendsto C.lift (𝓝 0) (𝓝 0) := by
    simpa using C.lift.continuous_of_finiteDimensional.continuousAt (x := 0)
      |>.tendsto
  exact (hl.eventually h).mono fun v hv => hv (C.lift_mem v)

theorem GeoChart.param_project :
    ∀ᶠ v in 𝓝 (0 : geoTangent H S x), C.normal.π (C.param v) = P x + C.lift v := by
  have h := C.normal.inverse_right
  rw [C.normal_center] at h
  have hl : Tendsto (fun v => P x + C.lift v) (𝓝 0) (𝓝 (P x)) := by
    have hf : Continuous (fun v => P x + C.lift v) :=
      continuous_const.add C.lift.continuous_of_finiteDimensional
    simpa using (hf.continuousAt (x := 0)).tendsto
  filter_upwards [C.param_equations,hl.eventually h] with v hv hv'
  rw [← C.normal.coincide _ hv]
  exact hv'

theorem GeoChart.param_pivot :
    ∀ᶠ v in 𝓝 (0 : geoTangent H S x), C.param v (H.entry x) = P x (H.entry x) := by
  filter_upwards [C.param_project] with v hv
  rw [← C.normal.pivot (C.param v),hv,Pi.add_apply,C.lift_pivot,add_zero]

theorem GeoChart.coord_param :
    ∀ᶠ v in 𝓝 (0 : geoTangent H S x), C.coord (C.param v) = v := by
  filter_upwards [C.param_project] with v hv
  apply Subtype.ext
  rw [C.coord_val,hv,map_add,C.lift_velocity]
  have h : geoInvariant H x (P x) = 0 := by simpa using geoInvariant_radial H x 1
  rw [h,zero_add]

theorem GeoChart.param_coord :
    ∀ᶠ z in 𝓝 (P x), (∀ f ∈ locusIdeal P S, eval z f = 0) →
      z (H.entry x) = P x (H.entry x) → C.param (C.coord z) = z := by
  filter_upwards [C.normal.inverse_left] with z hz
  intro he hi
  rwa [GeoChart.param,C.lift_coord hi,← C.normal.coincide _ he]

end
end Bogomolov
