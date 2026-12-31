import Bogomolov.GeoTanUniformization

/-! A holomorphic local logarithm at the origin of the complex group.
Both local inverse identities are equations on the actual point space. -/
namespace Bogomolov
open Filter Set Topology Module
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)

def geoVec : A → geoLie D.toKummerPresentation := (geoAmbientChart D 0).vectorMap

theorem geoVec_zero : geoVec D 0 = 0 := (geoAmbientChart D 0).vector_center

def geoExpChart : geoLie D.toKummerPresentation → geoLie D.toKummerPresentation := geoVec D ∘ geoExp D

theorem geoExpChart_zero : geoExpChart D 0 = 0 := by
  rw [geoExpChart,Function.comp_apply,map_zero,geoVec_zero]

theorem geoExpChart_strict :
    HasStrictFDerivAt (geoExpChart D)
      (ContinuousLinearEquiv.refl ℂ (geoLie D.toKummerPresentation) :
        (geoLie D.toKummerPresentation) →L[ℂ] (geoLie D.toKummerPresentation)) 0 := by
  have hd : HasFDerivAt (geoExpChart D) (ContinuousLinearMap.id ℂ _) 0 := geoExp_derivative D
  have ha : AnalyticAt ℂ (geoExpChart D) 0 := geoExp_analytic D
  have h := ha.hasStrictFDerivAt
  rw [hd.fderiv] at h
  exact h

def geoLogChart :=
  (geoExpChart_strict D).localInverse (geoExpChart D)
    (ContinuousLinearEquiv.refl ℂ (geoLie D.toKummerPresentation)) 0

theorem geoLogChart_left : ∀ᶠ x in 𝓝 0, geoLogChart D (geoExpChart D x) = x :=
  (geoExpChart_strict D).eventually_left_inverse

theorem geoLogChart_zero : geoLogChart D 0 = 0 := by
  have h := (geoLogChart_left D).self_of_nhds
  rwa [geoExpChart_zero] at h

theorem geoLogChart_right : ∀ᶠ x in 𝓝 0, geoExpChart D (geoLogChart D x) = x := by
  have h := (geoExpChart_strict D).eventually_right_inverse
  rw [geoExpChart_zero] at h
  exact h

theorem geoLogChart_strict :
    HasStrictFDerivAt (geoLogChart D) (ContinuousLinearMap.id ℂ _) 0 := by
  have h := (geoExpChart_strict D).to_localInverse
  rw [geoExpChart_zero] at h
  exact h

theorem geoLogChart_analytic : AnalyticAt ℂ (geoLogChart D) 0 := by
  let e := (geoExpChart_strict D).toOpenPartialHomeomorph (geoExpChart D)
  have hc : e.symm 0 = 0 := geoLogChart_zero D
  have he : geoExpChart D 0 ∈ e.target :=
    (geoExpChart_strict D).image_mem_toOpenPartialHomeomorph_target
  rw [geoExpChart_zero] at he
  refine e.analyticAt_symm (i := ContinuousLinearEquiv.refl ℂ _) he ?_ ?_
  · rw [hc]
    exact geoExp_analytic D
  · rw [hc]
    exact (geoExpChart_strict D).hasFDerivAt.fderiv

def geoLog := geoLogChart D ∘ geoVec D

theorem geoLog_zero : geoLog D 0 = 0 := by
  rw [geoLog,Function.comp_apply,geoVec_zero,geoLogChart_zero]

theorem geoLog_continuous :
    @ContinuousAt _ _ (geoTopology D.toKummerPresentation) _ (geoLog D) 0 := by
  let _ := geoTopology D.toKummerPresentation
  let C := geoAmbientChart D 0
  have h : ContinuousAt (geoLogChart D) (C.vectorMap 0) := by
    rw [C.vector_center]
    exact (geoLogChart_analytic D).continuousAt
  exact h.comp (f := C.vectorMap) C.vector_continuous

theorem geoLog_exp : ∀ᶠ v in 𝓝 0, geoLog D (geoExp D v) = v := geoLogChart_left D

theorem geoExp_log :
    ∀ᶠ a in @nhds _ (geoTopology D.toKummerPresentation) 0, geoExp D (geoLog D a) = a := by
  let _ := geoTopology D.toKummerPresentation
  let C := geoAmbientChart D 0
  have ht := C.vector_continuous.tendsto
  have hg := (geoLog_continuous D).tendsto
  have he := ((geoExp_continuous D).continuousAt (x := 0)).tendsto
  rw [C.vector_center] at ht
  rw [geoLog_zero] at hg
  rw [map_zero] at he
  filter_upwards [ht.eventually (geoLogChart_right D),C.point_vector D,
    (he.comp hg).eventually (C.point_vector D)] with a ha hh hp
  have h : C.vectorMap (geoExp D (geoLog D a)) = C.vectorMap a := ha
  exact (hp (mem_univ _)).symm.trans ((congrArg C.pointMap h).trans (hh (mem_univ _)))

end
end Bogomolov
