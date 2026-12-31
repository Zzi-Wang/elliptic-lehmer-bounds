import Bogomolov.MetricPowerLevi
import Bogomolov.MetricVolumeRatio
import Bogomolov.GeoTanRealEnd

/-! Change of coordinates from a given real orthonormal frame of the
canonical Levi form to one for a graph polarization. The lattice and
all subvarieties correspond under this change. -/

open Set Module MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    {a b m k : ℕ} (u : GeoAlgebraicEnd P) (Q : QuarticLift I ℂ m)
    (D : QuarticLift ((Fin a → I) × (Fin b → I)) ℂ k)
    (hQ : Q.represents P) (hD : D.rigid (metricEndPower u a b))
    (ha : 0 < a) (hb : 0 < b)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)

include hQ hD he in
theorem metricEndPower_coordinates :
    let G := metricEndModel H u ha hb
    let U := geoConjEnd e (geoRepEnd H u)
    ∃ (e' : geoLie G.toKummerPresentation ≃ₗ[ℝ] archEuclidean P)
      (L : E ≃L[ℝ] archEuclidean P),
      (∀ x y, ⟪e' x,e' y⟫ = canonicalLevi G D x y) ∧
      (∀ x, geoUniform G e' (L x) = geoUniform H e x) ∧
      (∀ x y, ⟪L x,L y⟫ = a * ⟪U x,U y⟫ + b * ⟪x,y⟫) := by
  intro G U
  have hd : ambientDim (metricEndPower u a b) = ambientDim P :=
    metricEndPower_dimension H u ha hb H.integral
  obtain ⟨e',he'⟩ := canonicalRealCoordinates G D hD.1 (congrArg (2*·) hd)
  obtain ⟨T,hT⟩ := metricEndPower_equiv H u ha hb
  let L := (e.symm.trans ((T.toLinearEquiv.restrictScalars ℝ).trans e')).toContinuousLinearEquiv
  have hL (x) : L x = e' (T (e.symm x)) := rfl
  refine ⟨e',L,he',fun x => ?_,fun x y => ?_⟩
  · rw [hL,geoUniform_apply,e'.symm_apply_apply,hT,geoUniform_apply]
  · rw [hL,hL,he',metricEndPower_Levi H u Q D hQ hD ha hb G T hT,← he,← he,
      e.apply_symm_apply,e.apply_symm_apply]
    rfl

variable [MeasurableSpace E] [BorelSpace E]

include hQ hD he in
theorem metricEndPower_volume :
    let G := metricEndModel H u ha hb
    let U := geoConjEnd e (geoRepEnd H u)
    ∃ (e' : geoLie G.toKummerPresentation ≃ₗ[ℝ] archEuclidean P),
      (∀ x y, ⟪e' x,e' y⟫ = canonicalLevi G D x y) ∧
      LinearMap.det ((a:ℝ) • (LinearMap.adjoint U * U) + (b:ℝ) • (1 : Module.End ℝ E)) =
        (geoMass G e' univ / geoMass H e univ)^2 := by
  intro G U
  obtain ⟨e',L,he',hL,h⟩ := metricEndPower_coordinates H u Q D hQ hD ha hb e he
  refine ⟨e',he',metricChange_determinant H G e e' L (fun x => ?_) _ (fun x y => ?_)⟩
  · rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,hL]
  · rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,mul_apply_eq_comp,one_apply_eq_self,
      LinearMap.adjoint_inner_right]
    exact (h x y).symm

end
end Bogomolov
