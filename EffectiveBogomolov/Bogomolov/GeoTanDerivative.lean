import Bogomolov.GeoTanLiftChart
import Bogomolov.GeoTanTranslation

/-! The derivative of a normalized homogeneous representative and
the chart at the group origin. -/
namespace Bogomolov
open Set Filter Topology Module MvPolynomial TrivSqZeroExt
noncomputable section
variable {I A : Type*} [Fintype I]

theorem geoScale_derivative {p : ℂ → I → ℂ} {v : I → ℂ} {t : ℂ}
    (hp : HasDerivAt p v t) {i : I} (hi : p t i ≠ 0) (a : ℂ) :
    HasDerivAt (geoScale i a ∘ p) (a • normJet i (geoJet (p t) v)) t := by
  have h := ((hasDerivAt_const t a).div ((hasDerivAt_pi.mp hp) i) hi).smul hp
  have he : (a / p t i) • v + ((0*p t i - a*v i) / (p t i)^2) • p t =
      a • normJet i (geoJet (p t) v) := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,normJet,DualNumber.snd_mul,
      fst_inv,snd_inv,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    simp only [geoJet,fst_mk,snd_mk]
    ring
  rw [← he]
  exact h

variable [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ} (D : PolarizedModel P)

theorem geoOrigin_coord (u : geoLie D.toKummerPresentation) :
    (geoAmbientChart D 0).coord (P 0 (D.entry 0) • u.val) = u := by
  obtain ⟨hu,he⟩ := geoOriginJet_mem D.toKummerPresentation u.prop
  apply Subtype.ext
  rw [GeoChart.coord_val,GeoNormal.fixes _ _
    ((geoAffineTangent_jet (mem_univ 0)).mpr hu)]
  exact he

end
end Bogomolov
