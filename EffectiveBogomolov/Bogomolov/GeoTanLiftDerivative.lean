import Bogomolov.GeoTanDerivative

/-! The analytic and algebraic invariant velocities coincide. In
particular the derivative of the local lift to the covering space is
exactly the inclusion of the translated tangent space. -/
namespace Bogomolov
open Set Filter Topology Module MvPolynomial
noncomputable section
variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (H : KummerPresentation P) {x : A} {p : ℂ → I → ℂ} {q : ℂ → A} {v : I → ℂ}

theorem geoRep_shift_derivative (h0 : p 0 = P x) (hp : HasDerivAt p v 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, p t = b • P (q t)) :
    HasDerivAt (fun t => geoRep H 0 (q t-x))
      (P 0 (H.entry 0) • geoInvariant H x v) 0 := by
  let m := (GeoMap.ident P).back H x
  let g := geoPoly m.pol ∘ p
  have hm : m.Live x := (GeoMap.ident_live P x).back H
  obtain ⟨a,ha,ha'⟩ := hm
  have h₁ : g 0 = a • P 0 := by
    rw [show g 0 = geoPoly m.pol (p 0) from rfl,h0]
    simp only [id_eq,add_neg_cancel] at ha'
    exact ha'
  have hn : g 0 (H.entry 0) ≠ 0 := by
    rw [h₁,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero ha (H.entry_ne _)
  have hg : HasDerivAt g (geoDPoly m.pol (p 0) v) 0 := geo_curve_poly hp _
  have h' := geoScale_derivative hg hn (P 0 (H.entry 0))
  have hz : geoJet (g 0) (geoDPoly m.pol (p 0) v) = m.jet (geoJet (P x) v) := by
    funext j
    change (⟨eval (p 0) (m.pol j),geoDeriv (p 0) (m.pol j) v⟩ : DualNumber ℂ) =
      aeval (geoJet (P x) v) (m.pol j)
    rw [h0,geoDeriv_eval]
  rw [hz] at h'
  refine h'.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t => g t (H.entry 0)) 0 :=
    (continuous_apply _).continuousAt.comp hg.continuousAt
  filter_upwards [he,hc.eventually_ne hn] with t ht ht'
  obtain ⟨c,hc'⟩ := ht
  obtain ⟨d,hd⟩ := m.represents (q t)
  have hgt : g t = (c^m.deg*d) • P (q t-x) := by
    funext j
    change eval (p t) (m.pol j) = _
    rw [hc',(m.hom j).eval_smul,mul_smul,sub_eq_add_neg]
    exact congrArg (c^m.deg * ·) (congrFun hd j)
  have hne : c^m.deg*d ≠ 0 := by
    intro h
    rw [hgt,h,zero_smul] at ht'
    exact ht' rfl
  rw [Function.comp_apply,hgt,geoScale_smul _ _ _ hne]
  rfl

variable [DecidableEq I] (D : PolarizedModel P)

theorem geoVec_shift_derivative (h0 : p 0 = P x) (hp : HasDerivAt p v 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, p t = b • P (q t))
    {u : geoLie D.toKummerPresentation} (hu : geoInvariant D.toKummerPresentation x v = u.val) :
    HasDerivAt (fun t => geoVec D (q t-x)) u 0 := by
  have h := geoRep_shift_derivative D.toKummerPresentation h0 hp he
  rw [hu] at h
  have hm := (geoAmbientChart D 0).coord.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  have h' : (geoAmbientChart D 0).coord.toContinuousLinearMap
      (P 0 (D.entry 0) • u.val) = u := geoOrigin_coord D _
  rw [h'] at hm
  exact hm

theorem geoLog_shift_derivative (h0 : p 0 = P x) (hp : HasDerivAt p v 0)
    (hq : q 0 = x) (he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, p t = b • P (q t))
    {u : geoLie D.toKummerPresentation} (hu : geoInvariant D.toKummerPresentation x v = u.val) :
    HasDerivAt (fun t => geoLog D (q t-x)) u 0 := by
  have h := geoVec_shift_derivative D h0 hp he hu
  exact (geoLogChart_strict D).hasFDerivAt.comp_hasDerivAt_of_eq _ h
    (by rw [hq,sub_self,geoVec_zero])

variable {S : Set A} (C : GeoChart D.toKummerPresentation S x)

def GeoChart.inclusion : geoTangent D.toKummerPresentation S x →L[ℂ]
    geoLie D.toKummerPresentation :=
  (Submodule.inclusion (geoTangent_le _ C.point)).toContinuousLinearMap

theorem GeoChart.inLie_curve (u : geoTangent D.toKummerPresentation S x) :
    HasDerivAt (fun t : ℂ => C.inLie D (t • u)) (C.inclusion D u) 0 := by
  have ht : HasDerivAt (fun t : ℂ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const u
  have hp := C.param_strict.hasFDerivAt.comp_hasDerivAt_of_eq _ ht (by rw [zero_smul])
  have h0 : (C.param ∘ (fun t : ℂ => t • u)) 0 = P x := by
    rw [Function.comp_apply,zero_smul,C.param_zero]
  have hq : (C.pointMap ∘ (fun t : ℂ => t • u)) 0 = x := by
    rw [Function.comp_apply,zero_smul,C.point_center D]
  have ht' := ht.continuousAt.tendsto
  rw [zero_smul] at ht'
  refine geoLog_shift_derivative D h0 hp hq ?_ (C.lift_velocity _)
  filter_upwards [ht'.eventually C.point_rep] with t h
  obtain ⟨b,_,hb⟩ := h
  exact ⟨b,hb⟩

theorem GeoChart.inLie_derivative :
    HasStrictFDerivAt (C.inLie D) (C.inclusion D) 0 := by
  have ha := (C.inLie_analytic D).hasStrictFDerivAt
  have he : fderiv ℂ (C.inLie D) 0 = C.inclusion D := by
    apply ContinuousLinearMap.ext
    intro u
    have ht : HasDerivAt (fun t : ℂ => t • u) u 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const u
    exact (ha.hasFDerivAt.comp_hasDerivAt_of_eq _ ht (by rw [zero_smul])).unique
      (C.inLie_curve D u)
  rwa [he] at ha

end
end Bogomolov
