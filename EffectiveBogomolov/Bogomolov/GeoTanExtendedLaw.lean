import Bogomolov.GeoTanDescent

/-! The base-changed projective group retains the closed image,
injectivity on projective points and quadratic Segre formulas. -/
namespace Bogomolov
open Filter MvPolynomial Set
noncomputable section
variable {Y A I F L : Type*} [Field F] [Field L] {σ : F →+* L} {l : Ultrafilter Y}
    (E : GeoExtension σ l) [AddCommGroup A] {P : A → I → F}
    (H : KummerPresentation P) [Finite I]

theorem GeoExtension.form_value (x : E.points H) {f : MvPolynomial I F} {n : ℕ}
    (hf : f.IsHomogeneous n) :
    eval (E.coords H x) (MvPolynomial.map σ f) = 0 ↔
      Germ.LiftPred (fun z => eval (P z) f = 0) x.val := by
  obtain ⟨a,ha,he⟩ := E.coords_over H x
  rw [← (map_eq_zero_iff E.lift E.lift.injective),E.map_eval,he,
    (hf.map _).eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ ha)]
  generalize x.val = w
  induction w using Germ.inductionOn with
  | _ w =>
    rw [Germ.liftPred_coe,← geo_germ_zero (fun y => eval (P (w y)) f)]
    exact eq_iff_eq_cancel_right.mpr (geo_germ_eval (fun y => P (w y)) f)

theorem GeoExtension.form_zero {f : MvPolynomial I F} (hf : f ∈ equations P) :
    MvPolynomial.map σ f ∈ equations (E.coords H) := by
  obtain ⟨⟨n,hn⟩,he⟩ := hf
  refine ⟨⟨n,hn.map _⟩,fun x => (E.form_value H x hn).mpr ?_⟩
  generalize x.val = w
  induction w using Germ.inductionOn with
  | _ w => exact Germ.liftPred_coe.mpr (Eventually.of_forall fun y => he (w y))

theorem GeoExtension.representative (z : I → L) (hz : z ≠ 0)
    (he : ∀ f ∈ equations P, eval z (MvPolynomial.map σ f) = 0) :
    ∃ x : E.points H, ∃ a : L, a ≠ 0 ∧ z = a • E.coords H x := by
  have hn : E.lift ∘ z ≠ 0 := by
    intro h
    exact hz (funext fun i => E.lift.injective ((congrFun h i).trans (map_zero _).symm))
  obtain ⟨x,c,hc,hx⟩ := geo_germ_points H.closed (E.lift ∘ z) hn (fun f hf => by
    rw [← E.map_eval,he f hf,map_zero])
  let X : E.points H := ⟨x,z,c,hc,hx⟩
  obtain ⟨a,ha,ha'⟩ := E.coords_over H X
  refine ⟨X,geo_proportional E.lift (E.coords_ne H X) (div_ne_zero hc ha) ?_⟩
  rw [ha',smul_smul,div_mul_cancel₀ _ ha]
  exact hx

theorem GeoExtension.coords_closed : projectivelyClosed (E.coords H) :=
  fun z hz he => E.representative H z hz (fun _ hf => he _ (E.form_zero H hf))

theorem GeoExtension.coords_image (x y : E.points H) :
    ∃ c : L, c ≠ 0 ∧ (fun i => eval (segre (E.coords H) x y)
      (MvPolynomial.map σ (H.forms i))) = c • segre (E.coords H) (x+y) (x-y) := by
  obtain ⟨a,ha,hx⟩ := E.coords_over H x
  obtain ⟨b,hb,hy⟩ := E.coords_over H y
  obtain ⟨c,hc,he⟩ := E.product H ha hb hx hy
  obtain ⟨d,hd,hp⟩ := E.coords_over H (x+y)
  obtain ⟨e,he',hq⟩ := E.coords_over H (x-y)
  have hn : segre (E.coords H) (x+y) (x-y) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (E.coords_ne H (x+y))
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (E.coords_ne H (x-y))
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  have hsv : E.lift ∘ segre (E.coords H) (x+y) (x-y) =
      (d*e) • segre (geoPoint P) (x.val+y.val) (x.val-y.val) := by
    funext i
    have hp' : E.lift (E.coords H (x+y) i.1) = d * geoPoint P (x.val+y.val) i.1 :=
      congrFun hp i.1
    have hq' : E.lift (E.coords H (x-y) i.2) = e * geoPoint P (x.val-y.val) i.2 :=
      congrFun hq i.2
    simp only [Function.comp_apply,segre,map_mul,hp',hq',Pi.smul_apply,smul_eq_mul]
    ring
  refine geo_proportional E.lift hn (div_ne_zero hc (mul_ne_zero hd he')) ?_
  rw [hsv,smul_smul,div_mul_cancel₀ _ (mul_ne_zero hd he')]
  exact he

def GeoExtension.kummer : KummerPresentation (E.coords H) where
  nonzero := E.coords_ne H
  closed := E.coords_closed H
  forms i := MvPolynomial.map σ (H.forms i)
  quadratic i := (H.quadratic i).map σ
  image := E.coords_image H

theorem GeoExtension.separates (D : PolarizedModel P)
    (x y : E.points D.toKummerPresentation) (c : L) (hc : c ≠ 0)
    (he : E.coords D.toKummerPresentation x = c • E.coords D.toKummerPresentation y) : x = y := by
  obtain ⟨a,ha,hx⟩ := E.coords_over _ x
  obtain ⟨b,hb,hy⟩ := E.coords_over _ y
  have h : E.lift ∘ E.coords D.toKummerPresentation x =
      E.lift c • (E.lift ∘ E.coords D.toKummerPresentation y) := by
    rw [he]
    exact funext fun i => map_mul _ _ _
  rw [hx,hy,smul_smul] at h
  have hc' := (map_ne_zero_iff E.lift E.lift.injective).mpr hc
  apply Subtype.ext
  refine geoPoint_separates D x.val y.val _ (mul_ne_zero (inv_ne_zero ha)
    (mul_ne_zero hc' hb)) ?_
  rw [mul_smul,← h,inv_smul_smul₀ ha]

end
end Bogomolov
