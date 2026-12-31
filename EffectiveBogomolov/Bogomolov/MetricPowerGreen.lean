import Bogomolov.MetricPowerGraph
import Bogomolov.MetricNormalize

/-! Canonical Green functions on the graph polarizations split into
the two Green functions on the original abelian variety with the
specified tensor exponents. A nonrigid lift adds a constant. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A B F : Type*} [Field F] [IsAlgClosed F] [AddCommGroup A] [AddCommGroup B]
    [Fintype I] [Fintype J] {P : A → I → F} {T : B → J → F}
    (H : PolarizedModel P) (G : PolarizedModel T) {a b m n k : ℕ}
    (Q : QuarticLift I F m) (R : QuarticLift J F n)
    (hQ : Q.rigid P) (hR : R.rigid T)

include H G hQ hR in
theorem metricProduct_green (D : QuarticLift (I × J) F k) (hD : D.rigid (segreProduct P T))
    (w : AbsoluteValue F ℝ) (x : A) (y : B) :
    D.green w (segreProduct P T (x,y)) = Q.green w (P x) + R.green w (T y) := by
  let σ := RingHom.id F
  have h := rigid_product_green Q R D hQ hR hD H G σ w
    (metricCone_mk (P := fun a => σ ∘ P a) (Q.represents_map hQ.1 σ).1 x)
    (metricCone_mk (P := fun b => σ ∘ T b) (R.represents_map hR.1 σ).1 y)
  rw [← boxCoords_map,D.green_extension w σ w (fun _ => rfl),
    Q.green_extension w σ w (fun _ => rfl),R.green_extension w σ w (fun _ => rfl)] at h
  exact h

include H hQ in
omit [Fintype J] in
theorem metricPower_green (D : QuarticLift (Fin a → I) F k)
    (hD : D.rigid (seriesPower P a)) (w : AbsoluteValue F ℝ) (x : A) :
    D.green w (seriesPower P a x) = a * Q.green w (P x) := by
  classical
  have h := (metricVeroneseHom P a).green_point H Q D hQ hD w x
  rw [show (metricVeroneseHom P a).act (P x) = seriesPower P a x from metricVeronese_eval _] at h
  exact h

variable [CharZero F] (u : GeoAlgebraicEnd P)
    (D : QuarticLift ((Fin a → I) × (Fin b → I)) F k)
    (hD : D.rigid (metricEndPower u a b))

include H hQ hD in
theorem metricEndPower_rigidGreen (ha : 0 < a) (hb : 0 < b) (w : AbsoluteValue F ℝ) (x : A) :
    D.green w (metricEndPower u a b x) =
      a * Q.green w (P (u.toAddMonoidHom x)) + b * Q.green w (P x) := by
  let H₁ := H.tensorPower ha
  let H₂ := H.tensorPower hb
  let H₃ := H₁.productModel H₂
  let H₄ := metricEndModel H u ha hb
  obtain ⟨n₁,Q₁,h₁⟩ := H₁.toKummerPresentation.rigid_lift
  obtain ⟨n₂,Q₂,h₂⟩ := H₂.toKummerPresentation.rigid_lift
  obtain ⟨n₃,Q₃,h₃⟩ := H₃.toKummerPresentation.rigid_lift
  let f := metricRestrictionHom (metricEndPair u) (segreProduct (seriesPower P a) (seriesPower P b))
  have hh := f.green_point H₄ D Q₃ hD h₃ w x
  have he : f.act (metricEndPower u a b x) =
      segreProduct (seriesPower P a) (seriesPower P b) (u.toAddMonoidHom x,x) :=
    funext fun _ => eval_X _
  rw [Nat.cast_one,one_mul] at hh
  change Q₃.green w (f.act (metricEndPower u a b x)) = D.green w (metricEndPower u a b x) at hh
  rw [← hh,he,metricProduct_green H₁ H₂ Q₁ Q₂ h₁ h₂ Q₃ h₃,
    metricPower_green H Q hQ Q₁ h₁,metricPower_green H Q hQ Q₂ h₂]

include H hD in
theorem metricEndPower_green (h : Q.represents P) (ha : 0 < a) (hb : 0 < b)
    (w : AbsoluteValue F ℝ) :
    ∃ C : ℝ, ∀ (x : A) (s t : F), s ≠ 0 → t ≠ 0 →
      D.green w (boxCoords (veronese a (s • P (u.toAddMonoidHom x))) (veronese b (t • P x))) =
      a * Q.green w (s • P (u.toAddMonoidHom x)) + b * Q.green w (t • P x) + C := by
  obtain ⟨c,hc,hr⟩ := Q.rigid_adjust h
  refine ⟨((a:ℝ)+b) * (Real.log (w c) / 3),fun x s t hs ht => ?_⟩
  have he := metricEndPower_rigidGreen H _ hr u D hD ha hb w x
  rw [Q.adjust_green hc w (Q.valid_of_represents h _),
    Q.adjust_green hc w (Q.valid_of_represents h _)] at he
  rw [veronese_scalar,veronese_scalar,boxCoords_scale]
  change D.green w ((s^a*t^b) • metricEndPower u a b x) = _
  rw [D.green_scale w
    (D.valid_of_represents hD.1 x) (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht)),he,
    Q.green_scale w (Q.valid_of_represents h _) hs,Q.green_scale w (Q.valid_of_represents h _) ht,
    map_mul,map_pow,map_pow,Real.log_mul (pow_ne_zero _ ((map_ne_zero w).mpr hs))
      (pow_ne_zero _ ((map_ne_zero w).mpr ht)),Real.log_pow,Real.log_pow]
  ring

end
end Bogomolov
