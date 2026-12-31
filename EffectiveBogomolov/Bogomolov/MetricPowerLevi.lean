import Bogomolov.MetricPowerMap

/-! The relative polarization on the graph of an endomorphism is
the sum of the original and the pulled-back Hermitian forms with
the indicated weights. -/

open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

theorem metricLevi_affine {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {f g h : W → ℝ} {a b c : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (he : ∀ᶠ z in 𝓝 0, h z = a * f z + b * g z + c) (x y : W) :
    leviPair h 0 x y = a * leviPair f 0 x y + b * leviPair g 0 x y := by
  let u := fun z => c - (-a)*f z
  have hu : ContDiffAt ℝ 2 u 0 := contDiffAt_const.sub (contDiffAt_const.mul hf)
  have hh : ∀ᶠ z in 𝓝 0, h z = u z - (-b)*g z := by
    filter_upwards [he] with z hz
    rw [hz]
    unfold u
    ring
  have h₀ : leviPair (fun _ : W => c) 0 x y = 0 := by simp [leviPair]
  rw [leviPair_change hu hg hh,
    leviPair_change (h := u) (r := -a) (f := fun _ => c) contDiffAt_const hf
      (Eventually.of_forall fun _ => rfl),h₀]
  ring

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    {a b m k : ℕ} (u : GeoAlgebraicEnd P) (Q : QuarticLift I ℂ m)
    (D : QuarticLift ((Fin a → I) × (Fin b → I)) ℂ k)
    (hQ : Q.represents P) (hD : D.rigid (metricEndPower u a b))
    (ha : 0 < a) (hb : 0 < b)

include hQ hD ha hb in
theorem metricEndFrame_Levi (x y : geoLie H.toKummerPresentation) :
    leviPair (D.green complexValue ∘ metricEndFrame H u a b) 0 x y =
      a * canonicalLevi H Q (geoRepEnd H u x) (geoRepEnd H u y) +
      b * canonicalLevi H Q x y := by
  let U := LinearMap.toContinuousLinearMap (geoRepEnd H u)
  let f := Q.green complexValue ∘ metricOriginFrame H
  obtain ⟨c,hc⟩ := metricEndPower_green H Q u D hD hQ ha hb complexValue
  have he : ∀ᶠ z in 𝓝 0, D.green complexValue (metricEndFrame H u a b z) =
      (a:ℝ) * f (U z) + (b:ℝ) * f z + c := by
    have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa using (U.continuous.continuousAt (x := 0)).tendsto
    have h₀ := (metricOriginFrame_spec H).2
    filter_upwards [ht.eventually h₀,h₀] with z hz hz'
    obtain ⟨s,hs,he⟩ := hz
    obtain ⟨t,ht,he'⟩ := hz'
    change metricOriginFrame H (geoRepEnd H u z) = s • P (geoExp H (geoRepEnd H u z)) at he
    change D.green complexValue (metricEndFrame H u a b z) =
      (a:ℝ) * Q.green complexValue (metricOriginFrame H (geoRepEnd H u z)) +
      (b:ℝ) * Q.green complexValue (metricOriginFrame H z) + c
    rw [metricEndFrame,he,he',geoRepEnd_spec]
    exact hc _ _ _ hs ht
  have hf : ContDiffAt ℝ 2 f 0 :=
    ((metricOriginFrame_spec H).green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)
  have hU : ContDiffAt ℝ 2 f (U 0) := by rw [map_zero]; exact hf
  have h' : ContDiffAt ℝ 2 (f ∘ U) 0 := hU.comp 0 (U.restrictScalars ℝ).contDiff.contDiffAt
  rw [metricLevi_affine h' hf (h := D.green complexValue ∘ metricEndFrame H u a b) he,
    leviPair_linear U hU,map_zero]
  unfold f
  rw [canonicalLevi_frame H Q hQ (metricOriginFrame_spec H),
    canonicalLevi_frame H Q hQ (metricOriginFrame_spec H)]
  rfl

include hQ hD ha hb in
theorem metricEndPower_Levi (G : PolarizedModel (metricEndPower u a b))
    (L : geoLie H.toKummerPresentation ≃L[ℂ] geoLie G.toKummerPresentation)
    (hL : ∀ z, geoExp G (L z) = geoExp H z) (x y : geoLie H.toKummerPresentation) :
    canonicalLevi G D (L x) (L y) =
      a * canonicalLevi H Q (geoRepEnd H u x) (geoRepEnd H u y) +
      b * canonicalLevi H Q x y := by
  let q := metricEndFrame H u a b ∘ L.symm
  have hq := metricEndFrame_spec H u G L hL
  let t := L.toContinuousLinearMap
  have hf : ContDiffAt ℝ 2 (D.green complexValue ∘ q) (t 0) := by
    rw [map_zero]
    exact (hq.green_smooth G D hD.1 (metricOriginFrame_spec G)).of_le (by simp)
  have he : (D.green complexValue ∘ q) ∘ t = D.green complexValue ∘ metricEndFrame H u a b := by
    funext z
    change D.green complexValue (metricEndFrame H u a b (L.symm (L z))) = _
    rw [L.symm_apply_apply]
    rfl
  have h := leviPair_linear t hf x y
  rw [he,map_zero,metricEndFrame_Levi H u Q D hQ hD ha hb] at h
  exact (canonicalLevi_frame G D hD.1 hq (L x) (L y)).symm.trans h.symm

end
end Bogomolov
