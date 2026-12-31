import Bogomolov.MetricFamilyGreen
import Bogomolov.MetricPowerLevi

/-! The archimedean curvature of the simultaneous graph is the
sum of the pullbacks by its endomorphisms. -/

open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

theorem metricLevi_sum {W ι : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {f : ι → W → ℝ} {h : W → ℝ} {c : ℝ} (s : Finset ι)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0)
    (he : ∀ᶠ z in 𝓝 0, h z = (∑ i ∈ s, f i z) + c) (x y : W) :
    leviPair h 0 x y = ∑ i ∈ s, leviPair (f i) 0 x y := by
  classical
  have hs (s : Finset ι) : leviPair (fun z => ∑ i ∈ s, f i z) 0 x y =
      ∑ i ∈ s, leviPair (f i) 0 x y := by
    induction s using Finset.induction_on with
    | empty => simp [leviPair]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,← ih]
      have hg : ContDiffAt ℝ 2 (fun z => ∑ j ∈ s, f j z) 0 :=
        ContDiffAt.sum (fun j _ => hf j)
      simpa only [one_mul] using metricLevi_affine (hf i) hg
        (h := fun z => ∑ j ∈ insert i s, f j z) (a := 1) (b := 1) (c := 0)
        (Eventually.of_forall fun z => by simp [hi]) x y
  have hg : ContDiffAt ℝ 2 (fun z => ∑ j ∈ s, f j z) 0 :=
    ContDiffAt.sum (fun j _ => hf j)
  simpa only [hs,one_mul,zero_mul,add_zero] using metricLevi_affine hg
    (g := fun _ => (0:ℝ)) contDiffAt_const (h := h) (a := 1) (b := 0) (c := c)
    (he.mono fun z hz => by simp [hz]) x y

variable {I A ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {P : A → I → ℂ}
    (H : PolarizedModel P) (v : ι → GeoAlgebraicEnd P)
    (hv : ∃ i, (v i).toAddMonoidHom = AddMonoidHom.id A)

def metricFamilyFrame (z : geoLie H.toKummerPresentation) :=
  metricTensorPoint (fun i => metricOriginFrame H (geoRepEnd H (v i) z))

theorem metricFamilyFrame_analytic : AnalyticAt ℂ (metricFamilyFrame H v) 0 := by
  let U := fun i => LinearMap.toContinuousLinearMap (geoRepEnd H (v i))
  have h (i : ι) (j : I) :
      AnalyticAt ℂ (fun z => metricOriginFrame H (geoRepEnd H (v i) z) j) 0 :=
    geo_analytic_coord ((metricOriginFrame_spec H).1.comp_of_eq
      ((U i).analyticAt 0) (map_zero _)) j
  apply analyticAt_pi_iff.mpr
  intro w
  exact Finset.analyticAt_fun_prod _ (fun i _ => h i (w i))

omit [DecidableEq ι] in
theorem metricFamilyFrame_scale :
    ∀ᶠ z in 𝓝 0, ∃ c : ι → ℂ, (∀ i, c i ≠ 0) ∧
      ∀ i, metricOriginFrame H (geoRepEnd H (v i) z) =
        c i • P ((v i).toAddMonoidHom (geoExp H z)) := by
  have ha (i) : ∀ᶠ z in 𝓝 0, ∃ d : ℂ, d ≠ 0 ∧
      metricOriginFrame H (geoRepEnd H (v i) z) =
        d • P ((v i).toAddMonoidHom (geoExp H z)) := by
    let U := LinearMap.toContinuousLinearMap (geoRepEnd H (v i))
    have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa using (U.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually (metricOriginFrame_spec H).2] with z hz
    rw [← geoRepEnd_spec]
    exact hz
  filter_upwards [eventually_all.mpr ha] with z hz
  choose c hc he using hz
  exact ⟨c,hc,he⟩

theorem metricFamily_equiv :
    let G := metricFamilyAlgebraicModel H v hv
    ∃ L : geoLie H.toKummerPresentation ≃L[ℂ] geoLie G.toKummerPresentation,
      ∀ z, geoExp G (L z) = geoExp H z := by
  intro G
  obtain ⟨d,h⟩ := metricFamily_algebraic H.toKummerPresentation v
  have h' := metricFamily_inverse (fun i => (v i).toAddMonoidHom) H.nonzero hv
  exact metricTangentMap_equivalence H G (AddEquiv.refl A)
    (metricSeries_analytic H h (G.nonzero 0)) (metricSeries_analytic G h' (H.nonzero 0))

variable (G : PolarizedModel (metricFamily P (fun i => (v i).toAddMonoidHom)))
    (L : geoLie H.toKummerPresentation ≃L[ℂ] geoLie G.toKummerPresentation)
    (hL : ∀ z, geoExp G (L z) = geoExp H z)

include hL in
theorem metricFamilyFrame_spec :
    metricFrame (metricFamily P (fun i => (v i).toAddMonoidHom))
      (geoExp G) (metricFamilyFrame H v ∘ L.symm) 0 := by
  refine ⟨(metricFamilyFrame_analytic H v).comp_of_eq (L.symm.analyticAt 0) (map_zero _),?_⟩
  have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using (L.symm.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (metricFamilyFrame_scale H v)] with z hz
  obtain ⟨c,hc,he⟩ := hz
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),?_⟩
  rw [Function.comp_apply,metricFamilyFrame]
  simp_rw [he]
  rw [metricTensorPoint_smul,← hL,L.apply_symm_apply]
  rfl

variable (Q : QuarticLift I ℂ m) (D : QuarticLift (ι → I) ℂ n)
    (hQ : Q.represents P) (hD : D.rigid (metricFamily P (fun i => (v i).toAddMonoidHom)))

include G hQ hD in
theorem metricFamilyFrame_levi (x y : geoLie H.toKummerPresentation) :
    leviPair (D.green complexValue ∘ metricFamilyFrame H v) 0 x y =
      ∑ i, canonicalLevi H Q (geoRepEnd H (v i) x) (geoRepEnd H (v i) y) := by
  let U := fun i => LinearMap.toContinuousLinearMap (geoRepEnd H (v i))
  let f := Q.green complexValue ∘ metricOriginFrame H
  obtain ⟨c,hc⟩ := metricFamily_green G Q D hD hQ complexValue
  have he : ∀ᶠ z in 𝓝 0, D.green complexValue (metricFamilyFrame H v z) =
      (∑ i, f (U i z)) + c := by
    filter_upwards [metricFamilyFrame_scale H v] with z hz
    obtain ⟨s,hs,hz⟩ := hz
    change D.green complexValue (metricFamilyFrame H v z) =
      (∑ i, Q.green complexValue (metricOriginFrame H (geoRepEnd H (v i) z))) + c
    simp_rw [metricFamilyFrame,hz]
    exact hc _ _ hs
  have hf : ContDiffAt ℝ 2 f 0 :=
    ((metricOriginFrame_spec H).green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)
  have hU (i) : ContDiffAt ℝ 2 f (U i 0) := by rw [map_zero]; exact hf
  have h' (i) : ContDiffAt ℝ 2 (f ∘ U i) 0 :=
    (hU i).comp 0 ((U i).restrictScalars ℝ).contDiff.contDiffAt
  rw [metricLevi_sum Finset.univ h' (h := D.green complexValue ∘ metricFamilyFrame H v) he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leviPair_linear (U i) (hU i),map_zero]
  exact canonicalLevi_frame H Q hQ (metricOriginFrame_spec H) _ _

include hL hQ hD in
theorem metricFamily_levi (x y : geoLie H.toKummerPresentation) :
    canonicalLevi G D (L x) (L y) =
      ∑ i, canonicalLevi H Q (geoRepEnd H (v i) x) (geoRepEnd H (v i) y) := by
  let q := metricFamilyFrame H v ∘ L.symm
  have hq := metricFamilyFrame_spec H v G L hL
  let t := L.toContinuousLinearMap
  have hf : ContDiffAt ℝ 2 (D.green complexValue ∘ q) (t 0) := by
    rw [map_zero]
    exact (hq.green_smooth G D hD.1 (metricOriginFrame_spec G)).of_le (by simp)
  have he : (D.green complexValue ∘ q) ∘ t = D.green complexValue ∘ metricFamilyFrame H v := by
    funext z
    change D.green complexValue (metricFamilyFrame H v (L.symm (L z))) = _
    rw [L.symm_apply_apply]
    rfl
  have h := leviPair_linear t hf x y
  rw [he,map_zero,metricFamilyFrame_levi H v G Q D hQ hD] at h
  exact (canonicalLevi_frame G D hD.1 hq (L x) (L y)).symm.trans h.symm

end
end Bogomolov
