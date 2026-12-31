import Bogomolov.MetricPresentation

/-! Construction of the simultaneous polarization and its curvature
operator in the original real coordinate system. -/

open Set Module Filter Topology
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I J A Y E V ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [AddCommGroup Y] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : A → I → ℂ} {R : Y → J → ℂ} (H : PolarizedModel P) (G : PolarizedModel R)
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E) (b : geoLie H.toKummerPresentation ≃ₗ[ℝ] V)
    (u : ι → Y →+ A) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) (hb : ∀ x y, ⟪b x,b y⟫ = canonicalLevi H Q x y)
    (U : ι → E →ₗ[ℝ] V)
    (hU : ∀ i z, geoUniform H b (U i z) = u i (geoUniform G e z))

omit [FiniteDimensional ℝ V] in
theorem metricUniform_unique {T L : E →ₗ[ℝ] V}
    (h : ∀ z, geoUniform H b (T z) = geoUniform H b (L z)) : T = L := by
  have he (K : E →ₗ[ℝ] V) : ∀ᶠ z in 𝓝 0, geoLog H (geoUniform H b (K z)) = b.symm (K z) := by
    have ht : Tendsto (b.symm ∘ K) (𝓝 0) (𝓝 0) := by
      simpa using (((b.symm.toLinearMap.comp K).continuous_of_finiteDimensional).continuousAt
        (x := 0)).tendsto
    exact ht.eventually (geoLog_exp H)
  have h₀ : T.toContinuousLinearMap =ᶠ[𝓝 0] L.toContinuousLinearMap := by
    filter_upwards [he T,he L] with z hz hz'
    rw [h,hz'] at hz
    exact b.symm.injective hz.symm
  have hd := h₀.fderiv_eq (𝕜 := ℝ)
  rw [ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at hd
  exact LinearMap.ext fun x => DFunLike.congr_fun hd x

include hU in
omit [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ V] in
theorem metricJoint_tangent {i : ι} {d : ℕ} (h : RegularSeries R (P ∘ u i) d)
    (x : E) : b (metricTangentMap G H (u i) (e.symm x)) = U i x := by
  let M := metricTangentMap G H (u i)
  let T := b.toLinearMap.comp ((M.restrictScalars ℝ).toLinearMap.comp e.symm.toLinearMap)
  have ht (z) : geoUniform H b (T z) = geoUniform H b (U i z) := by
    change geoExp H (b.symm (b (metricTangentMap G H (u i) (e.symm z)))) = _
    rw [b.symm_apply_apply,metricTangentMap_exp G H _ (metricJoint_analytic H G u h),hU]
    rfl
  exact DFunLike.congr_fun (metricUniform_unique H b ht) x

include hQ hb hU in
omit [FiniteDimensional ℝ V] in
theorem metricJoint_presentation (hr : ∀ i, ∃ d, RegularSeries R (P ∘ u i) d)
    (hrows : MetricRows R (metricJoint P u)) :
    ∃ D : MetricPresentation G (ι → I) (archEuclidean R),
      D.coords = metricJoint P u ∧
      (∀ y, D.lift.green complexValue (D.coords y) =
        ∑ i, Q.green complexValue (P (u i y))) ∧
      (∀ x y, ⟪D.change e x,D.change e y⟫ = ∑ i, ⟪U i x,U i y⟫) := by
  choose d hd using hr
  have h₀ := metricJoint_regular u hd
  let B := metricJointModel u H G h₀ hrows
  have hi := hrows.regular B.nonzero
  obtain ⟨k,Z,hZ,hz⟩ := metricJoint_lift B Q hQ
  have hdim : ambientDim (metricJoint P u) = ambientDim R :=
    hrows.dimension_eq G.nonzero B.nonzero h₀ G.integral
  obtain ⟨b',hb'⟩ := canonicalRealCoordinates B Z hZ (congrArg (2*·) hdim)
  obtain ⟨L,hL⟩ := metricTangentMap_equivalence G B (AddEquiv.refl Y)
    (metricSeries_analytic G h₀ (B.nonzero 0)) (metricSeries_analytic B hi (G.nonzero 0))
  let D : MetricPresentation G (ι → I) (archEuclidean R) :=
    ⟨metricJoint P u,B,⟨_,h₀⟩,hrows,k,Z,hZ,b',hb',L.toLinearEquiv,hL⟩
  let T := fun i => metricTangentMap G H (u i)
  have hT (i z) : geoExp H (T i z) = u i (geoExp G z) :=
    metricTangentMap_exp G H _ (metricJoint_analytic H G u (hd i)) z
  refine ⟨D,rfl,metricJoint_green Q hQ Z hZ hz complexValue,fun x y => ?_⟩
  change ⟪b' (L (e.symm x)),b' (L (e.symm y))⟫ = _
  rw [hb',metricJoint_levi H G u T hT B L hL Q Z hQ hZ hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hb]
  exact congrArg₂ (inner ℝ) (metricJoint_tangent H G e b u U hU (hd i) x)
    (metricJoint_tangent H G e b u U hU (hd i) y)

end
end Bogomolov
