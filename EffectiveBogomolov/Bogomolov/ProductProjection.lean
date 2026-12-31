import Bogomolov.GeoTanOrientation
import Bogomolov.GeoTanSample
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Prod

/-! The mean tangent projection as an operator-valued integral
in any orthonormal frame of the lifted cycle. -/

open Set Filter Topology Module MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]

def pairProjection (u : κ → E) : E →L[ℝ] E := ∑ i, rankOne ℝ (u i) (u i)

theorem pairProjection_apply (u : κ → E) (x : E) :
    pairProjection u x = ∑ i, ⟪u i,x⟫ • u i := by
  simp [pairProjection]

theorem pairProjection_continuous : Continuous (pairProjection (E := E) (κ := κ)) := by
  unfold pairProjection
  exact continuous_finsetSum _ fun i _ =>
    ((rankOne ℝ).continuous.comp (continuous_apply i)).clm_apply (continuous_apply i)

variable [FiniteDimensional ℝ E]

theorem pairProjection_star {u : κ → E} (hu : Orthonormal ℝ u) {V : Submodule ℝ E}
    (hs : Submodule.span ℝ (range u) = V) (x : E) :
    V.starProjection x = pairProjection u x := by
  classical
  subst V
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [pairProjection_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · suffices hsub : Submodule.span ℝ (range u) ≤
        LinearMap.ker (innerSL ℝ (x - pairProjection u x)).toLinearMap from
      fun w hw => LinearMap.mem_ker.mp (hsub hw)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪x - pairProjection u x,u k⟫ = 0
    simp [pairProjection_apply,inner_sub_left,sum_inner,real_inner_smul_left,
      orthonormal_iff_ite.mp hu,real_inner_comm x]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {T : E → κ → E} (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂μ, Orthonormal ℝ (T x))

include hm ho in
theorem pairProjection_integrable : Integrable (fun x => pairProjection (T x)) μ := by
  have h := pairProjection_continuous.measurable.comp (Measurable.of_eval hm)
  apply Integrable.of_bound h.aestronglyMeasurable (Fintype.card κ)
  filter_upwards [ho] with x hx
  unfold pairProjection
  exact (norm_sum_le _ _).trans (by simp [hx.norm_eq_one])

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e) {S : Set A} (hs : IntegralProper P S)

include hm in
theorem mean_as_integral
    (hp : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x) ∧
      Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x) :
    (∫ x, pairProjection (T x) ∂geoProb H e S) =
      (geoSample H e he hs).mean.toContinuousLinearMap := by
  have _ := geoProb_probability H e hs
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.integral_apply (pairProjection_integrable hm (hp.mono fun _ h => h.1))]
  symm
  apply integral_congr_ae
  filter_upwards [hp,geoSample_projection H e he hs x] with y hy h
  exact h.trans (pairProjection_star hy.1 hy.2 x)

end
end Bogomolov
