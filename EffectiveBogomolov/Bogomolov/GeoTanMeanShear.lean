import Bogomolov.GeoTanAlternatingPeriod
import Bogomolov.GeoTanSample

/-! A period-preserving shear measures one coefficient of the mean
tangent projection. It is unnecessary to know the exact factorial
in the alternating product because the same positive integer divides
all the coefficients. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S)

def geoPeriodMass (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) (S : Set A) :=
  (geoCycleMeasure D e S).real (geoCell D e) * geoOrientationFactor (dimension P S)

theorem geoPeriodMass_pos (hs : IntegralProper P S) : 0 < geoPeriodMass D e S :=
  mul_pos (ENNReal.toReal_pos (geoCycle_cell_nonzero D e hs) (geoCycle_cell_finite D e hs))
    (geoOrientationFactor_pos _)

theorem GeoOrientation.shear_integral (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (a : E →ₗ[ℝ] ℝ) (v : E) :
    ∫ x in geoCell D e, geoAlternating O.J (geoShear a v ∘ O.frame x) ∂geoCycleMeasure D e S =
      geoPeriodMass D e S * (1 + a ((geoSample D e he hs).mean v)) := by
  let M := geoSample D e he hs
  let A := a.toContinuousLinearMap
  let c := geoOrientationFactor (dimension P S)
  let g := fun x => geoAlternating O.J (geoShear a v ∘ O.frame x)
  have hp : 0 < (geoCycleMeasure D e S).real (geoCell D e) :=
    ENNReal.toReal_pos (geoCycle_cell_nonzero D e hs) (geoCycle_cell_finite D e hs)
  have heq : g =ᵐ[M.ρ] fun x => (1 + A (M.tangentProjection v x)) * c := by
    filter_upwards [geoProb_ae D e hs O.basis,geoSample_projection D e he hs v] with x hx hv
    rw [hv]
    exact geoShear_frame O.J O.square hx.1 hx.2 a v
  have h : ∫ x, g x ∂M.ρ = (1 + a (M.mean v)) * c := by
    rw [integral_congr_ae heq,integral_mul_const,
      integral_add (integrable_const _) (A.integrable_comp (M.proj_integrable v)),
      A.integral_comp_comm (M.proj_integrable v),integral_const,probReal_univ,one_smul]
    rfl
  change ∫ x, g x ∂geoProb D e S = _ at h
  rw [geoProb_integral,smul_eq_mul] at h
  have h := congrArg ((geoCycleMeasure D e S).real (geoCell D e) * ·) h
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at h
  exact h.trans (by unfold geoPeriodMass; rw [mul_comm _ c,← mul_assoc])

variable [Fintype ι] (b : Basis ι ℝ E)

theorem GeoOrientation.periodMass_integer (hs : IntegralProper P S)
    (hΓ : geoPeriods D e = (Submodule.span ℤ (range b)).toAddSubgroup)
    (hω : ∀ i j, ∃ n : ℤ, ⟪O.J (b i),b j⟫ = (n:ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = geoPeriodMass D e S := by
  obtain ⟨k,hk⟩ := O.alternating_period b hs hΓ hω LinearMap.id (fun _ h => h)
  have he : (k:ℝ) = geoPeriodMass D e S := by
    refine hk.trans ?_
    have h : (fun x => geoAlternating O.J ((LinearMap.id : E →ₗ[ℝ] E) ∘ O.frame x)) =ᵐ[geoCycleMeasure D e S]
        fun _ => geoOrientationFactor (dimension P S) :=
      O.basis.mono fun _ h => geoAlternating_frame O.J O.square h.1
    rw [integral_congr_ae (ae_restrict_of_ae h),setIntegral_const]
    rfl
  have hk' : 0 < k := Int.cast_pos.mp (he.symm ▸ geoPeriodMass_pos hs)
  refine ⟨k.toNat,by omega,?_⟩
  exact (show (k.toNat:ℝ) = (k:ℝ) by exact_mod_cast Int.toNat_of_nonneg hk'.le).trans he

end
end Bogomolov