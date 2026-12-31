import SchemeBridge.PowerBundle
open CategoryTheory AlgebraicGeometry Stacks.Picard Bogomolov Module MeasureTheory
open scoped MonObj TensorProduct RealInnerProductSpace
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] (L : Polarization A) (Z : Subvar A.left)
variable {E X I B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype I] [Fintype B] [DecidableEq B]
    (M : TorusSample E X I B) (J : E ≃ₗᵢ[ℝ] E) (R : PicQ A →+ Module.End ℝ E)

/-- The missing compatibility with proper pushforward, expressed on
complex lines for an arbitrary integral bundle in one cross term.
The mixed divisor and all its coefficients are defined on A × Z. -/
def CycleFormula : Prop :=
  ∀ (P : Line A.left) (u : E),
    ⟪u,R ((1:ℚ) ⊗ₜ[ℤ] mixedBundle L Z P) u⟫ =
      (integralDegree L Z:ℝ) / (dim Z.val.subscheme:ℝ) *
        ∫ x, mixedSlot
          (M.planeCross J x (R ((1:ℚ) ⊗ₜ[ℤ] classOfLine A P) u))
          (M.planeCross J x u) ∂M.ρ

variable (hJ : ∀ u, J (J u) = -u) (hplanes : M.complexPlanes J)
    (hs : ∀ c, (R c).IsSymmetric)
    (h0 : R ((1:ℚ) ⊗ₜ[ℤ] L.pic) = 1)
    (hinv : ∀ c, R (evenPart A c) = R c)
    (hpush : CycleFormula L Z M J R)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E]
  [GrpObj A] [IsAbelianVariety K A] in
theorem operator_scale (a : ℚ) (c : ofScheme A.left) :
    R (a ⊗ₜ[ℤ] c) = (a:ℝ) • R ((1:ℚ) ⊗ₜ[ℤ] c) := by
  have h := rational_image R a ((1:ℚ) ⊗ₜ[ℤ] c)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
  exact h

include hinv hpush in
theorem cycle_operator (P : Line A.left) (u : E) :
    ⟪u,R (cycleBundle A (mixedRationalCycle L Z P)) u⟫ =
      - ((dim Z.val.subscheme:ℝ) / (2 * (integralDegree L Z:ℝ))) *
        ((integralDegree L Z:ℝ) / (dim Z.val.subscheme:ℝ) *
          ∫ x, mixedSlot (M.planeCross J x (R ((1:ℚ) ⊗ₜ[ℤ] classOfLine A P) u))
            (M.planeCross J x u) ∂M.ρ) := by
  let a : ℚ := -(dim Z.val.subscheme:ℚ) / (2 * (integralDegree L Z:ℚ))
  change ⟪u,R (evenPart A (a ⊗ₜ[ℤ] mixedBundle L Z P)) u⟫ = _
  rw [hinv,operator_scale,LinearMap.smul_apply,real_inner_smul_right,hpush P u]
  unfold a
  push_cast
  rw [neg_div]

include hJ hplanes hs h0 hinv hpush in
theorem power_operator (hr : 0 < dim Z.val.subscheme) (hD : 0 < integralDegree L Z) :
    ∀ n, R (powerClass L Z n) = M.mean ^ n := by
  apply M.identify_powers J hJ hplanes (Nat.cast_pos.mpr hr) (Int.cast_pos.mpr hD)
    _ (fun _ => hs _) (by rw [power_zero,h0])
  intro n u
  rw [power_step,rational_image,LinearMap.smul_apply,real_inner_smul_right,
    cycle_operator L Z M J R hinv hpush]
  conv_rhs =>
    rw [powerClass,operator_scale,LinearMap.smul_apply,M.plane_integral_smul]
  ring


include hJ hplanes hs h0 hinv hpush in
theorem mean_operator (hr : 0 < dim Z.val.subscheme) (hD : 0 < integralDegree L Z) :
    R (meanBundle L Z) = M.mean := by
  have ha := power_operator L Z M J R hJ hplanes hs h0 hinv hpush hr hD 1
  rwa [power_one,pow_one] at ha

include hJ hplanes hs h0 hinv hpush in
theorem spectral_operator {N : ℕ} (a : Fin N → ℚ)
    (hr : 0 < dim Z.val.subscheme) (hD : 0 < integralDegree L Z) :
    R (spectralClass L Z a) =
      Polynomial.aeval M.mean (polyOf (castVector a)) :=
  classCombination_image (powerClass L Z) a M.mean R
    (power_operator L Z M J R hJ hplanes hs h0 hinv hpush hr hD)

end SchemeBridge
end
