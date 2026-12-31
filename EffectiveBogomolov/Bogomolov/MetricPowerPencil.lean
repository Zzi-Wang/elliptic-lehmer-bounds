import Bogomolov.MetricPowerCoordinates

/-! For the graph polarization the volume ratio on each tangent
plane is the square root of a linear Gram pencil. -/

open Set Matrix Module MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] [DecidableEq κ]

def metricGramPencil (U : Module.End ℝ E) (T : κ → E) (t : ℝ) :=
  Real.sqrt (1 + t • gram ℝ (fun i => U (T i))).det

theorem metricPlaneFactor_power (U : Module.End ℝ E) {L : E →L[ℝ] F}
    {T : κ → E} (ho : Orthonormal ℝ T) {d : ℕ} (hd : Fintype.card κ = 2*d)
    {a b : ℝ} (hb : 0 < b)
    (h : ∀ x y, ⟪L x,L y⟫ = a * ⟪U x,U y⟫ + b * ⟪x,y⟫) :
    metricPlaneFactor L T = b^d * metricGramPencil U T (a/b) := by
  have he : gram ℝ (fun i => L (T i)) = b • (1 + (a/b) • gram ℝ (fun i => U (T i))) := by
    ext i j
    rw [gram_apply,h,Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      gram_apply,orthonormal_iff_ite.mp ho,smul_eq_mul,smul_eq_mul,mul_add,
      ← mul_assoc b (a/b),mul_div_cancel₀ _ hb.ne',add_comm]
  rw [metricPlaneFactor,he,Matrix.det_smul,hd,mul_comm 2 d,pow_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hb.le _)]
  rfl

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    {a b m k : ℕ} (u : GeoAlgebraicEnd P) (Q : QuarticLift I ℂ m)
    (D : QuarticLift ((Fin a → I) × (Fin b → I)) ℂ k)
    (hQ : Q.represents P) (hD : D.rigid (metricEndPower u a b))
    (ha : 0 < a) (hb : 0 < b)
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)

include hQ hD he in
theorem metricEndPower_ambient (w : OrthonormalBasis κ ℝ E) :
    let G := metricEndModel H u ha hb
    let U := geoConjEnd e (geoRepEnd H u)
    ∃ e' : geoLie G.toKummerPresentation ≃ₗ[ℝ] archEuclidean P,
      (∀ x y, ⟪e' x,e' y⟫ = canonicalLevi G D x y) ∧
      geoMass G e' univ = geoMass H e univ *
        ((b:ℝ)^ambientDim P * metricGramPencil U w ((a:ℝ)/b)) := by
  intro G U
  obtain ⟨e',L,he',hL,h⟩ := metricEndPower_coordinates H u Q D hQ hD ha hb e he
  have hp (x) : L x ∈ geoPeriods G e' ↔ x ∈ geoPeriods H e := by
    rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,hL]
  have hd : ambientDim (metricEndPower u a b) = ambientDim P :=
    metricEndPower_dimension H u ha hb H.integral
  have hw : Fintype.card κ = 2*ambientDim P :=
    (finrank_eq_card_basis w.toBasis).symm.trans (geoUniform_dimension H e)
  have hm := metricPlaneFactor_power U (L := L.toContinuousLinearMap) w.orthonormal hw
    (a := (a:ℝ)) (Nat.cast_pos.mpr hb) h
  refine ⟨e',he',?_⟩
  rw [geoMass_univ,geoMass_univ,hd,metricChange_volume H G e e' L hp,
    metricPlaneFactor_basis _ w,hm]
  ring

include hQ hD he in
theorem metricEndPower_sample (he' : GeoHermitian H.toKummerPresentation e)
    {S : Set A} (hs : IntegralProper P S) {g d : ℕ}
    (hg : ambientDim P = g) (hd : dimension P S = d) :
    let G := metricEndModel H u ha hb
    let U := geoConjEnd e (geoRepEnd H u)
    let M := geoSampleAt H e he' hs hg hd
    ∃ e' : geoLie G.toKummerPresentation ≃ₗ[ℝ] archEuclidean P,
      (∀ x y, ⟪e' x,e' y⟫ = canonicalLevi G D x y) ∧
      geoMass G e' S = geoMass H e S *
        ((b:ℝ)^d * ∫ x, metricGramPencil U (M.T x) ((a:ℝ)/b) ∂M.ρ) := by
  intro G U M
  obtain ⟨e₂,L,he₂,hL,h⟩ := metricEndPower_coordinates H u Q D hQ hD ha hb e he
  have hp (x) : L x ∈ geoPeriods G e₂ ↔ x ∈ geoPeriods H e := by
    rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,hL]
  have hS (x) : geoUniform G e₂ (L x) ∈ S ↔ geoUniform H e x ∈ S := by rw [hL]
  have hc := metricChange_sample_mass H G e e₂ L hp hs hS
    (metricEndPower_dimension H u ha hb hs.integral) he' hg hd
  refine ⟨e₂,he₂,hc.trans ?_⟩
  apply congrArg (geoMass H e S * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [M.ortho] with x hx
  exact metricPlaneFactor_power U (L := L.toContinuousLinearMap) hx (Fintype.card_fin (2*d))
    (a := (a:ℝ)) (Nat.cast_pos.mpr hb) h

end
end Bogomolov
