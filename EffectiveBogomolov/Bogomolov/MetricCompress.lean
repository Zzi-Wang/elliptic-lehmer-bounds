import Bogomolov.MetricAverageLevi

/-! Sesquilinearity of the curvature of a homogeneous system. Its
pullback determinant after a change of tangent coordinates scales by
the squared absolute value of the complex determinant. -/

open Matrix Module MvPolynomial
open scoped ComplexInnerProductSpace ComplexConjugate
namespace Bogomolov
noncomputable section

abbrev MetricSesq (E : Type*) [AddCommGroup E] [Module ℂ E] := E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ

variable {E W F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def metricFSPull (z : F) (T : E →ₗ[ℂ] F) : MetricSesq E :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y => fsHermitian z (T x) (T y))
    (by intro x y u; simp only [fsHermitian,map_add,inner_add_left]; ring)
    (by intro c x y; simp only [fsHermitian,map_smul,inner_smul_left,smul_eq_mul]; ring)
    (by intro x y u; simp only [fsHermitian,map_add,inner_add_right]; ring)
    (by intro c x y; simp only [fsHermitian,map_smul,inner_smul_right,RingHom.id_apply,
          smul_eq_mul]; ring)

theorem systemCurvature_sesq {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup A] {P : A → I → ℂ} {d m : ℕ} (H : PolarizedModel P)
    (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ) (e : polarizationSpace H ≃ₗ[ℂ] E)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (hQ : Q.represents P) (x : polarizationSpace H) :
    ∃ B : MetricSesq E, ∀ u v,
      B u v = systemCurvature H Q p d x (e.symm u) (e.symm v) := by
  obtain ⟨a,ha⟩ := geoExp_holomorphic H x
  let z := metricSystemVector p ∘ a
  let L := (fderiv ℂ z x).toLinearMap.comp e.symm.toLinearMap
  exact ⟨metricFSPull (z x) L,fun u v =>
    (systemCurvature_frame H Q p hp hn hQ (x := x) (a := a) ha (e.symm u) (e.symm v)).symm⟩

variable [Fintype ι] [DecidableEq ι]

def metricCompression (B : MetricSesq E) (T : W →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ W) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => B (T (b i)) (T (b j))

omit [DecidableEq ι] in
theorem metricCompression_inner (T : W →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ W) :
    metricCompression (innerₛₗ ℂ) T b = gram ℂ (fun i => T (b i)) := rfl

omit [DecidableEq ι] in
theorem metricSesq_sum (B : MetricSesq E) (a : ι → E) (x y : ι → ℂ) :
    B (∑ i, x i • a i) (∑ j, y j • a j) =
      ∑ i, ∑ j, conj (x i) * (y j * B (a i) (a j)) := by
  rw [map_sum B,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul]

theorem metricCompression_factor (B : MetricSesq E) (T : W →ₗ[ℂ] E) (R : W →ₗ[ℂ] W)
    (b : OrthonormalBasis ι ℂ W) :
    let X := LinearMap.toMatrix b.toBasis b.toBasis R
    metricCompression B (T.comp R) b = Xᴴ * metricCompression B T b * X := by
  let X := LinearMap.toMatrix b.toBasis b.toBasis R
  have he (i : ι) : T (R (b i)) = ∑ k, X k i • T (b k) := by
    have h := congrArg T (b.sum_repr (R (b i)))
    rw [map_sum] at h
    simpa only [map_smul,X,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
      using h.symm
  ext i j
  change B (T (R (b i))) (T (R (b j))) = (Xᴴ * metricCompression B T b * X) i j
  rw [he i,he j,metricSesq_sum,Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [metricCompression,Matrix.of_apply,mul_comm (X l j)]
  rfl

theorem metricCompression_det (B : MetricSesq E) (T : W →ₗ[ℂ] E)
    (R : W →ₗ[ℂ] W) (b : OrthonormalBasis ι ℂ W) :
    (metricCompression B (T.comp R) b).det =
      (‖LinearMap.det R‖^2:ℝ) * (metricCompression B T b).det := by
  rw [metricCompression_factor,det_mul,det_mul,det_conjTranspose,LinearMap.det_toMatrix,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  change conj _ * _ * _ = _
  ring

theorem metric_complex_factor [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    {L : W →ₗ[ℂ] E} (hL : Function.Injective L) :
    ∃ (J : W →ₗᵢ[ℂ] E) (T : W →ₗ[ℂ] W), L = J.toLinearMap.comp T := by
  let V := LinearMap.range L
  have he : finrank ℂ V = finrank ℂ W := LinearMap.finrank_range_of_inj hL
  let e := (stdOrthonormalBasis ℂ W).equiv (stdOrthonormalBasis ℂ V) (finCongr he.symm)
  let J := V.subtypeₗᵢ.comp e.toLinearIsometry
  let T := e.symm.toLinearEquiv.toLinearMap.comp L.rangeRestrict
  exact ⟨J,T,LinearMap.ext fun x => (congrArg Subtype.val (e.apply_symm_apply
    (L.rangeRestrict x))).symm⟩

theorem metricCompression_orthonormal (T : W →ₗᵢ[ℂ] E) (b : OrthonormalBasis ι ℂ W) :
    metricCompression (innerₛₗ ℂ) T.toLinearMap b = 1 := by
  ext i j
  change inner ℂ (T (b i)) (T (b j)) = _
  rw [T.inner_map_map,b.inner_eq_ite,Matrix.one_apply]

end
end Bogomolov
