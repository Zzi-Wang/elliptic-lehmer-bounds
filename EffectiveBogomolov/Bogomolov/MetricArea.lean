import Bogomolov.MetricMesh
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Period volume of the canonical polarization. The squared covolume
is the absolute determinant of the alternating matrix of integral
period pairings. All Euclidean coordinates are orthonormal for the
canonical metric, including when its original Lie-space norm differs. -/

open MeasureTheory Matrix Module ZSpan
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) (J : E ≃ₗᵢ[ℝ] E)

def periodPairing (J : E ≃ₗᵢ[ℝ] E) (b : Basis ι ℝ E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ⟪J (b i),b j⟫

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem metric_gram_matrix (p q : ι → E) :
    (a.toBasis.toMatrix p)ᵀ * a.toBasis.toMatrix q = Matrix.of fun i j => ⟪p i,q j⟫ := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,of_apply]
  refine Eq.trans ?_ (a.sum_inner_mul_inner (p i) (q j))
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (a k) (p i)]

omit [FiniteDimensional ℝ E] in
theorem metric_gram_rotation (p : ι → E) :
    |a.toBasis.det (J ∘ p)| = |a.toBasis.det p| := by
  have h : (a.toBasis.toMatrix (J ∘ p))ᵀ * a.toBasis.toMatrix (J ∘ p) =
      (a.toBasis.toMatrix p)ᵀ * a.toBasis.toMatrix p := by
    rw [metric_gram_matrix,metric_gram_matrix]
    simp only [Function.comp_apply,J.inner_map_map]
  have he := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,det_transpose,← sq,← sq] at he
  rw [Basis.det_apply,Basis.det_apply]
  exact (sq_eq_sq_iff_abs_eq_abs ..).mp he

variable [MeasurableSpace E] [BorelSpace E]

theorem metric_cell_volume :
    volume.real (ZSpan.fundamentalDomain b) = |a.toBasis.det b| := by
  have hu : volume.real (ZSpan.fundamentalDomain a.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped a.toBasis volume)]
    change (volume (parallelepiped ℝ a)).toReal = 1
    rw [a.volume_parallelepiped,ENNReal.toReal_one]
  rw [measureReal_fundamentalDomain b volume a.toBasis,hu,mul_one]

include a in
theorem metric_cell_square :
    volume.real (ZSpan.fundamentalDomain b)^2 = |(periodPairing J b).det| := by
  have h : (a.toBasis.toMatrix (J ∘ b))ᵀ * a.toBasis.toMatrix b = periodPairing J b :=
    metric_gram_matrix a (J ∘ b) b
  rw [metric_cell_volume a,← h,det_mul,det_transpose,abs_mul,
    ← Basis.det_apply,← Basis.det_apply,metric_gram_rotation,sq]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (e : polarizationSpace H ≃ₗ[ℝ] E) (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metric_period_pair_integral (hQ : Q.represents P) (x y : E)
    (hx : x ∈ geoPeriods H e) (hy : y ∈ geoPeriods H e) :
    ∃ n : ℤ, ⟪canonicalRotation H Q e he x,y⟫ = (n:ℝ) := by
  rw [canonicalRotation_area]
  exact metricOmega_integral H Q hQ _ _ hx hy

omit [MeasurableSpace E] [BorelSpace E] in
theorem metric_period_basis_mem (i : Fin (2 * ambientDim P)) :
    geoPeriodBasis H e i ∈ geoPeriods H e := by
  rw [geoPeriodBasis_span]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem metric_period_area :
    volume.real (geoCell H e)^2 =
      |(periodPairing (canonicalRotation H Q e he) (geoPeriodBasis H e)).det| := by
  let c := (stdOrthonormalBasis ℝ E).reindex (finCongr (geoUniform_dimension H e))
  exact metric_cell_square c _ _

theorem metric_period_matrix (hQ : Q.represents P) :
    ∃ B : Matrix (Fin (2*ambientDim P)) (Fin (2*ambientDim P)) ℤ, Bᵀ = -B ∧
      (∀ i j, (B i j:ℝ) = ⟪canonicalRotation H Q e he (geoPeriodBasis H e i),
        geoPeriodBasis H e j⟫) ∧ volume.real (geoCell H e)^2 = |(B.det:ℝ)| := by
  choose b hb using fun i j => metric_period_pair_integral H Q e he hQ _ _
    (metric_period_basis_mem H e i) (metric_period_basis_mem H e j)
  let B := Matrix.of b
  refine ⟨B,?_,fun i j => (hb i j).symm,?_⟩
  · ext i j
    change b j i = -b i j
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_neg,← hb,← hb,canonicalRotation_area,canonicalRotation_area,
      metricOmega_skew H Q hQ]
  · have h : (Int.castRingHom ℝ).mapMatrix B =
        periodPairing (canonicalRotation H Q e he) (geoPeriodBasis H e) := by
      ext i j
      exact (hb i j).symm
    rw [metric_period_area H Q e he,← h,← RingHom.map_det]
    rfl

end
end Bogomolov
