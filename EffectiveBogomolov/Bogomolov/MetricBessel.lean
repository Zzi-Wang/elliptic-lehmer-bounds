import Bogomolov.MetricOffMoment

/-! Bessel's inequality for a vector and its quarter turn in a complex
tangent plane. This keeps the correct factor of two in the vertical
Dirichlet inequality for either addition or subtraction. -/

open MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {ι κ : Type*} [Fintype κ]

theorem metric_bessel_pair (u v a : κ → ℝ) (h : ∑ k, u k^2 = ∑ k, v k^2)
    (ho : ∑ k, u k * v k = 0) :
    (∑ k, u k * a k)^2 + (∑ k, v k * a k)^2 ≤
      (∑ k, u k^2) * (∑ k, a k^2) := by
  let A := ∑ k, u k * a k
  let B := ∑ k, v k * a k
  by_cases hp : A^2+B^2 = 0
  · change A^2+B^2 ≤ _
    rw [hp]
    positivity
  have he : ∑ k, (A*u k + B*v k)^2 = (A^2+B^2) * ∑ k, u k^2 := by
    have hs (k : κ) : (A*u k + B*v k)^2 =
        A^2*u k^2 + B^2*v k^2 + (2*A*B)*(u k*v k) := by ring
    simp_rw [hs,Finset.sum_add_distrib,← Finset.mul_sum,← h,ho]
    ring
  have hc : ∑ k, (A*u k + B*v k)*a k = A^2+B^2 := by
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (show A*A + B*B = A^2+B^2 by ring)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A*u k + B*v k) a
  rw [hc,he,sq (A^2+B^2),mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (lt_of_le_of_ne (by positivity) (Ne.symm hp))

theorem metric_cauchy_pairs (s : Finset ι) (a b c d : ι → ℝ) :
    (∑ i ∈ s, (a i * c i + b i * d i))^2 ≤
      (∑ i ∈ s, (a i^2 + b i^2)) * ∑ i ∈ s, (c i^2 + d i^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ Finset.univ)
    (fun p : ι × Bool => if p.2 then a p.1 else b p.1)
    (fun p : ι × Bool => if p.2 then c p.1 else d p.1)
  simpa only [Finset.sum_product,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] using h

variable {E X : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    {x y : X}

def TorusSample.frameDot (u : E) (x : X) (a : κ → ℝ) :=
  ∑ k, ⟪u,M.T x k⟫ * a k

def TorusSample.frameCross (x y : X) (a b : κ → ℝ) :=
  ∑ i ∈ B, (M.frameDot (M.b i) x a * M.frameDot (M.b i) y b +
    M.frameDot (J (M.b i)) x a * M.frameDot (J (M.b i)) y b)

theorem TorusSample.rotation_pairing (hJ : ∀ z, J (J z) = -z)
    (ho : Orthonormal ℝ (M.T x)) (hp : ∀ z ∈ M.plane x, J z ∈ M.plane x)
    (u v : E) :
    (∑ k, ⟪J u,M.T x k⟫ * ⟪J v,M.T x k⟫) = ∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫ := by
  have h (a b : E) : (∑ k, ⟪a,M.T x k⟫ * ⟪b,M.T x k⟫) = ⟪a,M.tangentProjection b x⟫ := by
    simp only [tangentProjection,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [h,h,← M.projection_on_plane ho,← M.projection_on_plane ho,projection_complex J _ hJ hp,
    J.inner_map_map]

theorem TorusSample.frameDot_bound (hJ : ∀ z, J (J z) = -z)
    (ho : Orthonormal ℝ (M.T x)) (hp : ∀ z ∈ M.plane x, J z ∈ M.plane x)
    (a : κ → ℝ) :
    (∑ i ∈ B, (M.frameDot (M.b i) x a ^ 2 + M.frameDot (J (M.b i)) x a ^ 2)) ≤
      M.partialTrace B x * ∑ k, a k^2 := by
  rw [partialTrace,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := M.rotation_pairing J hJ ho hp (M.b i) (M.b i)
  have hz := M.rotation_pairing J hJ ho hp (M.b i) (J (M.b i))
  simp only [hJ,inner_neg_left,neg_mul,Finset.sum_neg_distrib,
    mul_comm (inner ℝ (J (M.b i)) _)] at hz
  rw [entry,projection_diag]
  exact metric_bessel_pair _ _ _ (by simpa only [sq] using hh.symm) (by linarith)

theorem TorusSample.frameCross_bound (hJ : ∀ z, J (J z) = -z)
    (ox : Orthonormal ℝ (M.T x)) (oy : Orthonormal ℝ (M.T y))
    (hx : ∀ z ∈ M.plane x, J z ∈ M.plane x) (hy : ∀ z ∈ M.plane y, J z ∈ M.plane y)
    (a b : κ → ℝ) :
    2 * |M.frameCross J B x y a b| ≤
      (∑ k, a k^2) * M.partialTrace B y + M.partialTrace B x * (∑ k, b k^2) := by
  have hx' := M.frameDot_bound J B hJ ox hx a
  have hy' := M.frameDot_bound J B hJ oy hy b
  have h : M.frameCross J B x y a b ^ 2 ≤
      (M.partialTrace B x * ∑ k, a k^2) * (M.partialTrace B y * ∑ k, b k^2) :=
    (metric_cauchy_pairs B (fun i => M.frameDot (M.b i) x a)
      (fun i => M.frameDot (J (M.b i)) x a) (fun i => M.frameDot (M.b i) y b)
      (fun i => M.frameDot (J (M.b i)) y b)).trans
      (mul_le_mul hx' hy' (by positivity) (mul_nonneg (trace_nonneg M B x) (by positivity)))
  have h₁ := trace_nonneg M B x
  have h₂ := trace_nonneg M B y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  nlinarith only [h,sq_nonneg ((∑ k, a k^2) * M.partialTrace B y -
    M.partialTrace B x * (∑ k, b k^2))]

end
end Bogomolov
