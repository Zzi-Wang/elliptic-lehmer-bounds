import Bogomolov.FlowDerivative

/-! Tangential differentiation in a frame. The frame at a point may
depend measurably on that point and need not be continuous. -/
namespace Bogomolov
open MeasureTheory Module Real Set
open scoped RealInnerProductSpace
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ E)
    {Γ : AddSubgroup E} {f : E → ℝ}

def projection (T : X → κ → E) (i j : ι) (x : X) :=
  ∑ k, ⟪b i,T x k⟫ * ⟪b j,T x k⟫

def tangentSq (T : X → κ → E) (p : X → E) (f : E → ℝ) (x : X) :=
  ∑ k, direction (T x k) f (p x) ^ 2

theorem projection_diag (T : X → κ → E) (i : ι) (x : X) :
    projection b T i i x = ∑ k, ⟪b i,T x k⟫^2 := by simp [projection,sq]

theorem projection_diag_le {T : X → κ → E} (x : X) (ho : Orthonormal ℝ (T x)) (i : ι) :
    projection b T i i x ≤ 1 := by
  have h := ho.sum_inner_products_le (b i) (s := Finset.univ)
  simpa only [projection_diag,Real.norm_eq_abs,sq_abs,real_inner_comm _ (b i),
    b.norm_eq_one,one_pow] using h

theorem projection_bound {T : X → κ → E} (x : X) (ho : Orthonormal ℝ (T x)) (i j : ι) :
    |projection b T i j x| ≤ 1 := by
  have h : projection b T i j x ^ 2 ≤ projection b T i i x * projection b T j j x := by
    rw [projection_diag,projection_diag]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hn : 0 ≤ projection b T j j x := by rw [projection_diag]; positivity
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact h.trans ((mul_le_of_le_one_left hn (projection_diag_le b x ho i)).trans
    (projection_diag_le b x ho j))

theorem expand_direction (v : E) (f : E → ℝ) (y : E) :
    direction v f y = ∑ j, ⟪b j,v⟫ * direction (b j) f y := by
  unfold direction
  conv_lhs => arg 2; rw [← b.sum_repr' v]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem column_divergence (T : X → κ → E) (p : X → E) (hf : Trig Γ f)
    (i : ι) (x : X) :
    (∑ k, ⟪T x k, fderiv ℝ (fun y => direction (b i) f y • b i) (p x) (T x k)⟫) =
      ∑ j, projection b T i j x * hess b f i j (p x) := by
  have he (k : κ) :
      ⟪T x k, fderiv ℝ (fun y => direction (b i) f y • b i) (p x) (T x k)⟫ =
        ∑ j, (⟪b i,T x k⟫ * ⟪b j,T x k⟫) * hess b f i j (p x) := by
    rw [fderiv_smul_const ((hf.direction (b i)).diff (p x)),
      ContinuousLinearMap.smulRight_apply,real_inner_smul_right,real_inner_comm (T x k) (b i)]
    change direction (T x k) (direction (b i) f) (p x) * _ = _
    rw [expand_direction b,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by unfold hess; ring
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [projection,Finset.sum_mul]

theorem tangent_sq_bound (T : X → κ → E) (p : X → E) (f : E → ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {B : ℝ} (x : X)
    (hb : ∀ i, |direction (b i) f (p x)| ≤ B / w i) :
    tangentSq T p f x ≤ (Fintype.card ι : ℝ)*B^2 *
      (∑ i, projection b T i i x / w i ^ 2) := by
  have h1 : (∑ i, (direction (b i) f (p x) * w i)^2) ≤
      (Fintype.card ι : ℝ)*B^2 := by
    have h (i : ι) : (direction (b i) f (p x) * w i)^2 ≤ B^2 := by
      have hle : |direction (b i) f (p x) * w i| ≤ B := by
        rw [abs_mul,abs_of_pos (hw i)]
        exact (le_div_iff₀ (hw i)).mp (hb i)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  have h2 (k : κ) : direction (T x k) f (p x)^2 ≤
      (Fintype.card ι : ℝ)*B^2 * (∑ i, (⟪b i,T x k⟫ / w i)^2) := by
    have e : direction (T x k) f (p x) =
        ∑ i, (direction (b i) f (p x) * w i) * (⟪b i,T x k⟫ / w i) := by
      rw [expand_direction b]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hw i
      field_simp
    rw [e]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun k _ => h2 k)).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [projection_diag,Finset.sum_div,div_pow,le_refl]

variable [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {T : X → κ → E} {p : X → E}

/-- Stationarity for periodic C¹ vector fields on the ambient torus. -/
def TorusStationary (Γ : AddSubgroup E) (ρ : Measure X) (p : X → E)
    (T : X → κ → E) : Prop :=
  ∀ V : E → E, ContDiff ℝ 1 V → (∀ y ∈ Γ, ∀ z, V (y+z) = V z) →
    ∫ x, ∑ k, ⟪T x k,fderiv ℝ V (p x) (T x k)⟫ ∂ρ = 0

theorem projection_integrable (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (i j : ι) :
    Integrable (projection b T i j) ρ := by
  refine Integrable.of_bound ?_ 1 (ho.mono fun x hx => ?_)
  · have hm : Measurable (projection b T i j) := by
      unfold projection
      fun_prop
    exact hm.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact projection_bound b x hx i j

theorem projection_pair_integrable (hp : Measurable p)
    (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hf : Trig Γ f) (i j : ι) :
    Integrable (fun x => projection b T i j x * f (p x)) ρ := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact (projection_integrable b hT ho i j).mul_bdd
    (hf.smooth.continuous.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)

theorem TorusStationary.column (h : TorusStationary Γ ρ p T) (hp : Measurable p)
    (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hf : Trig Γ f) (i : ι) :
    ∑ j, ∫ x, projection b T i j x * hess b f i j (p x) ∂ρ = 0 := by
  have hd : ContDiff ℝ 1 (direction (b i) f) :=
    (hf.direction _).smooth.of_le (by simp)
  have ht := h (fun y => direction (b i) f y • b i) (hd.smul contDiff_const)
    (fun _ hy z => by rw [(hf.direction _).periodic hy z])
  simp_rw [column_divergence b T p hf i] at ht
  rw [integral_finsetSum _ (fun j _ =>
    projection_pair_integrable b hp hT ho (hf.hess b i j) i j)] at ht
  exact ht

end
end Bogomolov
