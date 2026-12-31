import Bogomolov.GaussianOperator

/-! The anisotropic heat operator at time s after isotropic smoothing at R².
An arbitrary orthonormal frame is used independently of the period lattice. -/
open MeasureTheory ProbabilityTheory Module Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)

def axes (w : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, (innerSL ℝ (b i)).smulRight (w i • b i)

theorem axes_basis (w : ι → ℝ) (i : ι) : axes b w (b i) = w i • b i := by
  classical
  rw [axes,sum_apply,Finset.sum_eq_single i]
  · simp [innerSL_apply_apply ℝ,b.norm_eq_one]
  · intro j _ h
    simp [innerSL_apply_apply ℝ,b.orthonormal.inner_eq_zero h]
  · simp

theorem axes_const (c : ℝ) (z : E) : axes b (fun _ => c) z = c • z := by
  conv_lhs => arg 2; rw [← b.sum_repr' z]
  rw [map_sum]
  simp_rw [map_smul,axes_basis,smul_comm _ c]
  rw [← Finset.smul_sum,b.sum_repr']

variable [FiniteDimensional ℝ E]

theorem axes_norm (w : ι → ℝ) (k : E) :
    ‖(axes b w).adjoint k‖^2 = ∑ i, w i ^ 2 * ⟪b i,k⟫^2 := by
  rw [← b.sum_sq_inner_right]
  simp_rw [ContinuousLinearMap.adjoint_inner_right,axes_basis,real_inner_smul_left,mul_pow]

def energy (q : ι → ℝ) (k : E) := ∑ i, q i * ⟪b i,k⟫^2

omit [FiniteDimensional ℝ E] in
theorem energy_pos {q : ι → ℝ} (hq : ∀ i, 0 < q i) {k : E} (hk : k ≠ 0) :
    0 < energy b q k := by
  have h : 0 < ∑ i, ⟪b i,k⟫^2 := by rw [b.sum_sq_inner_right]; positivity
  obtain ⟨i,hi,hi'⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)) ⟨i,hi,mul_pos (hq i) hi'⟩

def width (q : ι → ℝ) (R s : ℝ) (i : ι) := √(R^2+s*q i)

omit [Fintype ι] in
theorem width_pos {q : ι → ℝ} {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hq : ∀ i, 0 < q i) (i : ι) : 0 < width q R s i := by
  have := hq i
  unfold width
  positivity

def heatAxes (q : ι → ℝ) (R s : ℝ) := axes b (fun i => √2 * width q R s i)

def thirdAxes (q : ι → ℝ) (R s : ℝ) := axes b (fun i => √(2/3)*width q R s i)

theorem heat_norm {q : ι → ℝ} (hq : ∀ i, 0 < q i) (R : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (k : E) :
    ‖(heatAxes b q R s).adjoint k‖^2 = 2*(R^2*‖k‖^2 + s*energy b q k) := by
  rw [heatAxes,axes_norm,energy,← b.sum_sq_inner_right,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hq i
  rw [mul_pow,width,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
  ring

theorem thirds_norm (q : ι → ℝ) (R s : ℝ) (k : E) :
    ‖(heatAxes b q R s).adjoint k‖^2 = 3*‖(thirdAxes b q R s).adjoint k‖^2 := by
  rw [heatAxes,thirdAxes,axes_norm,axes_norm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]
  ring

variable [MeasurableSpace E] [BorelSpace E] {Γ : AddSubgroup E} {f : E → ℝ}

def evolve (q : ι → ℝ) (R s : ℝ) (f : E → ℝ) :=
  blur (heatAxes b q R s) f

theorem evolve_mode {q : ι → ℝ} (hq : ∀ i, 0 < q i) (R : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (k : E) (a : ℝ) :
    evolve b q R s (wave k a) =
      fun x => Real.exp (-(R^2*‖k‖^2+s*energy b q k)) * wave k a x := by
  rw [evolve,blur_mode,heat_norm b hq R hs]
  rw [show -(2*(R^2*‖k‖^2+s*energy b q k))/2 = -(R^2*‖k‖^2+s*energy b q k) by ring]

theorem Trig.evolve (hf : Trig Γ f) (q : ι → ℝ) (R s : ℝ) :
    Trig Γ (Bogomolov.evolve b q R s f) := hf.blur _

omit [BorelSpace E] in
theorem evolve_zero (q : ι → ℝ) {R : ℝ} (hR : 0 < R) (f : E → ℝ) (x : E) :
    evolve b q R 0 f x = ∫ z, f (x + displacement R z) ∂stdGaussian E := by
  unfold evolve blur heatAxes width
  simp only [zero_mul,add_zero,Real.sqrt_sq hR.le,axes_const,displacement]

end
end Bogomolov
