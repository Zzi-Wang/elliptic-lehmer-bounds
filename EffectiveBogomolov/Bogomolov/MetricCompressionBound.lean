import Bogomolov.MetricCompress

/-! Uniform comparison of the determinant of a perturbed inner product on
all complex subspaces. The change-of-basis factors cancel, even when the
parametrization is very poorly conditioned. -/

open Matrix Module
open scoped ComplexInnerProductSpace ComplexConjugate
namespace Bogomolov
noncomputable section

theorem metric_det_continuity (ι : Type*) [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix ι ι ℂ, (∀ i j, ‖M i j - (1 : Matrix ι ι ℂ) i j‖ < δ) →
      1 - ε ≤ M.det.re ∧ M.det.re ≤ 1 + ε := by
  have h : Continuous (fun f : ι → ι → ℂ => (Matrix.of f).det.re) :=
    Complex.continuous_re.comp (Continuous.matrix_det (continuous_matrix
      fun i j => (continuous_apply j).comp (continuous_apply i)))
  obtain ⟨δ,hδ,hM⟩ := Metric.continuous_iff.mp h (fun i j => (1 : Matrix ι ι ℂ) i j) ε hε
  refine ⟨δ,hδ,fun M hm => ?_⟩
  have h' := hM (fun i j => M i j) ((dist_pi_lt_iff hδ).mpr
    fun i => (dist_pi_lt_iff hδ).mpr fun j => by rw [dist_eq_norm]; exact hm i j)
  change dist M.det.re (1 : Matrix ι ι ℂ).det.re < ε at h'
  rw [det_one,Complex.one_re,Real.dist_eq,abs_lt] at h'
  constructor <;> linarith

variable {E W ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype κ] [Fintype ι] [DecidableEq ι]

theorem metricSesq_unit_bound (B : MetricSesq E) (b : OrthonormalBasis κ ℂ E) {δ : ℝ}
    (hB : ∀ i j, ‖B (b i) (b j)‖ ≤ δ)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖B x y‖ ≤ (Fintype.card κ : ℝ)^2 * δ := by
  have hb (z : E) (hz : ‖z‖ = 1) (i : κ) : ‖b.repr z i‖ ≤ 1 := by
    rw [b.repr_apply_apply]
    simpa only [b.norm_eq_one,hz,one_mul] using (norm_inner_le_norm (𝕜 := ℂ) (b i) z)
  rw [← b.sum_repr x, ← b.sum_repr y,metricSesq_sum]
  calc
    _ ≤ ∑ _i : κ, ∑ _j : κ, δ := by
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_mul,norm_mul,Complex.norm_conj]
      apply le_trans _ (hB i j)
      simpa only [one_mul] using (mul_le_mul (hb x hx i)
        (mul_le_mul_of_nonneg_right (hb y hy j) (norm_nonneg (B (b i) (b j))))
        (by positivity) zero_le_one)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem metricCompression_bound [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    (b : OrthonormalBasis κ ℂ E) (w : OrthonormalBasis ι ℂ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : MetricSesq E,
      (∀ i j, ‖B (b i) (b j) - inner ℂ (b i) (b j)‖ ≤ η) →
      ∀ T : W →ₗ[ℂ] E, Function.Injective T →
        (1 - ε) * (gram ℂ (fun i => T (w i))).det.re ≤ (metricCompression B T w).det.re ∧
        (metricCompression B T w).det.re ≤ (1 + ε) * (gram ℂ (fun i => T (w i))).det.re := by
  obtain ⟨δ,hδ,hd⟩ := metric_det_continuity ι hε
  let a := (Fintype.card κ : ℝ)^2
  let η := δ / (a + 1)
  have ha : 0 ≤ a := sq_nonneg _
  have hη : 0 < η := by unfold η; positivity
  have hs : a * η < δ := by
    have he : (a + 1) * η = δ := mul_div_cancel₀ δ (by positivity)
    linarith
  refine ⟨η,hη,fun B hB T hT => ?_⟩
  obtain ⟨J,R,rfl⟩ := metric_complex_factor hT
  have he := hd (metricCompression B J.toLinearMap w) (fun i j => by
    rw [← metricCompression_orthonormal J w]
    apply lt_of_le_of_lt _ hs
    have hsmall : ∀ i j, ‖(B - (innerₛₗ ℂ : MetricSesq E)) (b i) (b j)‖ ≤ η := by
      simp only [LinearMap.sub_apply,innerₛₗ_apply_apply]; exact hB
    have hh := metricSesq_unit_bound (B - (innerₛₗ ℂ : MetricSesq E)) b hsmall
      (x := J (w i)) (y := J (w j)) (by rw [J.norm_map,w.norm_eq_one])
      (by rw [J.norm_map,w.norm_eq_one])
    simpa only [metricCompression,Matrix.of_apply,LinearMap.sub_apply,LinearIsometry.coe_toLinearMap]
      using hh)
  rw [← metricCompression_inner,metricCompression_det,metricCompression_det,
    metricCompression_orthonormal,det_one,mul_one,Complex.ofReal_re,Complex.re_ofReal_mul]
  constructor
  · rw [mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left he.1 (sq_nonneg _)
  · rw [mul_comm (1 + ε)]
    exact mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)

theorem metricCompression_scaled [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    (b : OrthonormalBasis κ ℂ E) (w : OrthonormalBasis ι ℂ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∀ B : MetricSesq E,
      (∀ i j, ‖B (b i) (b j) - (q:ℂ) * inner ℂ (b i) (b j)‖ ≤ q * η) →
      ∀ T : W →ₗ[ℂ] E, Function.Injective T →
        (1 - ε) * q^Fintype.card ι * (gram ℂ (fun i => T (w i))).det.re ≤
          (metricCompression B T w).det.re ∧
        (metricCompression B T w).det.re ≤
          (1 + ε) * q^Fintype.card ι * (gram ℂ (fun i => T (w i))).det.re := by
  obtain ⟨η,hη,hd⟩ := metricCompression_bound b w hε
  refine ⟨η,hη,fun q hq B hB T hT => ?_⟩
  let B' : MetricSesq E := (q:ℂ)⁻¹ • B
  have hn : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hu : ∀ i j, ‖B' (b i) (b j) - inner ℂ (b i) (b j)‖ ≤ η := by
    intro i j
    have he : B' (b i) (b j) - inner ℂ (b i) (b j) =
        (q:ℂ)⁻¹ * (B (b i) (b j) - (q:ℂ) * inner ℂ (b i) (b j)) := by
      rw [mul_sub,inv_mul_cancel_left₀ hn]
      simp only [B',LinearMap.smul_apply,smul_eq_mul]
    rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    exact (inv_mul_le_iff₀ hq).mpr (hB i j)
  have hv := hd B' hu T hT
  have he : metricCompression B T w = (q:ℂ) • metricCompression B' T w := by
    ext i j
    simp only [metricCompression,B',Matrix.of_apply,Matrix.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [he,Matrix.det_smul,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  constructor
  · rw [mul_comm (1-ε),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.1 (pow_nonneg hq.le _)
  · rw [mul_comm (1+ε),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.2 (pow_nonneg hq.le _)

end
end Bogomolov
