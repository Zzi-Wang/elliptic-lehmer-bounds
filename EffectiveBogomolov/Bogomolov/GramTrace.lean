import Bogomolov.GramBound

/-! The first mixed degree of a normalized spectral approximation. -/
namespace Bogomolov
open Module Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OrthonormalBasis ι ℝ E)
    {Q T : Module.End ℝ E} {q f : ι → ℝ} {a : ℝ}

theorem gram_axis_action (ht : ∀ i, T (e i) = f i • e i) (i : ι) :
    polarizationGram T (e i) = (f i)^2 • e i := by
  rw [gram_axes e T f ht,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply,axisEnd_apply,ite_eq_left rfl]
  · intro j _ hj
    rw [LinearMap.smul_apply,axisEnd_apply,ite_eq_right (Ne.symm hj),smul_zero]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem gram_trace_formula (hq : ∀ i, Q (e i) = q i • e i)
    (ht : ∀ i, T (e i) = (a*f i) • e i) :
    LinearMap.trace ℝ E (Q * polarizationGram T) = a^2 * ∑ j, (f j)^2 * q j := by
  rw [LinearMap.trace_eq_sum_inner _ e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪e j,Q (polarizationGram T (e j))⟫ = _
  rw [gram_axis_action e ht,map_smul,hq,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,e.norm_eq_one]
  ring

theorem band_trace_limit (q : ι → ℝ) (D : ℝ) {r : ℝ} (hr : 0 < r)
    {T : ℕ → Module.End ℝ E} (hq : ∀ i, Q (e i) = q i • e i)
    {a h : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (f : ℕ → ι → ℝ) (ht : ∀ k i, T k (e i) = (a k*f k i) • e i)
    {i : ι} (hf : ∀ j, Tendsto (fun k => f k j) atTop
      (𝓝 (if q j = q i then (1:ℝ) else 0)))
    (hh : ∀ k, D * (LinearMap.trace ℝ E (Q * polarizationGram (T k)) / 2) = r * h k) :
    Tendsto (fun k => h k / (a k)^2) atTop (𝓝 (bandDegree q D r i)) := by
  have hsum : ∑ j ∈ band q i, q j = (↑(band q i).card:ℝ)*q i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hj => band_eq q hj
  have hlim := ((weight_band_limit (a := f) q hf).mul_const D).div_const (2*r)
  rw [hsum] at hlim
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  have h₁ := hh k
  rw [gram_trace_formula e hq (f := f k) (ht k)] at h₁
  have hk := ha k
  field_simp
  linarith

end
end Bogomolov

