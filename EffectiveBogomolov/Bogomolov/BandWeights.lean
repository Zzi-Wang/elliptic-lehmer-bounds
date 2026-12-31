import Bogomolov.GramAxes
import Bogomolov.SpectralLift

/-! Positivity of the spectral weights by approximation using
genuine endomorphisms of the polarized group. -/
namespace Bogomolov
open Module Filter Topology Polynomial
noncomputable section
variable {ι : Type*} [Fintype ι] {q w : ι → ℝ}

theorem weight_band_limit {a : ℕ → ι → ℝ} (w : ι → ℝ) {i : ι}
    (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (if q j = q i then (1:ℝ) else 0))) :
    Tendsto (fun n => ∑ j, (a n j)^2 * w j) atTop (𝓝 (∑ j ∈ band q i, w j)) := by
  have h := tendsto_finsetSum Finset.univ (fun j _ => ((ha j).pow 2).mul_const (w j))
  simpa only [ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),ite_mul,one_mul,zero_mul,
    ← Finset.sum_filter,band] using h

theorem band_sum_nonneg (hs : ∀ i, 0 ≤ ∑ j ∈ band q i, w j)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (q i)) : 0 ≤ ∑ j, f (q j) * w j := by
  have he : ∀ i ∈ (Finset.univ : Finset ι), q i ∈ Finset.univ.image q :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to he]
  refine Finset.sum_nonneg fun x hx => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  refine (mul_nonneg (hf i) (hs i)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [band_eq q hj]

theorem band_sum_le (hs : ∀ i, 0 ≤ ∑ j ∈ band q i, w j)
    (f : ℝ → ℝ) (hf : ∀ i, f (q i) ≤ 1) :
    ∑ j, f (q j) * w j ≤ ∑ j, w j := by
  have h := band_sum_nonneg hs (fun x => 1 - f x) (fun i => sub_nonneg.mpr (hf i))
  simpa only [sub_mul,one_mul,Finset.sum_sub_distrib,sub_nonneg] using h

variable {E R V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Ring R]
    {F : V → R →+* Module.End ℝ E} {Q : V → Module.End ℝ E}
    {n : ℕ} {u : R} (q : ι → ℝ) (b : V → OrthonormalBasis ι ℝ E)
    (he : ∀ v i, Q v (b v i) = q i • b v i)
    (hn : 0 < n) (hu : ∀ v, F v u = (n:ℝ) • Q v)
    (v : V) (L : Module.End ℝ E →ₗ[ℝ] ℝ)
    (hp : ∀ z, 0 ≤ L (polarizationGram (F v z)))

include he hn hu hp in
theorem spectral_band_nonneg (i : ι) : 0 ≤ ∑ j ∈ band q i, L (axisEnd (b v) j) := by
  obtain ⟨N,c,a,_,_,_,ha⟩ := rational_spectral_approx q i
  apply ge_of_tendsto' (weight_band_limit (a := fun n j => (polyOf (castVector (a n))).eval (q j))
    _ ha)
  intro k
  obtain ⟨d,z,hd,hz⟩ := lift_spectral_actions q b he hn hu (a k)
  have h := hp z
  rw [gram_eval (b v) _ _ _ (hz v)] at h
  simp only [mul_pow,mul_assoc,← Finset.mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end
end Bogomolov

