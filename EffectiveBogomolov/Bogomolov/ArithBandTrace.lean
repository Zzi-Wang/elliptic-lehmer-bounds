import Bogomolov.ArithSurfaceGram
import Bogomolov.GramTrace

/-! Spectral limits of the diagonal and mixed traces needed for
the two cut degrees. The original mean has eigenvalues q, and the
mean on the complete intersection curve has eigenvalues q/r. -/
namespace Bogomolov
open Module LinearMap Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OrthonormalBasis ι ℝ E)
    {Q U V : Module.End ℝ E} {q f g : ι → ℝ} {r a b : ℝ} {i j : ι}

theorem arithAxisTrace_eval (hq : ∀ k, Q (e k) = (q k/r) • e k)
    (hu : ∀ k, U (e k) = (a*f k) • e k) :
    arithAxisTrace Q (polarizationGram U) =
      a^2 * (∑ k, (f k)^2 * (q k/r)) / 2 := by
  rw [arithAxisTrace,gram_trace_formula e (q := fun k => q k/r) hq (f := f) hu]

theorem arithBlockTrace_eval (hq : ∀ k, Q (e k) = (q k/r) • e k)
    (hu : ∀ k, U (e k) = (a*f k) • e k) (hv : ∀ k, V (e k) = (b*g k) • e k) :
    arithBlockTrace Q (polarizationGram U) (polarizationGram V) =
      a^2 * b^2 * (∑ k, (f k*g k)^2 * (q k/r)^2) / 2 := by
  rw [arithBlockTrace,trace_eq_sum_inner _ e,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  change ⟪e k,Q (polarizationGram U (Q (polarizationGram V (e k))))⟫ = _
  simp only [gram_axis_action e hv,gram_axis_action e hu,map_smul,hq,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
  ring

theorem arith_band_sum (q : ι → ℝ) (i : ι) (r : ℝ) :
    (∑ k ∈ band q i, q k/r) / 2 = bandDegree q 1 r i := by
  have he : ∑ k ∈ band q i, q k/r = ∑ _k ∈ band q i, q i/r :=
    sum_congr rfl (fun _ hk => by rw [band_eq q hk])
  rw [he,sum_const,nsmul_eq_mul,bandDegree]
  ring

theorem arith_band_pair_sum (q : ι → ℝ) (i j : ι) (r : ℝ) :
    (∑ k, ((if q k = q i then (1:ℝ) else 0) *
      (if q k = q j then (1:ℝ) else 0))^2 * (q k/r)^2) / 2 =
      shift q r i j * bandDegree q 1 r j := by
  unfold shift
  by_cases h : q i = q j
  · rw [h,ite_eq_left rfl,← arith_band_sum]
    have he (k : ι) :
        ((if q k = q j then (1:ℝ) else 0) * (if q k = q j then 1 else 0))^2 *
          (q k/r)^2 = if q k = q j then (q k/r)^2 else 0 := by split <;> simp
    simp only [he,← sum_filter]
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show q k = q j from (mem_filter.mp hk).2,sq]
  · rw [ite_eq_right h,zero_mul]
    have hz (k : ι) :
        (if q k = q i then (1:ℝ) else 0) * (if q k = q j then 1 else 0) = 0 := by
      by_cases h₀ : q k = q i
      · simp [h₀,h]
      · simp [h₀]
    simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,sum_const_zero,zero_div]

theorem arithAxisTrace_limit (hq : ∀ k, Q (e k) = (q k/r) • e k)
    {U : ℕ → Module.End ℝ E} {f : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n)
    (hu : ∀ n k, U n (e k) = (a n*f n k) • e k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0))) :
    Tendsto (fun n => arithAxisTrace Q (polarizationGram (U n)) / (a n)^2)
      atTop (𝓝 (bandDegree q 1 r i)) := by
  have h := (weight_band_limit (a := f) (fun k => q k/r) hf).div_const (2:ℝ)
  rw [arith_band_sum] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [arithAxisTrace_eval e hq (f := f n) (hu n)]
  have := ha n
  field_simp

theorem arithBlockTrace_limit (hq : ∀ k, Q (e k) = (q k/r) • e k)
    {U V : ℕ → Module.End ℝ E} {f g : ℕ → ι → ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hu : ∀ n k, U n (e k) = (a n*f n k) • e k)
    (hv : ∀ n k, V n (e k) = (b n*g n k) • e k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (if q k = q j then (1:ℝ) else 0))) :
    Tendsto (fun n => arithBlockTrace Q (polarizationGram (U n)) (polarizationGram (V n)) /
      ((a n)^2 * (b n)^2)) atTop (𝓝 (shift q r i j * bandDegree q 1 r j)) := by
  have h := (tendsto_finsetSum Finset.univ
    (fun k _ => (((hf k).mul (hg k)).pow 2).mul_const ((q k/r)^2))).div_const (2:ℝ)
  rw [arith_band_pair_sum] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [arithBlockTrace_eval e hq (f := f n) (g := g n) (hu n) (hv n)]
  have := ha n
  have := hb n
  field_simp

end
end Bogomolov
