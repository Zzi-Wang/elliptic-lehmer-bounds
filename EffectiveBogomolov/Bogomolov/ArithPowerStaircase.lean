import Bogomolov.ArithPowerAverage

/-! Amplifying the small-product estimates on a curve and passing
to the normalized determinant volume. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : X → I → F} {Q : X → J → F} {n p q : ℕ} {C B : ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ}

theorem arith_curve_series_limit (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1)
    (hn : 0 < n) :
    Tendsto (fun m : ℕ => seriesDegree (seriesPower P (m*n))/(m:ℝ)^2)
      atTop (𝓝 ((n:ℝ)^2 * (projectiveVolume P / 2))) := by
  have ht : Tendsto (fun m => m*n) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hn) tendsto_id
  have h := ((seriesDegree_tendsto hp hi hd).comp ht).const_mul ((n:ℝ)^2)
  norm_num [Nat.factorial] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [mul_pow]
  field_simp

omit [IsAlgClosed F] in
theorem arith_sparse_average (hp : 0 < p) (hq : 0 < q) {m : ℕ} (hm : 0 < m)
    (h : ∀ i j, α i + β j - C ≤ seriesMaximum P (m*(i.val+j.val))/m) :
    ((p:ℝ)+q-1) * ((∑ i, α i)/p + (∑ j, β j)/q - C) ≤
      seriesMaximum P 0 / m + seriesDegree P / (m:ℝ)^2 := by
  have hl := arith_fin_staircase (f := fun i => seriesMaximum P (m*i)/m) hp hq h
  rw [← Finset.sum_div] at hl
  apply hl.trans
  have hu := seriesMaximum_sparse P (p+q-2) m
  field_simp
  linarith

theorem powerSmall_average (hP : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1)
    (hB : ∀ n, seriesMaximum (seriesPower P n) 0 ≤ n*B)
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ i j, α i + β j - C - ε ≤
      seriesMaximum (seriesPower P (m*n)) (m*(i.val+j.val)) / m) :
    ((p:ℝ)+q-1) * ((∑ i, α i)/p + (∑ j, β j)/q - C) ≤
      n*B + (n:ℝ)^2*(projectiveVolume P/2) := by
  have h₀ : 0 < (p:ℝ)+q-1 := by
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp
    have h2 : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/((p:ℝ)+q-1)
  have hε := div_pos hδ h₀
  have hal : ((p:ℝ)+q-1)*((∑ i, α i)/p + (∑ j, β j)/q - (C+ε)) ≤
      n*B + (n:ℝ)^2*(projectiveVolume P/2) := by
    apply ge_of_tendsto ((arith_curve_series_limit hP hi hd hn).const_add (n*B))
    filter_upwards [h ε hε,eventually_gt_atTop 0] with m h₁ hm
    have h₂ := arith_sparse_average (P := seriesPower P (m*n))
      (α := α) (β := β) (C := C+ε) hp hq hm (fun i j => by
        rw [← sub_sub];exact h₁ i j)
    apply h₂.trans
    apply add_le_add _ le_rfl
    rw [div_le_iff₀ (by positivity)]
    exact (hB (m*n)).trans_eq (by push_cast;ring)
  have he : ((p:ℝ)+q-1)*ε = δ := mul_div_cancel₀ _ h₀.ne'
  linarith

theorem powerSmall_curve (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension (diagonalSeries P Q) univ = 1)
    (hB : ∀ n, seriesMaximum (seriesPower (diagonalSeries P Q) n) 0 ≤ n*B)
    (hr : 0 < p) (hr' : 0 < q) (hn : 0 < n)
    {s : Fin p → X → F} {t : Fin q → X → F}
    (ha : Antitone α) (hb : Antitone β)
    (hs : LinearIndependent F s) (ht : LinearIndependent F t)
    (hs' : ∀ i, s i ∈ linearSeries (seriesPower P n))
    (ht' : ∀ j, t j ∈ linearSeries (seriesPower Q n))
    (h : ∀ i j, PowerSmall (diagonalSeries P Q) n
      (Submodule.span F {s i * t j}) (α i + β j - C)) :
    ((p:ℝ)+q-1) * ((∑ i, α i)/p + (∑ j, β j)/q - C) ≤
      n*B + (n:ℝ)^2*(projectiveVolume (diagonalSeries P Q)/2) :=
  powerSmall_average (diagonal_nonzero hp hq) hi hd hB hr hr' hn
    (fun _ hε => PowerSmall.product hp hq hi hn ha hb hs ht hs' ht' h hε)

end
end Bogomolov
