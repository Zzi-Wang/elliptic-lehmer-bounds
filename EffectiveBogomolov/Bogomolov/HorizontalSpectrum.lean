import Bogomolov.HorizontalScale

/-! The horizontal estimate with the two limiting eigenvalue factors
appearing in the covariance inequality. -/
namespace Bogomolov
open Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {g D t : ℝ} {r : ℕ}
    {i j : ι} (W : ℕ → SquareWeights) (s x y : ℕ → ℝ) {X Y : ℕ → ℝ} {z : ℝ}

theorem horizontal_spectrum (hq : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g)
    (h₁ : q i ≤ 1) (hij : q i ≤ q j) (hD : 0 < D)
    (hr : 0 < r) (hg : 2 ≤ g) (hrg : (r:ℝ)+1 ≤ g)
    (hz : 0 ≤ z) (hz' : (r:ℝ)*z ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ n, 0 < s n) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hX : Tendsto (fun n => X n/x n) atTop (𝓝 (bandDegree q D r i)))
    (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 (bandDegree q D r j)))
    (ha : Tendsto (fun n => (W n).a*x n/s n) atTop (𝓝 (q i)⁻¹))
    (hb : Tendsto (fun n => (W n).b*y n/s n) atTop (𝓝 (q j)⁻¹))
    (hp : Tendsto (fun n => (W n).total/s n) atTop (𝓝 z)) :
    ∃ M : ℝ, M ≤ 432*g^4*q i*q j*D^2*t ∧
      Tendsto (fun n => horizontalLeading r D ((W n).mass D (X n) (Y n))
        ((W n).height (x n) (y n)) t / horizontalScale (W n) (x n) (y n)) atTop (𝓝 M) := by
  refine ⟨_,band_horizontal_bound hq hn h₁ hij hD hr hg hrg hz hz' ht,?_⟩
  have hm := horizontalQuotient_tendsto r D t hX hY ha hb hp
    (inv_pos.mpr (hq i)) (inv_pos.mpr (hq j))
  exact hm.congr' (Eventually.of_forall fun n =>
    (horizontalQuotient_eq (W n) r D t (X n) (Y n) (hx n) (hy n) (hs n)).symm)

end
end Bogomolov

