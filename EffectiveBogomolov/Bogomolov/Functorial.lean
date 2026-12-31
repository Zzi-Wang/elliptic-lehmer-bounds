import Bogomolov.Height
import Bogomolov.Geometry
open Filter Topology

namespace Bogomolov
noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The limit forgets uniformly bounded changes in the chosen Weil height.
This also handles pullback by a homomorphism and polarization scaling. -/
theorem tate_pullback {h : A → ℝ} {k : B → ℝ} {C D : ℝ}
    (H : ApproxQuad h C) (K : ApproxQuad k D) (f : A →+ B) (r : ℝ)
    (bound : ∃ M : ℝ, ∀ x, |k (f x) - r * h x| ≤ M) (x : A) :
    tate k (f x) = r * tate h x := by
  obtain ⟨M,hM⟩ := bound
  have ht := (tate_limit K (f x)).sub ((tate_limit H x).const_mul r)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (squeeze_zero_norm (a := fun n : ℕ => (1/4:ℝ)^n * M) ?_ ?_)
  · intro n
    simp only [Real.norm_eq_abs, iterateHeight, ← map_nsmul]
    have b := mul_le_mul_of_nonneg_left (hM ((2^n:ℕ) • x))
      (show 0 ≤ (1/4:ℝ)^n by positivity)
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^n), ← abs_mul] at b
    simp only [abs_of_pos (by positivity : 0 < (1/4:ℝ)^n)] at b
    exact le_trans (le_of_eq (congrArg abs (by ring))) b
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const M

theorem tate_eq_of_bounded {h k : A → ℝ} {C D : ℝ}
    (H : ApproxQuad h C) (K : ApproxQuad k D)
    (bound : ∃ M : ℝ, ∀ x, |k x - h x| ≤ M) :
    tate k = tate h := by
  funext x
  simpa using tate_pullback H K (AddMonoidHom.id A) 1 (by simpa) x

theorem tate_torsion {h : A → ℝ} {C : ℝ} (H : ApproxQuad h C) {x : A}
    {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) : tate h x = 0 := by
  have ht := tate_nsmul H x n
  rw [hx, tate_zero H] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by positivity)

/-- Height scaling on a component above X, proved from the iteration and
the commuting multiplication square instead of assuming quadratic scaling. -/
theorem essential_division {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] (f : Y → X) (hf : Continuous f) (hs : Function.Surjective f)
    (ho : ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty)
    (i : X → A) (j : Y → A) {n : ℕ} (hn : 0 < n)
    (square : ∀ y, i (f y) = n • j y)
    {h : A → ℝ} {C : ℝ} (H : ApproxQuad h C) (hp : ∀ z, 0 ≤ h z)
    (hd : ∃ t : ℝ, Dense {x | tate h (i x) ≤ t}) :
    essential (tate h ∘ j) = essential (tate h ∘ i) / (n:ℝ)^2 := by
  apply essential_cover f hf hs ho _ _ _ (by positivity)
    (fun _ => tate_nonnegative H hp _) _ hd
  intro y
  simp only [Function.comp_apply, square, tate_nsmul H]

end
end Bogomolov
