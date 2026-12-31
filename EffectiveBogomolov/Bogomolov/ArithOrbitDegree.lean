import Bogomolov.ArithSaturation
import Bogomolov.MetricLift

/-! A graph embedding with one fixed positive power and one iterated
doubling factor has the expected degree. The equality of homogeneous
pieces is proved by saturation, in every dimension. -/
namespace Bogomolov
open Set Filter Module
noncomputable section

variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F}

theorem powerRank_series (P : X → I → F) (n : ℕ) :
    powerRank P n = finrank F ↥((linearSeries P)^n : Submodule F (X → F)) := by
  rw [← linearSeries_pow,linearSeries_rank]
  rfl

theorem arith_degree_of_series [Nonempty X] (hp : ∀ x, P x ≠ 0)
    {q : ℕ} (hq : 0 < q)
    (h : ∀ᶠ n in atTop, (linearSeries Q)^n = (linearSeries P)^(q*n)) :
    dimension Q univ = dimension P univ ∧
      projectiveDegree Q univ = (q:ℤ)^dimension P univ * projectiveDegree P univ := by
  have he : hilbert (locusIdeal Q univ) =ᶠ[atTop]
      fun n => hilbert (locusIdeal P univ) (q*n+0) := by
    filter_upwards [h] with n hn
    simp only [Nat.add_zero,← powerRank_hilbert,powerRank_series]
    exact congrArg (fun W : Submodule F (X → F) => (finrank F W:ℤ)) hn
  have hd := arith_diff_dilate (hilbert_numerical (locus_homogeneous P univ)).degree q hq 0
  have hq' : ∀ᶠ n in atTop, diff (dimension P univ) (hilbert (locusIdeal Q univ)) n =
      (q:ℤ)^dimension P univ * projectiveDegree P univ := by
    filter_upwards [arith_diff_congr he (dimension P univ),hd] with n hn hn'
    exact hn.trans hn'
  have := projectiveDegree_pos P hp univ_nonempty
  exact arith_leading_unique hq' (by positivity)

theorem SeriesSaturated.diagonal_degree [Nonempty X] {d : ℕ} (hp : ∀ x, P x ≠ 0)
    (h : SeriesSaturated (linearSeries P) (linearSeries Q) d) :
    dimension (diagonalSeries P Q) univ = dimension P univ ∧
      projectiveDegree (diagonalSeries P Q) univ =
        ((1+d:ℕ):ℤ)^dimension P univ * projectiveDegree P univ := by
  apply arith_degree_of_series hp (by omega)
  simpa only [linearSeries_diagonal,pow_one] using h.diagonal_power (show 0 < 1 by decide)

omit [Fintype J] in
theorem linearSeries_eval {d : ℕ} (a : J × (Fin d → I) → F) (j : J) :
    (fun x => homogeneousEval a (P x) j) ∈ (linearSeries P)^d := by
  rw [← linearSeries_pow]
  have he : (fun x => homogeneousEval a (P x) j) =
      ∑ i, a (j,i) • (fun x => seriesPower P d x i) := by
    ext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (coordinate_section _ _)

variable {m : ℕ} (L : QuarticLift I F m)

def QuarticLift.orbitSeries (P : X → I → F) (k : ℕ) (x : X) := L.step^[k] (P x)

def QuarticLift.graphSeries (P : X → I → F) (k : ℕ) :=
  diagonalSeries P (L.orbitSeries P k)

theorem QuarticLift.series_saturated (hc : ∀ x, L.certified (P x)) :
    SeriesSaturated (linearSeries P) (linearSeries (L.step ∘ P)) 4 := by
  apply linearSeries_saturated P (m := m) (by decide)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact linearSeries_eval _ _
  · intro i
    have he : (fun x => P x i)^(m+4) =
        ∑ j, (fun x => homogeneousEval L.inverse (P x) (i,j)) *
          (fun x => L.step (P x) j) := by
      funext x
      rw [Pi.pow_apply,Finset.sum_apply]
      exact (hc x i).symm
    rw [he]
    exact Submodule.sum_mem _ fun _ _ => Submodule.mul_mem_mul
      (linearSeries_eval _ _) (coordinate_section _ _)

theorem QuarticLift.orbit_saturated (hp : ∀ x, L.valid (P x)) (k : ℕ) :
    SeriesSaturated (linearSeries P) (linearSeries (L.orbitSeries P k)) (4^k) := by
  induction k with
  | zero => exact ⟨0,by simp; rfl⟩
  | succ k ih =>
    rw [pow_succ,show L.orbitSeries P (k+1) = L.step ∘ L.orbitSeries P k from
      funext fun _ => Function.iterate_succ_apply' _ _ _]
    exact ih.trans (L.series_saturated (fun x => (hp x).2 k))

theorem QuarticLift.graph_degree [Nonempty X] (hp : ∀ x, L.valid (P x)) (k : ℕ) :
    dimension (L.graphSeries P k) univ = dimension P univ ∧
      projectiveDegree (L.graphSeries P k) univ =
        ((1+4^k:ℕ):ℤ)^dimension P univ * projectiveDegree P univ :=
  (L.orbit_saturated hp k).diagonal_degree (fun x => (hp x).1)

end
end Bogomolov
