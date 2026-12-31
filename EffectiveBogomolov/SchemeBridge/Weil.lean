import Bogomolov.HilbertRank
import Mordell.Height.Weil.Representative
open Faltings Module
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace SchemeBridge

variable {K I : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype I] [LinearOrder I]

/-- Compare the point-field convention of the Mordell library with the
absolute height used in the finite Hilbert estimates. -/
theorem weilHeight_mk (v : I → K) (hv : v ≠ 0) :
    Faltings.weilHeight (Projectivization.mk K v hv) = Bogomolov.absHeight v := by
  let k := Bogomolov.fieldOfCoords v
  let y : I → k := Bogomolov.coords v
  have h : algebraMap k K ∘ y ≠ 0 := hv
  have hy : y ≠ 0 := by
    intro he
    have h' : (algebraMap k K ∘ y) = 0 := by
      ext i
      simp [he]
    exact h h'
  exact (Faltings.weilHeight_eq_sumLocalHeight h rfl).trans
    (Faltings.BombieriVojta.HeightLowerBound.sumLocalHeight_eq_logHeight hy)

theorem weilHeight_rep (x : ℙ K (I → K)) :
    Faltings.weilHeight x = Bogomolov.absHeight x.rep := by
  rw [← weilHeight_mk x.rep x.rep_ne_zero,Projectivization.mk_rep]

open Filter Topology

variable {G : Type*} [AddCommGroup G] [IsAlgClosed K]

theorem canonical_from_embedding {P : G → I → K} (H : Bogomolov.KummerPresentation P)
    (m : ℕ) (x : G) :
    Tendsto (fun n : ℕ => (1/4:ℝ)^n *
        Faltings.weilHeight (Projectivization.mk K (P ((2^n:ℕ) • x)) (H.nonzero _)) / m)
      atTop (𝓝 (Bogomolov.canonical P m x)) := by
  simp_rw [weilHeight_mk]
  exact H.limit m x

/-- Uniqueness of the quadratic representative of a projective height.
Only the doubling law and bounded comparison on points are needed. -/
theorem canonical_unique {P : G → I → K} (H : Bogomolov.KummerPresentation P)
    (m : ℕ) (h : G → ℝ) (doubling : ∀ x, h (2 • x) = 4*h x)
    (bounded : ∃ C : ℝ, ∀ x,
      |h x - Faltings.weilHeight (Projectivization.mk K (P x) (H.nonzero x)) / m| ≤ C) :
    h = Bogomolov.canonical P m := by
  obtain ⟨C,hC⟩ := bounded
  simp_rw [weilHeight_mk] at hC
  funext x
  have he (n : ℕ) : (1/4:ℝ)^n * h ((2^n:ℕ) • x) = h x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ' (2:ℕ),mul_smul,doubling]
      linarith
  have hl := tendsto_const_nhds (x := h x) |>.sub (H.limit m x)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hl (squeeze_zero_norm (a := fun n : ℕ => (1/4:ℝ)^n*C) ?_ ?_)
  · intro n
    simp only [Real.norm_eq_abs]
    rw [← he n, mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (1/4:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const C
end SchemeBridge
end
