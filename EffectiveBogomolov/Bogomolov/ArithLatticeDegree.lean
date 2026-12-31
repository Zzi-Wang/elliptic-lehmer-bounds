import Bogomolov.ArithLatticeCoordinates

/-! Height of the full integral coefficient matrix, controlled by
the filtration on the original section space. -/
namespace Bogomolov
open Matrix Module NumberField Real
noncomputable section

variable {F I K : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem arith_integer_height [Fintype I] (a : I → ℤ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, a i ≠ 0 → log ((a i).natAbs:ℝ) ≤ C) :
    absHeight (fun i => (a i : F)) ≤ C := by
  by_cases hz : a = 0
  · subst a
    have h₀ := absHeight_pow (0 : I → F) 2
    rw [zero_pow (by decide)] at h₀
    norm_num at h₀
    have he : (fun i : I => (((0:I → ℤ) i):F)) = 0 := by ext;simp
    rw [he]
    linarith
  let x : I → ℚ := fun i => a i
  have hx : x ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i,Int.cast_ne_zero.mpr hi⟩
  have he : (fun i => (a i:F)) = Rat.castHom F ∘ x := by ext;simp [x]
  have h₀ : finiteLocalSupport (fun _ : AbsoluteValue ℚ ℝ => 0) := Filter.Eventually.of_forall
    (fun _ => rfl)
  have hg : placeMean (fun _ : AbsoluteValue ℚ ℝ => 0) = 0 := by simp [placeMean]
  rw [he,absHeight_embedding,← placeMean_coordLog hx]
  apply (arith_place_advance (coordLog_support hx) h₀ (C := C) ?_ ?_).trans
  · simp [hg]
  · intro v
    rw [zero_add,coordLog,log_le_iff_le_exp (coordNorm_pos v.val hx)]
    apply coordNorm_le _ (exp_pos _).le
    intro i
    have hv : v.val (x i) = |(x i:ℝ)| := by simpa only [Rat.cast_id] using arch_rat_value v (x i)
    rw [hv]
    have hi : |(x i:ℝ)| = ((a i).natAbs:ℝ) := by simp [x]
    rw [hi]
    by_cases h' : a i = 0
    · simp [h',(exp_pos _).le]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr (Int.natAbs_pos.mpr h'))).mp (h i h')
  · intro v
    change log (coordNorm v.val x) ≤ 0
    simpa only [log_one] using log_le_log (coordNorm_pos v.val hx)
      (coordNorm_le v.val zero_le_one (fun i => finite_int_value v (a i)))

variable {J T X : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype T] [Field K] [NumberField K]
    {P : X → I → F} {σ : K →+* F}

def latticeColumn (v : J → I → K) (w : T → K) (i : T × I) : columnLattice v w :=
  ⟨integralColumns v w i,Submodule.subset_span (Set.mem_range_self _)⟩

omit [NumberField K] [Fintype T] [Fintype I] [Fintype J] [DecidableEq J] in
theorem latticeColumn_val (v : J → I → K) (w : T → K) (i : T × I) :
    (latticeColumn v w i).val = integralColumns v w i := rfl

omit [NumberField K] [Fintype J] [DecidableEq J] in
theorem columnLattice_finite (v : J → I → K) (w : T → K) :
    Module.Finite ℤ (columnLattice v w) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

variable (C : SeriesChart P σ) {w : T → K} [Nonempty J]

theorem SeriesChart.integral_degree_bound (hw : w ≠ 0)
    (B : Basis J ℤ (columnLattice C.table w)) :
    absHeight (fun b : J → T × I => (B.det (latticeColumn C.table w ∘ b) : F)) ≤
      finrank ℚ K * (seriesDegree P + arithRank P *
        (normalizedHeight w + log (Fintype.card J) + log 2)) := by
  have hn := seriesDegree_nonneg P
  have h₁ : 0 ≤ normalizedHeight w := div_nonneg (Height.logHeight_nonneg _) (by positivity)
  have h₂ := log_natCast_nonneg (Fintype.card J)
  have h₃ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  apply arith_integer_height _ (by positivity)
  intro b hb
  let v := latticeColumn C.table w ∘ b
  exact C.lattice_maximum_bound hw b v (fun _ => rfl) B
    (latticeCoordinates_independent B v hb) hb (latticeCoordinates B v)
    (latticeCoordinates_apply B v hb)
    (fun x => latticeCoordinates_evaluate (K := K) B v hb x
      (columnLattice C.table w).subtype)

end
end Bogomolov
