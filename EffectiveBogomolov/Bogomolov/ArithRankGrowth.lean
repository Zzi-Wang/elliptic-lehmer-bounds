import Bogomolov.ArithProjection
import Bogomolov.ArithSegreDegree
import Bogomolov.ArithMeanDilation

/-! Monotonicity of determinant heights along a homogeneous coordinate
ring, and growth of its Hilbert denominators. -/
namespace Bogomolov
open Filter Set MvPolynomial Module
noncomputable section
variable {I Y A F : Type*} [Field F] [Fintype I] {P : A → I → F}

omit [Fintype I] in
theorem eval_project {v : Y → I → F} {T : Set Y} (i : I) (hi : ∀ x ∈ T, v x i ≠ 0)
    (n : ℕ) (he : evaluationSpace (fun x : T => v x) n = evaluationSpace v n) :
    (evaluationSpace v (n+1)).map (LinearMap.funLeft F F
      (fun a : Fin n → I => Fin.cons (α := fun _ => I) i a)) = evaluationSpace v n := by
  let f := LinearMap.funLeft F F (fun a : Fin n → I => Fin.cons (α := fun _ => I) i a)
  have hf (x : Y) : f (veronese (n+1) (v x)) = v x i • veronese n (v x) := by
    funext a
    simp [f,veronese,Fin.prod_univ_succ]
  change (evaluationSpace v (n+1)).map f = _
  rw [evaluationSpace,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [Function.comp_apply,hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  · rw [← he,evaluationSpace,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    apply (Submodule.smul_mem_iff _ (hi x x.prop)).mp
    rw [← hf]
    exact Submodule.subset_span (Set.mem_range_self x.val)

theorem hilbert_weight_growth [Nonempty Y] {v : Y → I → F} (hv : ∀ x, v x ≠ 0) :
    ∃ (r : ℕ) (d : ℤ), 0 < d ∧
      ∀ᶠ n in atTop, diff r (fun m => (finrank F (evaluationSpace v m):ℤ) * m) n = d := by
  have h : hilbert (locusIdeal v univ) = fun m => (finrank F (evaluationSpace v m):ℤ) := by
    funext m
    have ht : Function.Surjective (fun y : (univ : Set Y) => y.val) :=
      fun y => ⟨⟨y,mem_univ _⟩,rfl⟩
    rw [hilbert_rank]
    exact congrArg (fun W : Submodule F ((Fin m → I) → F) => (finrank F W:ℤ))
      (evaluation_onto v ht m)
  have hd := (hilbert_numerical (locus_homogeneous v univ)).degree
  have hi : ∀ᶠ n in atTop, diff 1 (fun n => (n:ℤ)) n = 1 :=
    Eventually.of_forall fun n => by rw [diff_succ,diff_zero];simp
  have he := arith_diff_product hd hi
  change ∀ᶠ n in atTop, diff (dimension v univ + 1)
    (fun m => hilbert (locusIdeal v univ) m * m) n =
      ((dimension v univ + 1).choose (dimension v univ):ℤ) * projectiveDegree v univ * 1 at he
  rw [h] at he
  have hp := projectiveDegree_pos v hv univ_nonempty
  refine ⟨_,_,?_,he⟩
  rw [Nat.choose_succ_self_right]
  positivity

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem grassHeight_mono [TopologicalSpace Y] [IrreducibleSpace Y]
    (hp : ∀ x, P x ≠ 0) {u : Y → A} (hu : @Continuous Y A _ (zariski P) u) :
    Monotone (fun n => grassHeight (evaluationSpace (P ∘ u) n)) := by
  let _ : TopologicalSpace A := zariski P
  obtain ⟨y⟩ := ‹IrreducibleSpace Y›.toNonempty
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp (u y))
  let T : Set Y := {x | P (u x) i ≠ 0}
  have ho : IsOpen T := by
    simpa [T] using (basic_open P (isHomogeneous_X F i)).preimage hu
  have hd : Dense T := ho.dense ⟨y,hi⟩
  apply monotone_nat_of_le_succ
  intro n
  have e := eval_project (v := P ∘ u) (T := T) i (fun _ hx => hx) n
    (span_dense_evaluations hu n hd)
  rw [← e]
  exact grassHeight_projection _ _

theorem scaled_hilbert_dilate [Nonempty Y] {v : Y → I → F} (hv : ∀ x, v x ≠ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hm : Monotone (fun n => grassHeight (evaluationSpace v n)))
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun n => s * hilbertMean v n))
    {q : ℕ} (hq : 0 < q) :
    limsup (fun n => s * hilbertMean v (n*q)) atTop =
      limsup (fun n => s * hilbertMean v n) atTop := by
  obtain ⟨r,d,hd,hg⟩ := hilbert_weight_growth hv
  refine arith_limsup_dilate (fun n => mul_nonneg hs (hilbertMean_nonneg v n)) hb ?_ hg hd hq
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [Int.natCast_zero,mul_zero,Int.cast_zero]
    exact mul_nonneg (mul_nonneg hs (hilbertMean_nonneg v 1)) (by positivity)
  have hi (m : ℕ) (h : m ≠ 0) : s * hilbertMean v m *
      (((finrank F (evaluationSpace v m):ℤ) * m:ℤ):ℝ) =
        s * grassHeight (evaluationSpace v m) := by
    have := evaluation_rank_pos hv m
    rw [hilbertMean,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  rw [hi n hn,hi (n+1) (by omega)]
  exact mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) hs

end
end Bogomolov
