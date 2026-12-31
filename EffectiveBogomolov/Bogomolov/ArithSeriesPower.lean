import Bogomolov.ArithSeriesDegree
import Bogomolov.ArithSegreDegree

/-! Homogeneous section spaces and the product inequality along
Veronese powers on irreducible projective sets. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {X I J F : Type*} [Field F] {P : X → I → F} {Q : X → J → F}

def seriesPower (P : X → I → F) (n : ℕ) (x : X) := veronese n (P x)

def diagonalSeries (P : X → I → F) (Q : X → J → F) (x : X) := outerVector (P x) (Q x)

theorem seriesPower_prod (P : X → I → F) (m n : ℕ) :
    SectionProduct (seriesPower P m) (seriesPower P n) (seriesPower P (m+n)) Fin.append := by
  intro x i j
  unfold seriesPower veronese
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem seriesPower_diagonal (P : X → I → F) (Q : X → J → F) (n : ℕ) :
    SectionProduct (seriesPower P n) (seriesPower Q n) (seriesPower (diagonalSeries P Q) n)
      (fun i j k => (i k,j k)) := by
  intro x i j
  change (∏ k, P x (i k)) * (∏ k, Q x (j k)) = ∏ k, P x (i k) * Q x (j k)
  rw [Finset.prod_mul_distrib]

variable [Fintype I] [Fintype J]

def powerRank (P : X → I → F) (n : ℕ) := arithRank (seriesPower P n)

theorem powerRank_hilbert (P : X → I → F) (n : ℕ) :
    (powerRank P n:ℤ) = hilbert (locusIdeal P univ) n := by
  have ht : Function.Surjective (fun y : (univ : Set X) => y.val) :=
    fun x => ⟨⟨x,mem_univ _⟩,rfl⟩
  rw [hilbert_rank]
  exact congrArg (fun W : Submodule F ((Fin n → I) → F) => (finrank F W:ℤ))
    (evaluation_onto P ht n).symm

theorem powerRank_pos [Nonempty X] (hp : ∀ x, P x ≠ 0) (n : ℕ) : 0 < powerRank P n :=
  evaluation_rank_pos hp n

theorem powerRank_le (P : X → I → F) (n : ℕ) :
    powerRank P n ≤ Fintype.card I ^ n := evaluation_rank_le _ _

theorem powerRank_curve (hd : dimension P univ = 1) :
    ∃ c : ℤ, ∀ᶠ n in atTop, (powerRank P n:ℤ) = projectiveDegree P univ * n + c := by
  have h := (hilbert_numerical (locus_homogeneous P univ)).degree
  unfold dimension at hd
  rw [hd] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨(powerRank P N:ℤ)-projectiveDegree P univ * N,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    have h := hN n hn
    rw [diff_succ,diff_zero,← powerRank_hilbert,← powerRank_hilbert] at h
    change (powerRank P (n+1):ℤ) - powerRank P n = projectiveDegree P univ at h
    rw [Nat.cast_succ]
    linarith

variable [TopologicalSpace X]

theorem seriesPower_open (hP : @Continuous X X _ (zariski P) id)
    {n : ℕ} {s : X → F} (hs : s ∈ linearSeries (seriesPower P n)) :
    IsOpen {x | s x ≠ 0} := by
  obtain ⟨f,hf⟩ := section_linear _ hs
  obtain ⟨p,hp,he⟩ := dual_veronese n f
  have h : {x | s x ≠ 0} = id ⁻¹' {x | eval (P x) p ≠ 0} := by
    ext x
    simp only [mem_preimage,mem_ofPred_eq,id_eq,hf,he,seriesPower]
  rw [h]
  exact (continuous_def.mp hP) _ (basic_open P hp)

theorem seriesPower_domain [PreirreducibleSpace X] (hP : @Continuous X X _ (zariski P) id)
    (hQ : @Continuous X X _ (zariski Q) id) (m n : ℕ) :
    SeriesDomain (seriesPower P m) (seriesPower Q n) := by
  intro s hs t ht hs₀ ht₀
  obtain ⟨x,hx,hx'⟩ := nonempty_preirreducible_inter (seriesPower_open hP hs)
    (seriesPower_open hQ ht) (Function.ne_iff.mp hs₀) (Function.ne_iff.mp ht₀)
  exact Function.ne_iff.mpr ⟨x,mul_ne_zero hx hx'⟩


variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

def powerSlope (P : X → I → F) (n : ℕ) := averageSlope (seriesPower P n)

omit [TopologicalSpace X] in
theorem powerSlope_nonneg (P : X → I → F) (n : ℕ) : 0 ≤ powerSlope P n :=
  averageSlope_nonneg _

theorem powerSlope_dense [Nonempty X] (hp : ∀ x, P x ≠ 0)
    (hP : @Continuous X X _ (zariski P) id)
    {B : ℝ} (hB : Dense {x | absHeight (P x) ≤ B}) (n : ℕ) :
    powerSlope P n ≤ n * B + Real.log (powerRank P n) := by
  apply averageSlope_bound (powerRank_pos hp n)
  intro s hs hn
  obtain ⟨x,hx,hx'⟩ := hB.inter_open_nonempty _
    (seriesPower_open hP hs) (Function.ne_iff.mp hn)
  apply (sectionSlope_evaluation _ hs (x := x) hx).trans
  apply add_le_add _ le_rfl
  unfold seriesPower veronese
  rw [absHeight_tensor _ (hp x)]
  exact mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg n)

theorem powerSlope_bound [Nonempty X] (hp : ∀ x, P x ≠ 0)
    (hP : @Continuous X X _ (zariski P) id)
    {B : ℝ} (hB : Dense {x | absHeight (P x) ≤ B}) (n : ℕ) :
    powerSlope P n ≤ n * (B + Real.log (Fintype.card I)) := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr (powerRank_pos hp n))
    (Nat.cast_le.mpr (powerRank_le P n))
  rw [Nat.cast_pow,Real.log_pow] at hl
  rw [mul_add]
  exact (powerSlope_dense hp hP hB n).trans (add_le_add le_rfl hl)

theorem powerSlope_product [IrreducibleSpace X] (hp : ∀ x, P x ≠ 0)
    (hP : @Continuous X X _ (zariski P) id) (m n : ℕ) :
    ((powerRank P m:ℝ)+powerRank P n-1) *
      (powerSlope P m + powerSlope P n - Real.log (powerRank P m * powerRank P n)) ≤
    powerRank P (m+n) * powerSlope P (m+n) :=
  (seriesPower_prod P m n).average (seriesPower_domain hP hP m n)
    (powerRank_pos hp m) (powerRank_pos hp n)

theorem powerSlope_mixed [IrreducibleSpace X] (hp : ∀ x, P x ≠ 0)
    (hq : ∀ x, Q x ≠ 0) (hP : @Continuous X X _ (zariski P) id)
    (hQ : @Continuous X X _ (zariski Q) id) (n : ℕ) :
    ((powerRank P n:ℝ)+powerRank Q n-1) *
      (powerSlope P n + powerSlope Q n - Real.log (powerRank P n * powerRank Q n)) ≤
    powerRank (diagonalSeries P Q) n * powerSlope (diagonalSeries P Q) n :=
  (seriesPower_diagonal P Q n).average (seriesPower_domain hP hQ n n)
    (powerRank_pos hp n) (powerRank_pos hq n)

end
end Bogomolov
