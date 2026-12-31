import Bogomolov.ArithFamilyLine

/-! Passing from opposite twists on adjacent systems to the original
primitive test. The difference of normalized means is summed by parts,
so the coefficient of the degree defect is independent of subdivision. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

theorem arith_index_step {U V L M H K δ D e p q t W : ℝ}
    (hd : 0 ≤ δ) (hp : 0 < p) (hq : 0 < q) (he : p-q = 2*e) (hD : p+q ≤ D)
    (ht : t ≤ L+M) (hL : |L| ≤ p*W) (hM : |M| ≤ q*W)
    (h : U + 4*(L+M) ≤ 2*(p+q)*δ + 2*(p-q)*(H-K + L/p - M/q)) (hu : U = V) :
    V + 4*t ≤ 2*D*δ + 4*e*(H-K) + 8*|e| * W := by
  have h₁ : |L/p| ≤ W := by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm];exact hL
  have h₂ : |M/q| ≤ W := by rw [abs_div,abs_of_pos hq,div_le_iff₀ hq,mul_comm];exact hM
  have h₃ := (abs_sub (L/p) (M/q)).trans (add_le_add h₁ h₂)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg e)
  rw [← abs_mul] at h₄
  have h₅ := (le_abs_self _).trans h₄
  rw [he] at h
  linarith [mul_le_mul_of_nonneg_right hD hd]

variable {Y I F : Type*} [Field F] [Fintype I] {R : Y → I → F}
    {S : Set Y} {A B : SectionFamily Y F} {N i : ℕ}

theorem SectionFamily.line_degree_step (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) (ht : i+2 ≤ 2*N) :
    let p := ((A.line B N (i+2)).degree S:ℝ)
    let q := ((A.line B N i).degree S:ℝ)
    p-q = 2*((A.degree S:ℝ)-B.degree S) ∧
      p+q ≤ 4*N*((A.degree S:ℝ)+B.degree S) := by
  have h₁ := line_degree ha hb hA hB hr hi hd hn
  dsimp only
  rw [h₁,h₁]
  push_cast
  have hp := A.degree_pos hi.1
  have hq := B.degree_pos hi.1
  have h₀ : ((i:ℝ)+2) ≤ 2*N := by exact_mod_cast ht
  have hp' := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (A.degree S:ℝ) by positivity)
  rw [Nat.cast_sub ht,Nat.cast_sub (show i ≤ 2*N by omega)]
  push_cast
  constructor
  · ring
  · linarith [show 0 ≤ (A.degree S:ℝ) by positivity,show 0 ≤ (B.degree S:ℝ) by positivity,
      mul_nonneg (show 0 ≤ (i:ℝ) by positivity)
      (show 0 ≤ (B.degree S:ℝ) by positivity)]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] {t δ W : ℝ}

theorem SectionFamily.line_index (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) (hδ : 0 ≤ δ)
    (h : ∀ i, i+2 ≤ 2*N →
      let P := A.line B N (i+2)
      let Q := A.line B N i
      let p := (P.degree S:ℝ)
      let q := (Q.degree S:ℝ)
      ∃ L M : ℝ, t ≤ L+M ∧ |L| ≤ p*W ∧ |M| ≤ q*W ∧
        P.indexValue Q S + 4*(L+M) ≤
          2*(p+q)*δ + 2*(p-q)*(P.mean S - Q.mean S + L/p - M/q)) :
    A.indexValue B S + t ≤
      2*N*((A.degree S:ℝ)+B.degree S)*δ +
        |(A.degree S:ℝ)-B.degree S| * (4*(A+B).mean S+2*W) := by
  have h₀ := line_endpoint ha hb hA hB hr hi hd hn
  have he : 2*(N:ℝ)*((A.degree S:ℝ)+B.degree S)*δ =
      2*(4*N*((A.degree S:ℝ)+B.degree S))*δ/4 := by ring
  rw [he]
  apply arith_index_telescope (f := fun i => (A.line B N i).volume S)
    (g := fun i => (A.line B N i).mean S) hn
    (fun _ => line_mean_bound ha hb hA hB hr hi hd hn) h₀
  intro i hi'
  obtain ⟨L,M,ht,hL,hM,hb'⟩ := h i hi'
  obtain ⟨he₁,he₂⟩ := line_degree_step ha hb hA hB hr hi hd hn hi'
  have hp : 0 < ((A.line B N (i+2)).degree S:ℝ) := by
    exact_mod_cast (A.line B N (i+2)).degree_pos hi.1
  have hq : 0 < ((A.line B N i).degree S:ℝ) := by
    exact_mod_cast (A.line B N i).degree_pos hi.1
  exact arith_index_step hδ hp hq he₁ he₂ ht hL hM hb' (line_value ha hb hA hB hr hi hd hn hi')

end
end Bogomolov
