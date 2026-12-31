import Bogomolov.ArithConeSlope
import Bogomolov.ArithFekete

/-! Existence of the arithmetic volume defined by the sums of maxima
on an arbitrary projective curve. The argument gives convergence over
all positive tensor powers. -/
namespace Bogomolov
open Filter Topology Real Set
noncomputable section

theorem arith_rank_cost {m n p q r : ℕ} {R b B x y z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hR : 0 < R) (hmn : 0 < m+n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ ((m+n:ℕ):ℝ)*B)
    (h₁ : (p:ℝ) ≤ R*m) (h₂ : (q:ℝ) ≤ R*n) (h₃ : ((m+n:ℕ):ℝ) ≤ 2*r)
    (he : (r:ℝ) = p+(q:ℝ)-1+b) (hb : 0 ≤ b)
    (h : ((p:ℝ)+q-1)*(x+y-log ((p:ℝ)*q)) ≤ r*z) :
    x+y-logarithmicLoss (2*b*B + 2*log R) (m+n) ≤ z := by
  have hr : 0 < (r:ℝ) := by linarith [Nat.cast_pos (α := ℝ) |>.mpr hmn]
  have hp' : 0 < (p:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have hn : 0 < ((m+n:ℕ):ℝ) := by positivity
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((add_nonneg hx hy).trans hl) hn
  have hlog : log ((p:ℝ)*q) ≤ 2*log R + 2*log ((m+n:ℕ):ℝ) := by
    rw [log_mul hp'.ne' hq'.ne']
    have h₄ := log_le_log hp' (h₁.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_add_right m n)) hR.le))
    have h₅ := log_le_log hq' (h₂.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_add_left n m)) hR.le))
    rw [log_mul hR.ne' hn.ne'] at h₄ h₅
    linarith
  have h₆ : (p:ℝ)+q-1 ≥ 0 := by
    have : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h₇ : 0 ≤ 2*log R + 2*log ((m+n:ℕ):ℝ) :=
    (log_nonneg (by exact_mod_cast Nat.mul_pos hp hq)).trans hlog
  have hcost := (mul_le_mul_of_nonneg_left hlog h₆).trans
    (mul_le_mul_of_nonneg_right (show (p:ℝ)+q-1 ≤ r by linarith) h₇)
  have herror : b*(x+y) ≤ b*(2*(r:ℝ)*B) :=
    mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right h₃ hB)) hb
  apply le_of_mul_le_mul_left _ hr
  unfold logarithmicLoss
  linarith [congrArg (fun t => t * (x+y)) he]

variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F}

theorem powerRank_bounds [Nonempty X] (hp : ∀ x, P x ≠ 0)
    (hd : dimension P univ = 1) :
    ∃ c R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      (powerRank P n:ℝ) = projectiveDegree P univ * n + c ∧
      (powerRank P n:ℝ) ≤ R*n ∧ (n:ℝ) ≤ 2*powerRank P n := by
  obtain ⟨c,hc⟩ := powerRank_curve hd
  have hl : (1:ℝ) ≤ projectiveDegree P univ :=
    by exact_mod_cast Int.add_one_le_of_lt (projectiveDegree_pos P hp univ_nonempty)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*|(c:ℝ)|)
  refine ⟨c,(projectiveDegree P univ:ℝ)+|(c:ℝ)|,by linarith [abs_nonneg (c:ℝ)],?_⟩
  filter_upwards [hc,eventually_ge_atTop N,eventually_ge_atTop 1] with n he h₁ h₂
  have he' : (powerRank P n:ℝ) = (projectiveDegree P univ:ℝ) * n + c := by exact_mod_cast he
  have h₃ : (1:ℝ) ≤ n := by exact_mod_cast h₂
  have h₄ : (N:ℝ) ≤ n := by exact_mod_cast h₁
  refine ⟨he',?_,?_⟩
  · rw [he',add_mul]
    exact add_le_add le_rfl ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h₃))
  · linarith [neg_le_abs (c:ℝ),le_mul_of_one_le_left (Nat.cast_nonneg n) hl]


variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

/-- Normalized arithmetic volume of the coordinate linear series. -/
def curveSlope (P : X → I → F) := limsup (fun n : ℕ => powerSlope P n / n) atTop

/-- Top arithmetic degree in the convention with the factorial. -/
def curveVolume (P : X → I → F) := 2 * (projectiveDegree P univ:ℝ) * curveSlope P

theorem curveSlope_tendsto (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) :
    Tendsto (fun n => powerSlope P n / n) atTop (𝓝 (curveSlope P)) := by
  let _ := zariski P
  have : PreirreducibleSpace X := ⟨hi.2⟩
  have : IrreducibleSpace X := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  obtain ⟨B,hB⟩ := powerSlope_linear hp hi
  obtain ⟨c,R,hR,h⟩ := powerRank_bounds hp hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hP : Continuous (id : X → X) := continuous_id
  refine arith_almost_superadditive (C := 2*(1-c)*B + 2*log R) (N := N+1) ?_
    (powerSlope_nonneg P) hB
  intro m hm n hn
  obtain ⟨hm',h₁,_⟩ := hN m (by omega)
  obtain ⟨hn',h₂,_⟩ := hN n (by omega)
  obtain ⟨hmn,_,h₃⟩ := hN (m+n) (by omega)
  have he : (powerRank P (m+n):ℝ) = (powerRank P m:ℝ)+powerRank P n-1+(1-c) := by
    rw [hm',hn',hmn,Nat.cast_add]
    ring
  have h₄ := (seriesPower_prod P m n).rank (seriesPower_domain hP hP m n)
    (powerRank_pos hp m) (powerRank_pos hp n)
  have h₅ : (powerRank P m:ℝ)+powerRank P n ≤ powerRank P (m+n)+1 := by
    exact_mod_cast h₄
  have hl : powerSlope P m + powerSlope P n ≤ ((m+n:ℕ):ℝ)*B := by
    rw [Nat.cast_add,add_mul]
    exact add_le_add (hB m) (hB n)
  exact arith_rank_cost (powerRank_pos hp m) (powerRank_pos hp n) hR (by omega : 0 < m+n)
    (powerSlope_nonneg _ _) (powerSlope_nonneg _ _) hl h₁ h₂ h₃ he (by linarith)
    (powerSlope_product hp hP m n)

end
end Bogomolov
