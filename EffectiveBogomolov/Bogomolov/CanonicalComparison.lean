import Bogomolov.QuadraticOpen
import Bogomolov.ProjectiveMultiplier
import Bogomolov.ArithRegularSeries

/-! A sharp comparison principle for canonical point heights. There
is no loss by the dimension of the ambient group. -/
namespace Bogomolov
open Filter Set
noncomputable section

theorem unbounded_nat_factor {x B : ℝ} (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)*x ≤ B) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨k,hk⟩ := exists_nat_gt (B/x)
  obtain ⟨n,hn,he⟩ := (h.and (eventually_ge_atTop k)).exists
  exact hn.not_gt ((div_lt_iff₀ hx).mp (hk.trans_le (Nat.cast_le.mpr he)))

theorem asymptotic_dominance {p q : ℝ} {s : ℕ}
    (h : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (↑(k*n:ℕ):ℝ)*q - (↑((k+1)*n:ℕ):ℝ)*p - (s:ℝ)*q ≤ 0) : q ≤ p := by
  apply sub_nonpos.mp
  apply unbounded_nat_factor (B := p)
  refine Eventually.of_forall fun k => ?_
  have he : k*q - (k+1:ℝ)*p ≤ 0 := by
    apply unbounded_nat_factor (B := s*q)
    filter_upwards [h k] with n hn
    push_cast at hn
    linarith
  linarith

variable {A I J F : Type*} [AddCommGroup A] [Field F] [Fintype I] [Fintype J]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F} {Q : A → J → F}

theorem KummerPresentation.canonical_bounded (H : KummerPresentation P) :
    ∃ C : ℝ, ∀ x, |canonical P 1 x - absHeight (P x)| ≤ C := by
  obtain ⟨B,hB⟩ := H.approx
  refine ⟨(B+|absHeight (P 0)|)/3,fun x => ?_⟩
  rw [abs_sub_comm]
  simpa only [canonical,Nat.cast_one,div_one,iterateHeight,pow_zero,one_mul,one_smul,mul_one]
    using tate_error hB x 0

theorem BiWitness.canonical_compare (H : PolarizedModel P) (G : KummerPresentation Q)
    {d : ℕ} (hQ : RegularSeries P Q d)
    {s m n : ℕ} (h : BiWitness P Q (m+s,s) (s,n)) (x : A) :
    (n:ℝ)*canonical Q 1 x - (m:ℝ)*canonical P 1 x - (s:ℝ)*canonical Q 1 x ≤ 0 := by
  let q (x : A) := (n:ℝ)*canonical Q 1 x - (m:ℝ)*canonical P 1 x - (s:ℝ)*canonical Q 1 x
  have hd := (RegularSeries.refl P).diagonal hQ
  obtain ⟨U,C,ho,hu,hb⟩ := h.height H.nonzero G.nonzero (hd.irreducible H.integral)
  obtain ⟨c,hc⟩ := H.canonical_bounded
  obtain ⟨a,ha⟩ := G.canonical_bounded
  have ho' : @IsOpen A (zariski P) U := continuous_def.mp hd.continuous U ho
  refine H.quadratic_nonpos ho' hu q ?_ ?_ (C + m*c + (n+s:ℝ)*a) ?_ x
  · intro z w
    unfold q
    linear_combination (n:ℝ) * G.parallelogram 1 z w - (m:ℝ) * H.parallelogram 1 z w -
      (s:ℝ) * G.parallelogram 1 z w
  · intro z k
    unfold q
    rw [H.smul,G.smul]
    ring
  · intro y hy
    have h' : (s:ℝ) * absHeight (P y) + n * absHeight (Q y) ≤
        C + (((m+s:ℕ):ℝ) * absHeight (P y) + s * absHeight (Q y)) := hb y hy
    rw [Nat.cast_add] at h'
    have a₁ := (abs_le.mp (ha y)).1
    have a₂ := (abs_le.mp (ha y)).2
    have c₁ := (abs_le.mp (hc y)).1
    unfold q
    linarith [mul_le_mul_of_nonneg_left a₁ (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_left a₂ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left c₁ (Nat.cast_nonneg (α := ℝ) m)]

theorem canonical_le_of_mixed_degree (H : PolarizedModel P) (G : KummerPresentation Q)
    {d : ℕ} (hQ : RegularSeries P Q d) (hr : 0 < ambientDim P)
    (hpq : projectiveMixed P Q 1 ≤ projectiveMixed P Q 0)
    (h₀ : 0 < projectiveMixed P Q 0)
    (hdeg : projectiveMixed P Q 0 ≤ projectiveDegree P univ) (x : A) :
    canonical Q 1 x ≤ canonical P 1 x := by
  have hi := ((RegularSeries.refl P).diagonal hQ).irreducible H.integral
  obtain ⟨c,hc⟩ := hQ.rational
  have hdim := hc.dimension_eq H.nonzero G.nonzero hi
  obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hd : dimension (diagonalSeries P Q) univ = r+1 := hdim.trans hr'
  have h := biRank_order H.nonzero G.nonzero hi
  rw [hd] at h
  have hu : UpperPencil (biRank P Q) (r+1) (projectiveMixed P Q 0) := by
    refine ⟨h,h₀,by simp [projectiveMixed,hd],?_⟩
    intro i he
    simpa only [projectiveMixed,hd,he,Nat.add_sub_cancel,Nat.sub_zero] using hpq
  have he : projectiveMixed P Q 0 ≤ mixedLead (biRank P Q) (r+1) 0 := by
    rw [← hd,hdim,hc.left_lead H.nonzero G.nonzero hi]
    exact hdeg
  obtain ⟨s,hs⟩ := (projective_multiplier H.nonzero G.nonzero hi hu he).exists
  exact asymptotic_dominance (s := s) (fun k => (hs k).mono fun _ hn =>
    BiWitness.canonical_compare H G hQ hn x)

end
end Bogomolov

