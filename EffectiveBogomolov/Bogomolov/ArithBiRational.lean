import Bogomolov.ArithBiPositive

/-! Comparing a bivariate system with an underlying single projective
presentation. A rational coordinate expression needs a common scale
nonzero at just one point of the irreducible image. -/
namespace Bogomolov
open Module Filter Set
noncomputable section
variable {Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

def RationalSeries (P : Y → I → F) (Q : Y → J → F) (d : ℕ) (c : Y → F) : Prop :=
  c ≠ 0 ∧ ∀ j, c * (fun y => Q y j) ∈ (linearSeries P)^d

variable {d : ℕ} {c : Y → F}

theorem RationalSeries.multiply (h : RationalSeries P Q d c)
    {s : Y → F} (hs : s ∈ linearSeries Q) : c*s ∈ (linearSeries P)^d := by
  induction hs using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    exact h.2 j
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ ih => rw [mul_smul_comm];exact Submodule.smul_mem _ r ih

theorem RationalSeries.power (h : RationalSeries P Q d c) {n : ℕ}
    {s : Y → F} (hs : s ∈ (linearSeries Q)^n) : c^n*s ∈ (linearSeries P)^(d*n) := by
  induction n generalizing s with
  | zero => simpa only [pow_zero,one_mul,Nat.mul_zero] using hs
  | succ n ih =>
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on (C := fun s => c^(n+1)*s ∈ (linearSeries P)^(d*(n+1))) hs ?_ ?_
    · intro a ha b hb
      rw [pow_succ,mul_mul_mul_comm,Nat.mul_succ,pow_add]
      exact Submodule.mul_mem_mul (ih ha) (h.multiply hb)
    · intro _ _ h₁ h₂;rw [mul_add (c^(n+1))];exact Submodule.add_mem _ h₁ h₂

theorem RationalSeries.biPower (h : RationalSeries P Q d c) {m n : ℕ}
    {s : Y → F} (hs : s ∈ biSeries P Q (m,n)) : c^n*s ∈ (linearSeries P)^(m+d*n) := by
  change s ∈ (linearSeries P)^m * (linearSeries Q)^n at hs
  refine Submodule.mul_induction_on (C := fun s => c^n*s ∈ (linearSeries P)^(m+d*n)) hs ?_ ?_
  · intro a ha b hb
    rw [pow_add,mul_left_comm]
    exact Submodule.mul_mem_mul ha (h.power hb)
  · intro _ _ h₁ h₂;rw [mul_add];exact Submodule.add_mem _ h₁ h₂

variable [Fintype I] [Fintype J]

theorem RationalSeries.not_zero (h : RationalSeries P Q d c)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {m n : ℕ} {s : Y → F} (hs : s ∈ biSeries P Q (m,n)) (hs' : s ≠ 0) : c^n*s ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hq z)
  let t := c * (fun y => Q y j)
  have ht : t ∈ biSeries P Q (d,0) := by
    simp only [biSeries,pow_zero,mul_one]
    exact h.2 j
  have ht' : t ≠ 0 := Function.ne_iff.mpr ⟨z,mul_ne_zero hz hj⟩
  obtain ⟨y,hy⟩ := Function.ne_iff.mp (biSeries_regular hp hq hi ht hs ht' hs')
  change (c y * Q y j) * s y ≠ 0 at hy
  exact Function.ne_iff.mpr ⟨y,by
    rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_ne_zero (pow_ne_zero n (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
      (right_ne_zero_of_mul hy)⟩

theorem RationalSeries.rank (h : RationalSeries P Q d c)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) (m n : ℕ) :
    biRank P Q (m,n) ≤ hilbert (locusIdeal P univ) (m+d*n) := by
  let L := LinearMap.codRestrict ((linearSeries P)^(m+d*n))
    ((LinearMap.mulLeft F (c^n)).domRestrict (biSeries P Q (m,n)))
    (fun s => h.biPower s.prop)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    apply Subtype.ext
    by_contra hn
    exact h.not_zero hp hq hi s.prop hn (congrArg Subtype.val hs)
  have : Module.Finite F ↥((linearSeries P)^(m+d*n) : Submodule F (Y → F)) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (linearSeries_finite P)).pow _)
  have e := LinearMap.finrank_le_finrank_of_injective hL
  rw [← powerRank_hilbert,powerRank_series]
  exact Int.ofNat_le.mpr e


omit [Fintype J] in
theorem biRank_left (P : Y → I → F) (Q : Y → J → F) (m : ℕ) :
    biRank P Q (m,0) = hilbert (locusIdeal P univ) m := by
  rw [biRank,← powerRank_hilbert,powerRank_series,pow_zero,mul_one]

omit [Fintype I] in
theorem biRank_right (P : Y → I → F) (Q : Y → J → F) (n : ℕ) :
    biRank P Q (0,n) = hilbert (locusIdeal Q univ) n := by
  rw [biRank,← powerRank_hilbert,powerRank_series,pow_zero,one_mul]

theorem diagonalSeries_dim_left (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    dimension P univ ≤ dimension (diagonalSeries P Q) univ := by
  apply (hilbert_numerical (locus_homogeneous _ _)).dim_mono
    (hilbert_numerical (locus_homogeneous _ _)) (locus_hilbert_pos P hp hi.1)
  intro n
  rw [← biRank_left P Q,← biRank_diagonal]
  exact biRank_monotone hp hq hi (show (n,0) ≤ (n,n) from ⟨le_rfl,Nat.zero_le _⟩)

theorem RationalSeries.dimension_eq (h : RationalSeries P Q d c)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    dimension (diagonalSeries P Q) univ = dimension P univ := by
  apply le_antisymm _ (diagonalSeries_dim_left hp hq hi)
  have hv := (projective_veronese hp hi.1 (q := 1+d) (by omega)).1
  apply le_trans _ hv.le
  have hD (x : Y) : diagonalSeries P Q x ≠ 0 := outerVector_ne (hp x) (hq x)
  apply (hilbert_numerical (locus_homogeneous _ _)).dim_mono
    (hilbert_numerical (locus_homogeneous _ _)) (locus_hilbert_pos _ hD hi.1)
  intro n
  rw [← biRank_diagonal,hilbert_veronese,show n*(1+d) = n+d*n by ring]
  exact h.rank hp hq hi n n

theorem arith_parallel_le {f g : ℕ → ℤ} {a b : ℤ} {r : ℕ}
    (hf : ∀ᶠ n in atTop, diff r f n = a) (hg : ∀ᶠ n in atTop, diff r g n = b)
    (h : ∀ n, f n ≤ g n) : a ≤ b := by
  by_contra! he
  apply diff_not_neg (fun n => g n - f n) (fun _ => sub_nonneg.mpr (h _)) r
  filter_upwards [hf,hg] with n hn hn'
  rw [diff_sub,hn',hn]
  exact sub_neg.mpr he

theorem arith_grid_slice (H : Grid → ℤ) (r m n : ℕ) :
    diff r (fun a => H (a,n)) m = mixedDiff H r 0 (m,n) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [diff_succ,ih,ih,mixedDiff_succ_left,fwdDiff]
    rfl

theorem RationalSeries.left_lead (h : RationalSeries P Q d c)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    mixedLead (biRank P Q) (dimension P univ) 0 = projectiveDegree P univ := by
  have ht := biRank_order hp hq hi
  rw [h.dimension_eq hp hq hi] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.top (i := dimension P univ) (j := 0) rfl)
  have hs : ∀ᶠ m in atTop,
      diff (dimension P univ) (fun a => biRank P Q (a,k.2)) m =
        mixedLead (biRank P Q) (dimension P univ) 0 := by
    filter_upwards [eventually_ge_atTop k.1] with m hm
    rw [arith_grid_slice]
    exact hk _ ⟨hm,le_rfl⟩
  have hd := (hilbert_numerical (locus_homogeneous P univ)).degree
  apply le_antisymm
  · have hd' : ∀ᶠ m in atTop, diff (dimension P univ)
        (fun a => hilbert (locusIdeal P univ) (a+d*k.2)) m = projectiveDegree P univ := by
      simp_rw [diff_shift]
      exact (tendsto_add_atTop_nat _).eventually hd
    exact arith_parallel_le hs hd' (fun m => h.rank hp hq hi m k.2)
  · exact arith_parallel_le hd hs fun m => by
      rw [← biRank_left P Q]
      exact biRank_monotone hp hq hi (show (m,0) ≤ (m,k.2) from ⟨le_rfl,Nat.zero_le _⟩)


theorem arith_grid_slice_right (H : Grid → ℤ) (r m n : ℕ) :
    diff r (fun b => H (m,b)) n = mixedDiff H 0 r (m,n) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [diff_succ,ih,ih,mixedDiff_succ_right,fwdDiff]
    rfl

omit [Fintype I] [Fintype J] in
theorem diagonalSeries_swap_continuous (P : Y → I → F) (Q : Y → J → F) :
    @Continuous Y Y (zariski (diagonalSeries P Q)) (zariski (diagonalSeries Q P)) id := by
  exact regular_continuous (fun i => MvPolynomial.X i.swap)
    (fun _ => MvPolynomial.isHomogeneous_X F _)
    (fun _ => ⟨1,one_ne_zero,by ext;simp [diagonalSeries,outerVector,mul_comm]⟩)

omit [Fintype I] [Fintype J] in
theorem diagonalSeries_swap (P : Y → I → F) (Q : Y → J → F) :
    zariski (diagonalSeries P Q) = zariski (diagonalSeries Q P) :=
  TopologicalSpace.ext (funext fun s => propext
    ⟨fun hs => continuous_def.mp (diagonalSeries_swap_continuous Q P) s hs,
      fun hs => continuous_def.mp (diagonalSeries_swap_continuous P Q) s hs⟩)

theorem diagonalSeries_swap_dim (P : Y → I → F) (Q : Y → J → F) :
    dimension (diagonalSeries P Q) univ = dimension (diagonalSeries Q P) univ := by
  apply congrArg dimOf
  funext n
  rw [← biRank_diagonal,← biRank_diagonal,← biRank_flip P Q]
  rfl

theorem RationalSeries.right_lead (h : RationalSeries Q P d c)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    mixedLead (biRank P Q) 0 (dimension Q univ) = projectiveDegree Q univ := by
  have hi' : @IsIrreducible Y (zariski (diagonalSeries Q P)) univ :=
    diagonalSeries_swap P Q ▸ hi
  have ht := biRank_order hp hq hi
  rw [diagonalSeries_swap_dim,h.dimension_eq hq hp hi'] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.top (i := 0) (j := dimension Q univ) (Nat.zero_add _))
  have hs : ∀ᶠ n in atTop,
      diff (dimension Q univ) (fun b => biRank P Q (k.1,b)) n =
        mixedLead (biRank P Q) 0 (dimension Q univ) := by
    filter_upwards [eventually_ge_atTop k.2] with n hn
    rw [arith_grid_slice_right]
    exact hk _ ⟨le_rfl,hn⟩
  have hd := (hilbert_numerical (locus_homogeneous Q univ)).degree
  apply le_antisymm
  · have hd' : ∀ᶠ n in atTop, diff (dimension Q univ)
        (fun b => hilbert (locusIdeal Q univ) (b+d*k.1)) n = projectiveDegree Q univ := by
      simp_rw [diff_shift]
      exact (tendsto_add_atTop_nat _).eventually hd
    exact arith_parallel_le hs hd' fun n => by
      rw [← biRank_flip Q P]
      exact h.rank hq hp hi' n k.1
  · exact arith_parallel_le hd hs fun n => by
      rw [← biRank_right P Q]
      exact biRank_monotone hp hq hi (show (0,n) ≤ (k.1,n) from ⟨Nat.zero_le _,le_rfl⟩)

end
end Bogomolov
