import Bogomolov.ArithPowerSmall
import Bogomolov.ArithFiniteMap

/-! Rank amplification of an asymptotically small space by the
Hopf dimension inequality. -/
namespace Bogomolov
open Set Module Filter
noncomputable section

variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}
    {n k : ℕ} {U : Submodule F (X → F)}

theorem arith_hopf_power (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ)
    (hu : U ≤ linearSeries (seriesPower P n)) (hr : k < finrank F U) (m : ℕ) :
    m*k < finrank F ↥(U^m : Submodule F (X → F)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have := linearSeries_finite (seriesPower P n)
  have : Module.Finite F U := Submodule.finiteDimensional_of_le hu
  have h₀ (m : ℕ) : Module.Finite F ↥(U^m : Submodule F (X → F)) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite F U›).pow _)
  rw [linearSeries_pow] at hu
  induction m with
  | zero =>
    rw [Nat.zero_mul,pow_zero,← pow_zero (linearSeries P),← powerRank_series]
    exact powerRank_pos hp _
  | succ m ih =>
    have h₁ := h₀ m
    have h₂ := h₀ (m+1)
    have ht : U^m ≤ (linearSeries P)^(n*m) := by
      rw [pow_mul];exact pow_le_pow_left hu _
    have h := hopf_dimension (U^m) U (U^(m+1))
      ((Nat.zero_le _).trans_lt ih) ((Nat.zero_le _).trans_lt hr)
      (fun _ hx _ hy => by rw [pow_succ];exact Submodule.mul_mem_mul hx hy)
      (fun _ hx _ hy => linearSeries_multiplicative hi _ _ _ (ht hx) _ (hu hy))
    rw [Nat.succ_mul]
    omega

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] {a : ℝ}

theorem PowerSmall.maximum (h : PowerSmall P n U a) (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hr : k < finrank F U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, a-ε ≤ seriesMaximum (seriesPower P (m*n)) (m*k) / m := by
  obtain ⟨C,hC⟩ := h _ (half_pos hε)
  filter_upwards [eventually_gt_atTop 0,(arith_const_div C).eventually_le_const
    (half_pos hε)] with m hm he
  have h₀ := arith_hopf_power hp hi h.subset hr m
  have := smallSeries_finite (seriesPower P (m*n)) (m*(a-ε/2)-C)
  have h₁ : m*(a-ε/2)-C ≤ seriesMaximum (seriesPower P (m*n)) (m*k) :=
    le_csSup (seriesThresholds_bdd _ _) (show m*(a-ε/2)-C ∈
      seriesThresholds (seriesPower P (m*n)) (m*k) from
        h₀.trans_le (Submodule.finrank_mono (hC m)))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)] at he
  linarith

theorem PowerSmall.of_sup_rank [Nonempty X] (hp : ∀ x, P x ≠ 0) (hn : 0 < n)
    (hi : @IsIrreducible X (zariski P) univ)
    {S : Set (X → F)} (hf : S.Finite) (hr : k < finrank F (Submodule.span F S))
    (hs : ∀ s ∈ S, PowerSmall P n (Submodule.span F {s}) a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, a-ε ≤ seriesMaximum (seriesPower P (m*n)) (m*k) / m := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,Submodule.span_empty,finrank_bot] at hr;omega
    · exact h
  exact (powerSmall_span hp hn hf hne hs).maximum hp hi hr hε

end
end Bogomolov
