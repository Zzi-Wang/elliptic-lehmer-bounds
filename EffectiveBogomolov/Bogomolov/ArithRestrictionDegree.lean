import Bogomolov.ArithComplement

/-! Projection formula for the first mixed degree under hypersurface
restriction. The reverse inequality follows by passing to a
complementary presentation before restricting. -/
namespace Bogomolov
open Filter Set Module
noncomputable section
variable {X Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F} {d e r : ℕ} {s : Y → F} {u : X → Y}

omit [Fintype I] in
theorem SeriesSaturated.mixedLead (h : SeriesSaturated (linearSeries Q) (linearSeries P) d)
    (hd : dimension Q univ = r+1) :
    Bogomolov.mixedLead (biRank P Q) 1 r = d * projectiveDegree Q univ := by
  let H := hilbert (locusIdeal Q univ)
  obtain ⟨N,hN⟩ := h.power
  have he : biRank P Q =ᶠ[atTop] (fun k => H (k.2+d*k.1)) := by
    filter_upwards [eventually_ge_atTop ((0,N):Grid)] with k hk
    unfold H
    rw [biRank,← powerRank_hilbert,powerRank_series,hN _ hk.2,mul_comm]
  have hD := (hilbert_numerical (locus_homogeneous Q univ)).degree
  change ∀ᶠ n in atTop, diff (dimension Q univ) H n = projectiveDegree Q univ at hD
  rw [hd] at hD
  obtain ⟨M,hM⟩ := eventually_atTop.mp hD
  have hstep (n : ℕ) (hn : M ≤ n) (l : ℕ) :
      diff r H (n+l) - diff r H n = l * projectiveDegree Q univ := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h₁ := hM (n+l) (by omega)
      rw [diff_succ] at h₁
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith
  have h' (k : Grid) : mixedDiff (fun z : Grid => H (z.2+d*z.1)) 0 r k =
      diff r H (k.2+d*k.1) := by
    rw [← grid_section_right _ r k.1 k.2]
    exact diff_shift H r k.2 (d*k.1)
  apply gridValue_eventual
  filter_upwards [mixedDiff_congr he 1 r,eventually_ge_atTop ((0,M):Grid)] with k hk hk'
  rw [hk,mixedDiff_succ_left,fwdDiff,h',h']
  simp only [gridX,Prod.fst_add,Prod.snd_add,Nat.add_zero,Nat.mul_succ,← Nat.add_assoc]
  exact hstep _ (hk'.2.trans (Nat.le_add_right _ _)) _

theorem RegularSeries.mixed_saturated (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) univ) (hd : dimension Q univ = r+1)
    (hs : SeriesSaturated (linearSeries Q) (linearSeries P) d) :
    projectiveMixed P Q 1 = d * projectiveDegree Q univ := by
  rw [projectiveMixed,h.diagonal_dimension hq hp hi,hd,Nat.add_sub_cancel]
  exact hs.mixedLead hd

theorem projectiveMixed_restriction [IsAlgClosed F] {k : ℕ}
    (hr : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hi : @IsIrreducible Y (zariski Q) univ)
    (hi' : @IsIrreducible X (zariski (Q ∘ u)) univ)
    (hd : dimension Q univ = r+1+1) (hd' : dimension (Q ∘ u) univ = r+1)
    (hD : projectiveDegree (Q ∘ u) univ = k * projectiveDegree Q univ)
    (hs : s ∈ (linearSeries Q)^k) (hn : s ≠ 0) (ht : ∀ x, s (u x) = 0) :
    projectiveMixed (P ∘ u) (Q ∘ u) 1 = k * projectiveMixed P Q 1 := by
  obtain ⟨n,T,hT,h₁,h₂⟩ := hr.saturated_complement hp hq hc
  have hp' (x) : (P ∘ u) x ≠ 0 := hp _
  have hq' (x) : (Q ∘ u) x ≠ 0 := hq _
  have ht' (x) : (T ∘ u) x ≠ 0 := hT _
  have h₃ := projectiveMixed_restriction_le hr hp hq hi hi' hd hd' hD hs hn ht
  have h₄ := projectiveMixed_restriction_le h₁ hT hq hi hi' hd hd' hD hs hn ht
  have h₅ := (hr.diagonal h₁).mixed_saturated (diagonal_nonzero hp hT) hq hi hd h₂
  have h₆ := ((hr.pull u).diagonal (h₁.pull u)).mixed_saturated
    (diagonal_nonzero hp' ht') hq' hi' hd' (h₂.pull u)
  rw [projectiveMixed_add hr h₁ hp hT hq hi hd (Nat.succ_pos _)] at h₅
  rw [projectiveMixed_add (hr.pull u) (h₁.pull u) hp' ht' hq' hi' hd'
    (Nat.succ_pos _),hD] at h₆
  exact le_antisymm h₃ (by linarith [congrArg ((k:ℤ) * ·) h₅])

end
end Bogomolov
