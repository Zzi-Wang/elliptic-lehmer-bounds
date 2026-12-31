import Bogomolov.ArithPowerSmallRank

/-! The product inequality for weighted finite independent systems
uses only asymptotic smallness of each of the finitely many pairs. -/
namespace Bogomolov
open Set Filter Module
open scoped Pointwise
noncomputable section

variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {P : X → I → F} {Q : X → J → F}
    {n p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {C : ℝ}
    {s : Fin p → X → F} {t : Fin q → X → F}

def rankPrefix (s : Fin p → X → F) (i : Fin p) :=
  range (fun k : Fin (i.val+1) => s (Fin.castLE i.isLt k))

omit [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem rankPrefix_finite (s : Fin p → X → F) (i : Fin p) : (rankPrefix s i).Finite :=
  finite_range _

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem rankPrefix_dimension (hs : LinearIndependent F s) (i : Fin p) :
    finrank F (Submodule.span F (rankPrefix s i)) = i.val+1 := by
  have hi : LinearIndependent F (fun k : Fin (i.val+1) => s (Fin.castLE i.isLt k)) :=
    hs.comp _ (Fin.castLE_injective i.isLt)
  exact (finrank_eq_card_basis (Basis.span hi)).trans (Fintype.card_fin _)

omit [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem rankPrefix_product (hs : LinearIndependent F s) (ht : LinearIndependent F t)
    (hs' : ∀ i, s i ∈ linearSeries P) (ht' : ∀ j, t j ∈ linearSeries Q)
    (h : SeriesDomain P Q) (i : Fin p) (j : Fin q) :
    i.val + j.val < finrank F (Submodule.span F (rankPrefix s i * rankPrefix t j)) := by
  have hs₀ := rankPrefix_finite s i
  have ht₀ := rankPrefix_finite t j
  let U := Submodule.span F (rankPrefix s i)
  let V := Submodule.span F (rankPrefix t j)
  let W := Submodule.span F (rankPrefix s i * rankPrefix t j)
  have : Module.Finite F U := Module.Finite.iff_fg.mpr (Submodule.fg_span hs₀)
  have : Module.Finite F W := Module.Finite.iff_fg.mpr (Submodule.fg_span (hs₀.mul ht₀))
  have hu : finrank F U = i.val+1 := rankPrefix_dimension hs _
  have hv : finrank F V = j.val+1 := rankPrefix_dimension ht _
  have hm : U*V = W := Submodule.span_mul_span _ _ _
  have h₁ : U ≤ linearSeries P := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩;exact hs' _)
  have h₂ : V ≤ linearSeries Q := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩;exact ht' _)
  have he := hopf_dimension U V W (by omega) (by omega)
    (fun _ ha _ hb => hm.le (Submodule.mul_mem_mul ha hb))
    (fun _ ha _ hb => h _ (h₁ ha) _ (h₂ hb))
  change i.val + j.val < finrank F W
  omega

theorem PowerSmall.product (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ) (hn : 0 < n)
    (ha : Antitone α) (hb : Antitone β)
    (hs : LinearIndependent F s) (ht : LinearIndependent F t)
    (hs' : ∀ i, s i ∈ linearSeries (seriesPower P n))
    (ht' : ∀ j, t j ∈ linearSeries (seriesPower Q n))
    (h : ∀ i j, PowerSmall (diagonalSeries P Q) n
      (Submodule.span F {s i * t j}) (α i + β j - C))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i j, α i + β j - C - ε ≤
      seriesMaximum (seriesPower (diagonalSeries P Q) (m*n)) (m*(i.val+j.val)) / m := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace X := ⟨hi.2⟩
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hd := seriesPower_domain (P := P) (Q := Q) (diagonalSeries_left hq)
    (diagonalSeries_right hp) n n
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply PowerSmall.of_sup_rank (diagonal_nonzero hp hq) hn hi
    ((rankPrefix_finite s i).mul (rankPrefix_finite t j))
    (rankPrefix_product hs ht hs' ht' hd i j) _ hε
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  exact (h _ _).mono (sub_le_sub (add_le_add
    (ha (show Fin.castLE i.isLt a ≤ i from Nat.le_of_lt_succ a.isLt))
    (hb (show Fin.castLE j.isLt b ≤ j from Nat.le_of_lt_succ b.isLt))) le_rfl)

end
end Bogomolov
