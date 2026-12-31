import Bogomolov.ArithSurface

/-! Reduction of adjacent mixed coefficient inequalities to the
surface case, by repeated pencils over simple transcendental extensions. -/
namespace Bogomolov
open Filter Set Module IntermediateField
noncomputable section

def adjacentDegree (H : Grid → ℤ) (i j : ℕ) :=
  mixedLead H (i+2) j * mixedLead H i (j+2) ≤ mixedLead H (i+1) (j+1)^2

variable {H G : Grid → ℤ} {n i j : ℕ}

theorem gridDiff_flip (H : Grid → ℤ) (d : Grid) (n : ℕ) :
    gridDiff d n (H ∘ Prod.swap) = (gridDiff d.swap n H) ∘ Prod.swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    simp only [Function.comp_apply,gridDiff_succ,ih]
    rfl

theorem mixedDiff_flip (H : Grid → ℤ) (i j : ℕ) :
    mixedDiff (H ∘ Prod.swap) i j = mixedDiff H j i ∘ Prod.swap := by
  rw [mixedDiff,gridDiff_flip,gridDiff_flip,gridDiff_swap]
  rfl

theorem arith_swap_tendsto : Tendsto (Prod.swap : Grid → Grid) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k.swap] with p hp
  exact ⟨hp.2,hp.1⟩

theorem GridOrder.flip (h : GridOrder H n) : GridOrder (H ∘ Prod.swap) n := by
  intro a b hab
  rw [mixedDiff_flip]
  exact arith_swap_tendsto.eventually (h b a (by omega))

theorem GridOrder.mixed_flip (h : GridOrder H (n+1)) (hij : i+j = n) :
    mixedLead (H ∘ Prod.swap) i j = mixedLead H j i := by
  have h₁ := h.flip.top hij
  rw [mixedDiff_flip] at h₁
  have h₂ := arith_swap_tendsto.eventually (h.top (i := j) (j := i) (by omega))
  obtain ⟨_,ha,hb⟩ := (h₁.and h₂).exists
  exact ha.symm.trans hb

theorem GridOrder.adjacent_flip (h : GridOrder H (i+j+3))
    (he : adjacentDegree (H ∘ Prod.swap) j i) : adjacentDegree H i j := by
  unfold adjacentDegree at *
  rw [h.mixed_flip (by omega),h.mixed_flip (by omega),h.mixed_flip (by omega),mul_comm] at he
  exact he

theorem adjacentDegree.restrict
    (h : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H)
    (hg : adjacentDegree G i j) : adjacentDegree H i (j+1) := by
  unfold adjacentDegree at *
  rw [mixedLead_restrict h,mixedLead_restrict h,mixedLead_restrict h] at hg
  exact hg

theorem mixedLead_right_zero (h : ∀ᶠ k in atTop, fwdDiff gridY H k = 0) (i j : ℕ) :
    mixedLead H i (j+1) = 0 := by
  have he : (fun k => (0:ℤ)) =ᶠ[atTop] fwdDiff gridY H := h.mono fun _ ht => ht.symm
  have hh := mixedLead_restrict (G := fun _ => 0) he i j
  rw [← hh,mixedLead,mixedDiff,gridDiff_zero,gridDiff_zero]
  obtain ⟨_,hk⟩ := (grid_constant (H := fun _ => 0)
    (Eventually.of_forall fun _ => sub_self _) (Eventually.of_forall fun _ => sub_self _)).exists
  exact hk.symm

universe v
variable {K : Type*} {L : Type v} [Field K] [Infinite K] [Field L] [Algebra K L]
    {U V : Submodule K L}

def lowerDegreeCase (L : Type v) [Field L] (i j : ℕ) : Prop :=
  ∀ {F : Type v} [Field F] [Infinite F] [Algebra F L] {A B : Submodule F L},
    A.FG → B.FG → GridOrder (biSpaceRank A B) (i+j+3) → adjacentDegree (biSpaceRank A B) i j

omit [Infinite K] in
theorem biSpaceRank_zero_right (U : Submodule K L) :
    ∀ᶠ k in atTop, fwdDiff gridY (biSpaceRank U ⊥) k = 0 := by
  filter_upwards [eventually_ge_atTop ((0,1):Grid)] with k hk
  have h (l : Grid) (hl : 0 < l.2) : biSpaceRank U ⊥ l = 0 := by
    have hz : biSpace U ⊥ l = ⊥ := by
      change U^l.1 * (0 : Submodule K L)^l.2 = 0
      rw [zero_pow hl.ne',mul_zero]
    rw [biSpaceRank,hz,finrank_bot,Nat.cast_zero]
  rw [fwdDiff,h (k+gridY) (show 0 < k.2+1 by omega),h k hk.2,sub_self]

theorem biSpace_index_step (hu : U.FG) (hv : V.FG)
    (h : GridOrder (biSpaceRank U V) (i+(j+1)+3)) (ih : lowerDegreeCase L i j) :
    adjacentDegree (biSpaceRank U V) i (j+1) := by
  by_cases hz : ∀ᶠ k in atTop, fwdDiff gridY (biSpaceRank U V) k = 0
  · rw [adjacentDegree,mixedLead_right_zero hz,zero_mul]
    exact sq_nonneg _
  have hv' : V ≠ ⊥ := by rintro rfl;exact hz (biSpaceRank_zero_right _)
  obtain ⟨t,_,ht⟩ := (projective_cut_alternative hu hv hv').resolve_left hz
  have hg : GridOrder (biSpaceRank (restrictSeries K⟮t⟯ U) (restrictSeries K⟮t⟯ V)) (i+j+3) :=
    h.restrict ht
  have : Infinite K⟮t⟯ := Infinite.of_injective (algebraMap K K⟮t⟯) (algebraMap K K⟮t⟯).injective
  exact adjacentDegree.restrict ht
    (ih (restrictSeries_fg _ hu) (restrictSeries_fg _ hv) hg)


theorem biSpace_index_induction (hu : U.FG) (hv : V.FG)
    (h : GridOrder (biSpaceRank U V) (i+j+3))
    (ih : ∀ p q, p+q < i+j → lowerDegreeCase L p q) :
    adjacentDegree (biSpaceRank U V) i j := by
  cases j with
  | succ j => exact biSpace_index_step hu hv h (ih i j (by omega))
  | zero =>
    cases i with
    | zero => exact biSpace_surface_index hu hv h
    | succ i =>
      have he : biSpaceRank U V ∘ Prod.swap = biSpaceRank V U :=
        funext (biSpaceRank_flip _ _)
      have h' := h.flip
      rw [he,show i.succ+0+3 = 0+(i+1)+3 by omega] at h'
      apply h.adjacent_flip (i := i+1) (j := 0)
      rw [he]
      exact biSpace_index_step hv hu h' (ih 0 i (by omega))

theorem biSpace_index_same (L : Type v) [Field L] (i j : ℕ) : lowerDegreeCase L i j := by
  generalize h : i+j = n
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    intro F _ _ _ A B ha hb ht
    exact biSpace_index_induction ha hb ht (fun p q hp => ih _ (hp.trans_eq h) p q rfl)

theorem biSpace_index (hu : U.FG) (hv : V.FG) (i j : ℕ)
    (h : GridOrder (biSpaceRank U V) (i+j+3)) :
    mixedLead (biSpaceRank U V) (i+2) j * mixedLead (biSpaceRank U V) i (j+2) ≤
      mixedLead (biSpaceRank U V) (i+1) (j+1)^2 :=
  biSpace_index_induction hu hv h (fun p q _ => biSpace_index_same L p q)

end
end Bogomolov
