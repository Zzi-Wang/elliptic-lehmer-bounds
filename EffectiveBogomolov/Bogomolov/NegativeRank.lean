import Bogomolov.ColonRank
import Bogomolov.ArithDegreeReduction

/-! Dimension of spaces of multipliers of mixed series on hyperplane
sections. A fixed auxiliary degree s puts all the cuts past the
regularity threshold. -/
namespace Bogomolov
open Module IntermediateField Filter
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V : Submodule K L}

def negativeRank (U V : Submodule K L) (s m n : ℕ) : ℤ :=
  finrank K (seriesColon (biSpace U V (m,s)) (biSpace U V (s,n)))

theorem negativeRank_nonneg (U V : Submodule K L) (s m n : ℕ) :
    0 ≤ negativeRank U V s m n := Int.natCast_nonneg _

theorem negativeRank_le (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥) (s m n : ℕ) :
    negativeRank U V s m n ≤ biSpaceRank U V (m,s) := by
  have := biSpace_finite hu hv (m,s)
  exact Int.ofNat_le.mpr (seriesColon_rank_le (biSpace_nonzero hu' hv' (s,n)))

theorem negativeRank_eq_zero (hu : U.FG) (hv : V.FG) {s m n : ℕ}
    (h : biSpaceRank U V (m,s) < biSpaceRank U V (s,n)) :
    negativeRank U V s m n = 0 := by
  have := biSpace_finite hu hv (m,s)
  rw [negativeRank, seriesColon_bot (Int.ofNat_lt.mp h),finrank_bot, Nat.cast_zero]

theorem negativeRank_lower (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥) (s m : ℕ) :
    biSpaceRank U V (m,s) ≤ negativeRank U V s (m+s) 0 := by
  have := biSpace_finite hu hv (m+s,s)
  have := seriesColon_finite (W := biSpace U V (m+s,s)) (biSpace_nonzero hu' hv' (s,0))
  exact Int.ofNat_le.mpr (Submodule.finrank_mono (seriesColon_start _ _ _ _))

variable {x y : L} {N : ℕ}

theorem PencilRegular.negativeRank_cut (h : PencilRegular U V x y N) (hu : U.FG) (hv : V.FG)
    (hu' : U ≠ ⊥) (hv' : V ≠ ⊥) (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (m s n : ℕ) (hs : N < s) :
    negativeRank U V s m n ≤ negativeRank U V s m (n+1) +
      negativeRank (restrictSeries K⟮y/x⟯ U) (restrictSeries K⟮y/x⟯ V) s m n := by
  cases s with
  | zero => omega
  | succ s =>
    have he : pencilGen K (y/x) • x = y := by
      rw [Algebra.smul_def,IntermediateField.algebraMap_apply]
      exact div_mul_cancel₀ _ hx'
    have hh := h.colon_rank hu hv hx hy hx' he (pencilGen_fraction _) m s
      (Nat.le_of_lt_succ hs) (biSpace_nonzero hu' hv' (s+1,n))
    unfold restrictSeries at hh
    rw [scalarSpan_biSpace,scalarSpan_biSpace,← biSpace_succ] at hh
    unfold negativeRank restrictSeries
    exact_mod_cast hh

end
end Bogomolov

