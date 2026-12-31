import Bogomolov.ArithCutSeries

/-! Summing the residual dimension bounds along powers of the
pencil equation. All dimensions before restriction are computed in a
domain. All dimensions after restriction are in the target field. -/
namespace Bogomolov
open Module Finset
noncomputable section
variable {K R L : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Field L] [Algebra K L]
    {A B W V : Submodule K R} {U' V' : Submodule K L} {g b : R}
    {e : R →ₐ[K] L} {d t s m n l p : ℕ}

def sectionCount (A : Submodule K R) : ℤ := finrank K A

theorem pencil_residual_bound (hg : g ≠ 0) (hb : b ∈ B) (hb' : e b ≠ 0)
    (hU : U'.FG) (hV : V'.FG) (hv : V' ≠ ⊥)
    (h : ∀ a ≥ t, LinearGrowth (U'^a) V' d) (hd : 0 < d)
    (hB : B.map e.toLinearMap = biSpace U' V' (l,p))
    {j k : ℕ} (hm : t ≤ m)
    (hW : (W * V^k : Submodule K R).map e.toLinearMap = biSpace U' V' (m,n)) :
    sectionCount ((vanishingSpace A B W V g j k).map (pencilResidue e hg j b)) ≤
      max 0 (biSpaceRank U' V' (m,n) - biSpaceRank U' V' (l,p) + d) := by
  let Z := (vanishingSpace A B W V g j k).map (pencilResidue e hg j b)
  change sectionCount Z ≤ _
  by_cases hz : Z = ⊥
  · rw [hz,sectionCount,finrank_bot,Nat.cast_zero]
    exact le_max_left _ _
  have h₁ : Z ≤ biSpace U' V' (m,n) :=
    (pencilResidue_image e hg hb).trans_eq hW
  have h₂ : biSpace U' V' (l,p) ≠ ⊥ := by
    rw [← hB]
    exact (Submodule.ne_bot_iff _).mpr ⟨e b,⟨b,hb,rfl⟩,hb'⟩
  have h₃ := dyson_bigrowth_bound (m := (m,n)) (n := (l,p)) h hd hm hU hV hv hz h₂ h₁ le_rfl
  have h₄ : Z * biSpace U' V' (l,p) ≤ translatedSpace (e b) (biSpace U' V' (m,n)) := by
    rw [← hB,← hW]
    exact pencilResidue_product e hg hb
  have := biSpace_finite hU hV (m,n)
  have := translated_finite (A := biSpace U' V' (m,n)) (e b)
  have h₅ := Submodule.finrank_mono h₄
  rw [translated_rank _ hb'] at h₅
  apply le_max_of_le_right
  unfold sectionCount biSpaceRank
  omega

theorem pencil_filtration_bound [Module.Finite K A] [Module.Finite K W]
    (hg : g ≠ 0) (hv : g ∈ V) (he : e g = 0) (hb : b ∈ B) (hb' : e b ≠ 0)
    (hU : U'.FG) (hV : V'.FG) (hV' : V' ≠ ⊥)
    (h : ∀ a ≥ t, LinearGrowth (U'^a) V' d) (hd : 0 < d)
    (hm : t ≤ m) (hB : B.map e.toLinearMap = biSpace U' V' (l,p))
    (hW : ∀ k, (W * V^k : Submodule K R).map e.toLinearMap = biSpace U' V' (m,s+k))
    (hc : ∀ k, (W*V^(k+1) : Submodule K R) ⊓ LinearMap.ker e.toLinearMap =
      (W*V^k : Submodule K R).map (LinearMap.mulRight K g))
    (hstart : A*B ≤ W*V^n) (hend : finrank K W < finrank K B) :
    sectionCount A ≤ ∑ k ∈ range n, max 0
      (biSpaceRank U' V' (m,s+(k+1)) - biSpaceRank U' V' (l,p) + d) := by
  have hseq (k j : ℕ) : sectionCount (vanishingSpace A B W V g j k) ≤
      ∑ i ∈ range k, max 0 (biSpaceRank U' V' (m,s+(i+1)) - biSpaceRank U' V' (l,p) + d) := by
    induction k generalizing j with
    | zero =>
      rw [vanishingSpace_last hend,sectionCount,finrank_bot,Nat.cast_zero,sum_range_zero]
    | succ k ih =>
      have := Submodule.finiteDimensional_of_le (vanishingSpace_le A B W V g j (k+1))
      have hr := arith_map_rank (pencilResidue e hg j b) (vanishingSpace A B W V g j (k+1))
      rw [pencilResidue_kernel hg hv he hb hb' (hc k)] at hr
      have hh := pencil_residual_bound (A := A) (j := j) hg hb hb' hU hV hV' h hd
        hB hm (hW (k+1))
      have ht := add_le_add (ih (j+1)) hh
      rw [sum_range_succ]
      refine le_trans ?_ ht
      unfold sectionCount
      rw [← hr,Nat.cast_add,add_comm]
  have h₀ := hseq n 0
  rwa [vanishingSpace_zero hstart] at h₀

end
end Bogomolov
