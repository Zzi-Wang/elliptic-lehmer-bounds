import Bogomolov.ArithSectionSpace

/-! A section slope is a difference of two absolute determinant
heights. The second determinant uses the column of evaluations of
the section in place of one coordinate column. -/
namespace Bogomolov
open Matrix Module Set Finset
noncomputable section

variable {X I J K F : Type*} [Field F] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem arith_height_sum [Finite J] [Finite K] (x : K → F) (u : J → I → K) :
    absHeight (fun j => ∑ i, x (u j i)) ≤ Real.log (Fintype.card I) + absHeight x := by
  have h := absHeight_linear (fun a : J × I => x (u a.1 a.2)) (1 : I → F)
  have h₀ := absHeight_pow (1 : I → F) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at h₀
  simp only [Pi.one_apply,mul_one,h₀,add_zero,Nat.card_eq_fintype_card] at h
  exact h.trans (add_le_add le_rfl (absHeight_select x (Function.uncurry u)))

variable (P : X → I → F)

def sectionSlope (s : X → F) := absHeight (chartMinor P) - absHeight (sectionCoordinates P s)

theorem sectionSlope_smul (s : X → F) {c : F} (hc : c ≠ 0) :
    sectionSlope P (c • s) = sectionSlope P s := by
  have he : sectionCoordinates P (c • s) = c • sectionCoordinates P s := by
    funext a
    exact map_smul (sectionMinor P a.1 a.2) c s
  rw [sectionSlope,sectionSlope,he,absHeight_smul _ hc]

theorem sectionSlope_height (s : X → F) :
    sectionSlope P s = grassHeight (Submodule.span F (Set.range P)) -
      absHeight (sectionCoordinates P s) := by
  rw [sectionSlope,chartMinor_eq,grassHeight_eq _ (sectionBasis P)]
  rfl

theorem sectionSlope_zero_bound (s : X → F) :
    sectionSlope P s ≤ grassHeight (Submodule.span F (Set.range P)) := by
  rw [sectionSlope_height]
  exact sub_le_self _ (absHeight_nonneg _)

theorem sectionSlope_coordinate (j : I) : 0 ≤ sectionSlope P (fun x => P x j) := by
  let u (a : MinorRows P × Fin (arithRank P)) := Function.update a.1 a.2 j
  have he : sectionCoordinates P (fun x => P x j) = chartMinor P ∘ u := by
    funext a
    exact sectionMinor_coordinate P a.1 a.2 j
  rw [sectionSlope,he]
  exact sub_nonneg.mpr (absHeight_select _ _)

theorem sectionSlope_evaluation {s : X → F} (hs : s ∈ linearSeries P)
    {x : X} (hx : s x ≠ 0) :
    sectionSlope P s ≤ absHeight (P x) + Real.log (arithRank P) := by
  have hn : s ≠ 0 := Function.ne_iff.mpr ⟨x,hx⟩
  have hp : P x ≠ 0 := by
    obtain ⟨f,hf⟩ := section_linear P hs
    intro h
    exact hx (by rw [hf,h,map_zero])
  let u (a : MinorRows P) (i : Fin (arithRank P)) := ((a,i), a i)
  let v := fun z : (MinorRows P × Fin (arithRank P)) × I =>
    sectionCoordinates P s z.1 * P x z.2
  have e : (fun a => ∑ i, v (u a i)) = (s x) • chartMinor P := by
    funext a
    have h := congrFun (section_interpolate P hs a) x
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] at h
    exact h.symm
  have h := arith_height_sum v u
  rw [e,absHeight_smul _ hx,Fintype.card_fin,
    show absHeight v = _ from absHeight_segre (sectionCoordinates_nonzero P hs hn) hp] at h
  rw [sectionSlope]
  linarith

end
end Bogomolov
