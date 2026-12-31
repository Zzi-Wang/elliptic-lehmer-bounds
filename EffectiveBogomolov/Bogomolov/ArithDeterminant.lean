import Bogomolov.ArithMinima

/-! Comparison of the sum of successive section slopes with the
absolute Grassmann height of an arbitrary evaluation space. -/
namespace Bogomolov
open Matrix Module Set
noncomputable section

variable {X I F : Type*} [Field F] [Fintype I] (P : X → I → F)

def sectionMatrix (s : Fin (arithRank P) → X → F) :
    Matrix (Fin (arithRank P)) (Fin (arithRank P)) F :=
  Matrix.of fun i j => s j (sectionSample P i)

theorem sectionMatrix_nonzero {s : Fin (arithRank P) → X → F}
    (hs : ∀ j, s j ∈ linearSeries P) (hi : LinearIndependent F s) :
    (sectionMatrix P s).det ≠ 0 := by
  have he : (sectionMatrix P s).col =
      LinearMap.funLeft F F (sectionSample P) ∘ s := rfl
  have hspan : Submodule.span F (Set.range s) ≤ linearSeries P :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hs j)
  have hl : LinearIndependent F (sectionMatrix P s).col := by
    rw [he]
    apply hi.map_injOn
    exact fun _ hx _ hy h => linearSeries_ext P (hspan hx) (hspan hy) (fun i => congrFun h i)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero

theorem sectionMatrix_minors (s : Fin (arithRank P) → X → F) :
    minors (fun i => sectionCoordinates P (s i)) ∘ (fun a i => (a,i)) =
      (sectionMatrix P s).det • (chartMinor P)^(arithRank P - 1) := by
  funext a
  have he : Matrix.of (fun i j => sectionCoordinates P (s j) (a,i)) =
      (chartMatrix P a).adjugate * sectionMatrix P s := by
    ext i j
    rw [Matrix.of_apply,sectionCoordinates,sectionMinor_apply,Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_apply,dotProduct,Matrix.mul_apply]
    rfl
  rw [Function.comp_apply,minors,he,Matrix.det_mul,Matrix.det_adjugate,Fintype.card_fin,
    Pi.smul_apply,smul_eq_mul,Pi.pow_apply,mul_comm]
  rfl

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem sectionSlope_sum {s : Fin (arithRank P) → X → F}
    (hs : ∀ j, s j ∈ linearSeries P) (hi : LinearIndependent F s) (hr : 0 < arithRank P) :
    (∑ i, sectionSlope P (s i)) ≤
      grassHeight (Submodule.span F (Set.range P)) + Real.log (arithRank P).factorial := by
  have hn := sectionMatrix_nonzero P hs hi
  have h := (absHeight_select (minors (fun i => sectionCoordinates P (s i)))
    (fun a i => (a,i))).trans (minors_height_le _
      (fun j => sectionCoordinates_nonzero P (hs j) (hi.ne_zero j)))
  rw [sectionMatrix_minors,absHeight_smul _ hn,absHeight_pow,Nat.cast_sub hr,Nat.cast_one,
    Fintype.card_fin] at h
  simp only [sectionSlope,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have he : grassHeight (Submodule.span F (Set.range P)) = absHeight (chartMinor P) := by
    rw [chartMinor_eq,grassHeight_eq _ (sectionBasis P)]
    rfl
  rw [he]
  linarith

theorem approximate_maxima {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : m ≤ arithRank P) :
    ∃ s : Fin m → X → F, LinearIndependent F s ∧
      ∀ i, s i ∈ linearSeries P ∧ seriesMaximum P i.val - ε ≤ sectionSlope P (s i) := by
  induction m with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨s,hi,hs⟩ := ih (by omega)
    let W := Submodule.span F (Set.range s)
    have : Module.Finite F W := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
    have he : finrank F W = m := (finrank_eq_card_basis (Basis.span hi)).trans (Fintype.card_fin m)
    have h : ∃ t ∈ linearSeries P, t ∉ W ∧ seriesMaximum P m - ε ≤ sectionSlope P t := by
      by_contra! hn
      have hle : smallSeries P (seriesMaximum P m - ε) ≤ W := by
        apply Submodule.span_le.mpr
        intro t ht
        exact Classical.byContradiction fun h' => (hn t ht.1 h').not_ge ht.2.2
      have h' := seriesMaximum_lt_rank P (sub_lt_self _ hε) hm
      have h'' := Submodule.finrank_mono hle
      omega
    obtain ⟨t,ht,hn,hmax⟩ := h
    refine ⟨Fin.snoc s t,hi.finSnoc hn,fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨ht,hmax⟩
    | cast i => rw [Fin.snoc_castSucc]; exact hs i


theorem seriesDegree_grass (hr : 0 < arithRank P) :
    seriesDegree P ≤ grassHeight (Submodule.span F (Set.range P)) +
      Real.log (arithRank P).factorial := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hr' : 0 < (arithRank P:ℝ) := by positivity
  obtain ⟨s,hi,hs⟩ := approximate_maxima P (div_pos hε hr') (le_refl (arithRank P))
  have h := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hs i).2).trans
    (sectionSlope_sum P (fun i => (hs i).1) hi hr)
  rw [Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hr'.ne'] at h
  exact sub_le_iff_le_add.mp h

end
end Bogomolov
