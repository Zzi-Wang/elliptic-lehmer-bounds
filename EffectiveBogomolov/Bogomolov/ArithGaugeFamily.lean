import Bogomolov.ArithGaugeFloor
import Bogomolov.ArithFamilyIndex

/-! Arithmetic index for opposite archimedean twists, with the
relative-degree defect and the baseline errors retained. -/
namespace Bogomolov
open Set Filter Topology
open scoped Pointwise
noncomputable section

variable {Y X I J K F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Fintype I] [Fintype J] [Field K] [NumberField K]
    {P : X → I → F} {Q : X → J → F} {σ : K →+* F}
    {C : ∀ n, SeriesChart (seriesPower P n) σ}
    {D : ∀ n, SeriesChart (seriesPower Q n) σ}
    {G : ∀ n, ConjugateGauge K (Fin (powerRank P n))}
    {H : ∀ n, ConjugateGauge K (Fin (powerRank Q n))}
    {a b L M δ : ℝ}

theorem gauge_curve_index (hf : GaugeFloor C G (L-a*projectiveDegree P univ))
    (hg : GaugeFloor D H (M-b*projectiveDegree Q univ))
    (h : ∀ᶠ n in atTop, GaugeProduct (C n) (D n) (G n) (H n) δ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hP : dimension P univ = 1) (hQ : dimension Q univ = 1)
    (hd : dimension (diagonalSeries P Q) univ = 1) :
    2*projectiveVolume P + 2*projectiveVolume Q - projectiveVolume (diagonalSeries P Q) +
      4*(L+M) ≤ 2*((projectiveDegree P univ:ℝ)+projectiveDegree Q univ)*(δ+a+b) +
        2*((projectiveDegree P univ:ℝ)-projectiveDegree Q univ) *
          (projectiveMean P - projectiveMean Q +
            L/projectiveDegree P univ - M/projectiveDegree Q univ) := by
  have h₀ := hf.index hg h hp hq hi hP hQ hd
  have h₁ : (projectiveDegree P univ:ℝ) ≠ 0 := by
    exact_mod_cast (projectiveDegree_pos P hp hi.1).ne'
  have h₂ : (projectiveDegree Q univ:ℝ) ≠ 0 := by
    exact_mod_cast (projectiveDegree_pos Q hq hi.1).ne'
  rw [sub_div,sub_div,mul_div_cancel_right₀ _ h₁,mul_div_cancel_right₀ _ h₂] at h₀
  linarith only [h₀]

theorem sectionFamily_mean (hp : ∀ x, P x ≠ 0) {T : Set X}
    (hi : @IsIrreducible X (zariski P) T) :
    (sectionFamily P hp).mean T = projectiveMean (arith_slice P T) := by
  have h₀ : @IsIrreducible X (zariski (sectionFamily P hp).coords) T := by
    rw [sectionSet_topology (show sectionSet (sectionFamily P hp).coords = sectionSet P from
      (sectionFamily P hp).sectionSet_coords)]
    exact hi
  have he := sectionFamily_volume hp hi
  have hd : dimension (sectionFamily P hp).coords T = dimension P T :=
    sectionSet_dimension (sectionFamily P hp).sectionSet_coords T
  have hD : projectiveDegree (sectionFamily P hp).coords T = projectiveDegree P T :=
    sectionFamily_degree hp T
  rw [SectionFamily.volume,locusVolume_formula _ h₀,locusVolume_formula hp hi,hd,hD] at he
  · have h₁ := projectiveDegree_pos P hp hi.1
    exact mul_left_cancel₀ (by positivity) he
  · exact (sectionFamily P hp).nonzero

variable {P' : Y → I → F} {Q' : Y → J → F} {S : Set Y}
    {A B : SectionFamily Y F}
    {C' : ∀ n, SeriesChart (seriesPower (arith_slice P' S) n) σ}
    {D' : ∀ n, SeriesChart (seriesPower (arith_slice Q' S) n) σ}
    {G' : ∀ n, ConjugateGauge K (Fin (powerRank (arith_slice P' S) n))}
    {H' : ∀ n, ConjugateGauge K (Fin (powerRank (arith_slice Q' S) n))}

theorem gauge_family_index (hp : ∀ x, P' x ≠ 0) (hq : ∀ x, Q' x ≠ 0)
    (ha : sectionFamily P' hp = A) (hb : sectionFamily Q' hq = B)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P' Q')) S)
    (hP : dimension P' S = 1) (hQ : dimension Q' S = 1)
    (hd : dimension (diagonalSeries P' Q') S = 1)
    (hf : GaugeFloor C' G' (L-a*A.degree S)) (hg : GaugeFloor D' H' (M-b*B.degree S))
    (h : ∀ᶠ n in atTop, GaugeProduct (C' n) (D' n) (G' n) (H' n) δ) :
    A.indexValue B S + 4*(L+M) ≤ 2*((A.degree S:ℝ)+B.degree S)*(δ+a+b) +
      2*((A.degree S:ℝ)-B.degree S) *
        (A.mean S - B.mean S + L/A.degree S - M/B.degree S) := by
  subst A B
  have hi₁ : @IsIrreducible Y (zariski P') S :=
    ⟨hi.1,fun s t hs ht => hi.2 s t (continuous_def.mp (diagonalSeries_left hq) s hs)
      (continuous_def.mp (diagonalSeries_left hq) t ht)⟩
  have hi₂ : @IsIrreducible Y (zariski Q') S :=
    ⟨hi.1,fun s t hs ht => hi.2 s t (continuous_def.mp (diagonalSeries_right hp) s hs)
      (continuous_def.mp (diagonalSeries_right hp) t ht)⟩
  have hj := arith_restrict_integral hi
  have he : (fun x : S => diagonalSeries P' Q' x) =
      diagonalSeries (arith_slice P' S) (arith_slice Q' S) := rfl
  rw [he] at hj
  have hd' := (slice_dimension (diagonalSeries P' Q') S).trans hd
  have he' : arith_slice (diagonalSeries P' Q') S =
      diagonalSeries (arith_slice P' S) (arith_slice Q' S) := rfl
  rw [he'] at hd'
  rw [sectionFamily_degree,← slice_degree] at hf hg
  have h₀ := gauge_curve_index hf hg h (fun _ => hp _) (fun _ => hq _) hj
    ((slice_dimension P' S).trans hP) ((slice_dimension Q' S).trans hQ) hd'
  rw [SectionFamily.indexValue,sectionFamily_volume hp hi₁,sectionFamily_volume hq hi₂,
    ← sectionFamily_diagonal hp hq,sectionFamily_volume (diagonal_nonzero hp hq) hi,
    sectionFamily_degree,sectionFamily_degree,← slice_degree P' S,← slice_degree Q' S,
    sectionFamily_mean hp hi₁,sectionFamily_mean hq hi₂]
  rw [← he'] at h₀
  exact h₀

end
end Bogomolov
