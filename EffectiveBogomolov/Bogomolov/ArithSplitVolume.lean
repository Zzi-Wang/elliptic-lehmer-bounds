import Bogomolov.ArithSurfaceCost
import Bogomolov.ArithExternalMean

/-! Exact determinant volumes of external squares of one-dimensional
loci. All systems are arbitrary regular projective presentations. -/
namespace Bogomolov
open Set Filter Topology
open scoped Pointwise
noncomputable section

variable {Y I F : Type*} [Field F] [Fintype I] {P : Y → I → F}
    {W : SectionFamily Y F} {T : Set Y}

theorem SectionFamily.split_curve_degree (ht : T.Nonempty)
    (hd : dimension W.coords T = 1) :
    dimension W.split.coords (T ×ˢ T) = 2 ∧
      W.split.degree (T ×ˢ T) = 2 * W.degree T ^ 2 := by
  obtain ⟨h₀,h₁⟩ := projective_outer W.nonzero W.nonzero ht ht
  have he : sectionSet W.split.coords = sectionSet (outerFamily W.coords W.coords) :=
    W.split_sections
  rw [degree,degree,sectionSet_degree he,sectionSet_dimension he,h₀,h₁,hd]
  norm_num [Nat.choose]
  ring

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem arith_outer_locus_mean (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) T) :
    projectiveMean (arith_slice (outerFamily P P) (T ×ˢ T)) =
      2*projectiveMean (arith_slice P T) := by
  let q := arith_slice P T
  have hq : ∀ x, q x ≠ 0 := fun _ => hp _
  have ht : @IsIrreducible T (zariski q) univ := arith_restrict_integral hi
  have h₀ : arith_slice (outerFamily P P) (T ×ˢ T) =
      outerFamily q q ∘ Equiv.Set.prod T T := rfl
  have he : projectiveMean (outerFamily q q ∘ Equiv.Set.prod T T) =
      projectiveMean (outerFamily q q) := by
    unfold projectiveMean
    rw [show hilbertMean (outerFamily q q ∘ Equiv.Set.prod T T) =
      hilbertMean (outerFamily q q) from
      funext (hilbertMean_surjective (outerFamily q q) (Equiv.Set.prod T T).surjective)]
  rw [h₀,he,projectiveMean_outer hq hq ht ht,two_mul]

theorem arith_outer_locus_volume (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) T)
    (hj : @IsIrreducible (Y × Y) (zariski (outerFamily P P)) (T ×ˢ T))
    (hd : dimension P T = 1) :
    locusVolume (outerFamily P P) (T ×ˢ T) =
      6 * projectiveDegree P T * locusVolume P T := by
  obtain ⟨h₀,h₁⟩ := projective_outer hp hp hi.1 hi.1
  have h₂ : ∀ x, outerFamily P P x ≠ 0 := fun _ => outerVector_ne (hp _) (hp _)
  have hm : projectiveMean (fun x : T ×ˢ T => outerFamily P P x) =
      2*projectiveMean (fun x : T => P x) := arith_outer_locus_mean hp hi
  rw [locusVolume_formula h₂ hj,locusVolume_formula hp hi,h₀,h₁,hd,hm]
  norm_num [Nat.choose]
  ring

theorem SectionFamily.split_curve_volume (hi : @IsIrreducible Y (zariski W.coords) T)
    (hj : @IsIrreducible (Y × Y) (zariski W.split.coords) (T ×ˢ T))
    (hd : dimension W.coords T = 1) :
    W.split.volume (T ×ˢ T) = 6 * W.degree T * W.volume T := by
  have he : sectionSet W.split.coords = sectionSet (outerFamily W.coords W.coords) :=
    W.split_sections
  have hj' := hj
  rw [sectionSet_topology he] at hj'
  rw [volume,sectionSet_volume he W.split.nonzero hj]
  exact arith_outer_locus_volume W.nonzero hi hj' hd

end
end Bogomolov
