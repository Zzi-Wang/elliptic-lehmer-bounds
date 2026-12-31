import Bogomolov.ArithCutDivision
import Bogomolov.ArithFlagDegree

/-! Exact restriction for every mixed coefficient of a regular
projective map along an arbitrary saturated hypersurface flag. -/
namespace Bogomolov
open Filter MvPolynomial Set
noncomputable section

theorem arith_bi_lead_cut {H G : Grid → ℤ} {r d i j : ℕ}
    (h : GridOrder H (r+2)) (g : GridOrder G (r+1)) (he : i+j = r)
    (hc : ∀ᶠ k in atTop, H (k+(0,d)) = H k + G (k+(0,d))) :
    mixedLead G i j = d * mixedLead H i (j+1) := by
  have h₀ : rankRemainder H G d =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hc] with k hk
    rw [rankRemainder,Pi.sub_apply,Pi.sub_apply,hk,add_sub_cancel_left,sub_self]
  obtain ⟨k,h₁,h₂⟩ := ((mixedDiff_congr h₀ i j).and (rankRemainder_top h g d he)).exists
  rw [h₂,mixedDiff,gridDiff_zero,gridDiff_zero] at h₁
  exact (sub_eq_zero.mp h₁).symm

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J] [IsAlgClosed F]
    {P : Y → I → F} {Q : Y → J → F} {e d i r k m : ℕ} {S T : Set Y} {f : MvPolynomial J F}

theorem arith_cut_birank (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hi : @IsIrreducible Y (zariski Q) S) (ht : T ⊆ S) (hf : f.IsHomogeneous d)
    {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T)) :
    ∀ᶠ z in atTop, biRank (arith_slice P S) (arith_slice Q S) (z+(0,d)) =
      biRank (arith_slice P S) (arith_slice Q S) z +
      biRank (arith_slice P T) (arith_slice Q T) (z+(0,d)) := by
  let p := arith_slice P S
  let q := arith_slice Q S
  let u := fun x : S => x.val
  let s := fun y : S => eval (Q y) f
  have h₀ : f ∈ locusIdeal Q T := hs.1 ((le_sup_right :
    Ideal.span {f} ≤ locusIdeal Q S ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _)))
  have h₁ : s ∈ biSeries p q (0,d) := by
    rw [biSeries,pow_zero,one_mul]
    exact series_of_homogeneous hf
  have h₂ : s ≠ 0 := Function.ne_iff.mpr ⟨⟨x,hx⟩,he⟩
  have h₃ : s ∘ cutInclusion ht = 0 := funext fun y => locus_eval Q h₀ y.prop
  obtain ⟨n,R,hR,_,hl⟩ := (h.successor hq).complement hp
  have hv := series_saturation hc (diagonal_nonzero hp hR) (Nat.succ_pos _) hl
  have hl' : linearSeries p * linearSeries (R ∘ u) ≤ (linearSeries q)^(e+1) := by
    rw [← linearSeries_diagonal,
      show diagonalSeries p (R ∘ u) = diagonalSeries P R ∘ u from rfl,
      show q = Q ∘ u from rfl,series_pull,series_pull,← Submodule.map_pow]
    exact Submodule.map_mono hl
  have hv' : SeriesSaturated (linearSeries q) (linearSeries p * linearSeries (R ∘ u)) (e+1) := by
    rw [← linearSeries_diagonal]
    exact hv.pull u
  have hr : @IsIrreducible S (zariski (diagonalSeries p q)) univ :=
    ((h.pull u).diagonal (RegularSeries.refl _)).irreducible (arith_restrict_integral hi)
  have ep : p ∘ cutInclusion ht = arith_slice P T := rfl
  have eq : q ∘ cutInclusion ht = arith_slice Q T := rfl
  rw [← ep,← eq]
  change ∀ᶠ z in atTop, biRank p q (z+(0,d)) = biRank p q z +
    biRank (p ∘ cutInclusion ht) (q ∘ cutInclusion ht) (z+(0,d))
  have ha : ∀ᶠ n in atTop, ∀ z ∈ (linearSeries q)^(n+d),
      z ∘ cutInclusion ht = 0 → ∃ a ∈ (linearSeries q)^n, z = a*s :=
    graded_cut_division hi ht hf hx he hs
  apply bi_cut_rank (P := p) (Q := q) (fun _ => hp _) (fun _ => hq _) hr h₁ h₂ h₃
  intro z _ hz h₄
  exact biSeries_clear _ hl' hv' ha z hz h₄

theorem arith_cut_mixed (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hi : @IsIrreducible Y (zariski Q) S) (hj : @IsIrreducible Y (zariski Q) T)
    (ht : T ⊆ S) (hr : dimension Q S = r+1) (hi' : i ≤ r) (hd : 0 < d)
    (hf : f.IsHomogeneous d) {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T)) :
    projectiveMixed (arith_slice P T) (arith_slice Q T) i =
      d * projectiveMixed (arith_slice P S) (arith_slice Q S) i := by
  have hr' := (arith_hypersurface_degree hq hi hr hd hf hx he hs).1
  have aux (S : Set Y) (hi : @IsIrreducible Y (zariski Q) S) :
      dimension (diagonalSeries (arith_slice P S) (arith_slice Q S)) univ = dimension Q S ∧
      GridOrder (biRank (arith_slice P S) (arith_slice Q S)) (dimension Q S+1) := by
    have hu : RegularSeries (arith_slice Q S) (arith_slice P S) e := h.pull _
    have h₁ (x) : arith_slice P S x ≠ 0 := hp _
    have h₂ (x) : arith_slice Q S x ≠ 0 := hq _
    have he := (hu.diagonal_dimension h₂ h₁ (arith_restrict_integral hi)).trans (slice_dimension Q S)
    have h₃ := biRank_order h₁ h₂
      ((hu.diagonal (RegularSeries.refl _)).irreducible (arith_restrict_integral hi))
    exact ⟨he,by rwa [he] at h₃⟩
  obtain ⟨hs₀,h₁⟩ := aux S hi
  obtain ⟨ht₀,h₂⟩ := aux T hj
  rw [hr] at h₁
  rw [hr'] at h₂
  rw [projectiveMixed,projectiveMixed,hs₀,ht₀,hr,hr',show r+1-i = r-i+1 by omega]
  exact arith_bi_lead_cut h₁ h₂ (by omega) (arith_cut_birank h hp hq hc hi ht hf hx he hs)

theorem ProjectiveFlag.mixed_degree (hl : ProjectiveFlag Q S T k m)
    (h : RegularSeries Q P e) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hc : projectivelyClosed Q) (hr : dimension Q S = r+k) (hi' : i ≤ r) :
    projectiveMixed (arith_slice P T) (arith_slice Q T) i =
      m * projectiveMixed (arith_slice P S) (arith_slice Q S) i := by
  induction hl with
  | nil _ => simp
  | @cut S U T k m d f x hi ht hd hf hx he hs tail ih =>
    have hh : dimension Q S = (r+k)+1 := hr
    have hu := (arith_hypersurface_degree hq hi hh hd hf hx he hs).1
    rw [ih hu,arith_cut_mixed h hp hq hc hi tail.start_integral ht hh
      (hi'.trans (Nat.le_add_right _ _)) hd hf hx he hs,Nat.cast_mul,mul_assoc]

end
end Bogomolov
