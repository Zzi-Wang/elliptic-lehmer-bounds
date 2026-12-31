import Bogomolov.ArithMixedRestriction
import Bogomolov.ArithBiHeightRay

/-! Sparse arithmetic section inequality in all sufficiently large
bidegrees of an arbitrary regular auxiliary system. -/
namespace Bogomolov
open Filter Set Module MvPolynomial
noncomputable section

variable {Y I J K F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]
    {P : Y → I → F} {Q : Y → J → F} {d e : ℕ} {S T : Set Y}
    {a : K → F} {m : K → Fin d → J}

def biSliceMap (I : Type*) (m : K → Fin d → J) (k : Grid) :=
  fun j : (Fin k.1 → I) × (Fin k.2 → J) => fun t => (j.1,Fin.append j.2 (m t))

omit [Fintype I] [Fintype J] in
theorem biSlice_apply (P : Y → I → F) (Q : Y → J → F) (a : K → F) (m : K → Fin d → J)
    (k : Grid) (y : Y) :
    sparseProjection a (biSliceMap I m k) (scaledDiagonal P Q k.1 (k.2+d) y) =
      (∑ t, a t * seriesPower Q d y (m t)) • scaledDiagonal P Q k.1 k.2 y := by
  funext j
  rw [sparseProjection_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  change a t * (seriesPower P k.1 y j.1 * seriesPower Q (k.2+d) y (Fin.append j.2 (m t))) =
    a t * seriesPower Q d y (m t) * (seriesPower P k.1 y j.1 * seriesPower Q k.2 y j.2)
  rw [← seriesPower_prod Q]
  ring

theorem biSlice_image (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {s : Y → F} (hs : s ∈ (linearSeries Q)^d) (hn : s ≠ 0)
    (he : ∀ y, s y = ∑ t, a t * seriesPower Q d y (m t)) (k : Grid) :
    (biEvaluation P Q (k+(0,d))).map (sparseProjection a (biSliceMap I m k)) =
      biEvaluation P Q k := by
  have h₀ : s ∈ biSeries P Q (0,d) := by rw [biSeries,pow_zero,one_mul];exact hs
  have h₁ : sparseProjection a (biSliceMap I m k) ∘ scaledDiagonal P Q (k+(0,d)).1
      (k+(0,d)).2 = fun y => s y • scaledDiagonal P Q k.1 k.2 y :=
    funext fun y => by rw [he];exact biSlice_apply P Q a m k y
  rw [biEvaluation,Submodule.map_span,← Set.range_comp,h₁]
  exact biEvaluation_scale hp hq hi h₀ hn

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

def biPieceHeight (P : Y → I → F) (Q : Y → J → F) (S : Set Y) (k : Grid) :=
  biHeight (arith_slice P S) (arith_slice Q S) k

theorem biSlice_grass (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {s : Y → F} (hs : s ∈ (linearSeries Q)^d) (hn : s ≠ 0)
    (he : ∀ y, s y = ∑ t, a t * seriesPower Q d y (m t))
    {X : Type*} {u : X → Y} (ht : s ∘ u = 0) (k : Grid)
    (hr : biRank P Q (k+(0,d)) = biRank P Q k + biRank (P ∘ u) (Q ∘ u) (k+(0,d))) :
    biHeight (P ∘ u) (Q ∘ u) (k+(0,d)) + biHeight P Q k ≤ biHeight P Q (k+(0,d)) +
      (biRank P Q k:ℝ) * (absHeight a + Real.log (Fintype.card K)) := by
  have ha : a ≠ 0 := by
    intro h
    exact hn (funext fun y => by simp [he y,h])
  let V := biEvaluation P Q (k+(0,d))
  let U := biEvaluation (P ∘ u) (Q ∘ u) (k+(0,d))
  let W := biEvaluation P Q k
  let g := sparseProjection a (biSliceMap I m k)
  have h₁ : U ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨y,rfl⟩
    exact ⟨u y,rfl⟩
  have h₂ : U ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change sparseProjection a (biSliceMap I m k) (scaledDiagonal P Q k.1 (k.2+d) (u y)) = 0
    rw [biSlice_apply,← he,show s (u y) = 0 from congrFun ht y,zero_smul]
  have h₃ : V.map g = W := biSlice_image hp hq hi hs hn he k
  rw [← biEvaluation_rank,← biEvaluation_rank,← biEvaluation_rank] at hr
  have h₄ : finrank F V = finrank F W + finrank F U := by exact_mod_cast hr
  have h₅ := sparseProjection_height ha (biSliceMap I m k) V
  dsimp only at h₅
  unfold g at h₂ h₃
  rw [sparseProjection_exact h₁ h₂ h₃ h₄,h₃] at h₅
  rw [← biEvaluation_rank,Int.cast_natCast]
  exact h₅

variable [IsAlgClosed F] {f : MvPolynomial J F}

theorem arith_cut_bigrass (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hi : @IsIrreducible Y (zariski Q) S) (ht : T ⊆ S) (hf : f.IsHomogeneous d)
    {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T))
    (ha : ∀ y ∈ S, eval (Q y) f = ∑ t, a t * veronese d (Q y) (m t)) :
    ∀ᶠ k in atTop, biPieceHeight P Q T (k+(0,d)) + biPieceHeight P Q S k ≤
      biPieceHeight P Q S (k+(0,d)) + (biRank (arith_slice P S) (arith_slice Q S) k:ℝ) *
        (absHeight a + Real.log (Fintype.card K)) := by
  let p := arith_slice P S
  let q := arith_slice Q S
  let s := fun y : S => eval (Q y) f
  have h₀ : f ∈ locusIdeal Q T := hs.1 ((le_sup_right :
    Ideal.span {f} ≤ locusIdeal Q S ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _)))
  have h₁ : s ∈ (linearSeries q)^d := series_of_homogeneous hf
  have h₂ : s ≠ 0 := Function.ne_iff.mpr ⟨⟨x,hx⟩,he⟩
  have h₃ : s ∘ cutInclusion ht = 0 := funext fun y => locus_eval Q h₀ y.prop
  have hr : @IsIrreducible S (zariski (diagonalSeries p q)) univ :=
    ((h.pull _).diagonal (RegularSeries.refl _)).irreducible (arith_restrict_integral hi)
  have h₄ : ∀ y, s y = ∑ t, a t * seriesPower q d y (m t) := fun y => ha _ y.prop
  filter_upwards [arith_cut_birank h hp hq hc hi ht hf hx he hs] with k hk
  exact biSlice_grass (P := p) (Q := q) (fun _ => hp _) (fun _ => hq _) hr h₁ h₂ h₄ h₃ k hk

end
end Bogomolov
