import Bogomolov.ArithSparseProjection
import Bogomolov.ArithPencilRank
import Bogomolov.ArithCut
import Bogomolov.ArithGraphLimit

/-! The determinant cost of a hypersurface cut. The coefficient
height and number of monomials enter once per row of the image. -/
namespace Bogomolov
open Filter MvPolynomial Module Set
noncomputable section

variable {A I J K F : Type*} [Field F] [Fintype I] [Fintype K]

theorem sparseProjection_exact {V : Submodule F (I → F)} {W : Submodule F (J → F)}
    {U : Submodule F (I → F)} {f : (I → F) →ₗ[F] (J → F)}
    (hu : U ≤ V) (hk : U ≤ LinearMap.ker f) (he : V.map f = W)
    (hr : finrank F V = finrank F W + finrank F U) :
    V ⊓ LinearMap.ker f = U := by
  have h := arith_map_rank f V
  rw [he,hr] at h
  exact (Submodule.eq_of_le_of_finrank_eq (le_inf hu hk) (Nat.add_left_cancel h).symm).symm

variable {P : A → I → F} {S T : Set A} {d : ℕ} {f : MvPolynomial I F}
    {a : K → F} {m : K → Fin d → I}

def sliceProjection (a : K → F) (m : K → Fin d → I) (n : ℕ) :=
  sparseProjection a (fun j : Fin n → I => fun t => Fin.append j (m t))

omit [Fintype I] in
theorem sliceProjection_apply (h : ∀ x ∈ S, eval (P x) f = ∑ t, a t * veronese d (P x) (m t))
    {x : A} (hx : x ∈ S) (n : ℕ) :
    sliceProjection a m n (veronese (n+d) (P x)) = eval (P x) f • veronese n (P x) := by
  funext j
  rw [sliceProjection,sparseProjection_apply,h x hx,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hv := seriesPower_prod P n d x j (m t)
  unfold seriesPower at hv
  rw [← hv]
  ring

theorem sliceProjection_image (hi : @IsIrreducible A (zariski P) S)
    (hf : f.IsHomogeneous d) {x : A} (hx : x ∈ S) (he : eval (P x) f ≠ 0)
    (h : ∀ x ∈ S, eval (P x) f = ∑ t, a t * veronese d (P x) (m t)) (n : ℕ) :
    (evaluationSpace (fun y : S => P y) (n+d)).map (sliceProjection a m n) =
      evaluationSpace (fun y : S => P y) n := by
  let _ := zariski P
  have := isIrreducible_iff_irreducibleSpace.mp hi
  let U : Set S := {x | eval (P x) f ≠ 0}
  have ho : IsOpen U := (basic_open P hf).preimage continuous_subtypeVal
  have hd := ho.dense ⟨⟨x,hx⟩,he⟩
  have hu : @Continuous S A _ (zariski P) Subtype.val := continuous_subtypeVal
  rw [evaluationSpace,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    rw [Function.comp_apply,sliceProjection_apply h y.prop]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self y))
  · have hv : evaluationSpace (fun y : U => P y.val) n =
        evaluationSpace (fun y : S => P y) n := span_dense_evaluations hu n hd
    rw [← hv,evaluationSpace,Submodule.span_le]
    rintro _ ⟨y,rfl⟩
    apply (Submodule.smul_mem_iff _ (show eval (P y.val) f ≠ 0 from y.prop)).mp
    rw [← sliceProjection_apply h y.val.prop]
    exact Submodule.subset_span (mem_range_self y.val)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem arith_cut_hilbert (hi : @IsIrreducible A (zariski P) S)
    (hf : f.IsHomogeneous d) {x : A} (hx : x ∈ S) (he : eval (P x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T)) :
    ∀ᶠ n in atTop, hilbert (locusIdeal P S) (n+d) =
      hilbert (locusIdeal P S) n + hilbert (locusIdeal P T) (n+d) := by
  have hh : (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule I F) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
  have hn : f ≠ 0 := by rintro rfl;exact he (map_zero _)
  have hl := hs.pieces ((locus_homogeneous P S).sup hh) (locus_homogeneous P T)
  filter_upwards [(tendsto_add_atTop_nat d).eventually hl] with n h'
  have e := hilbert_cut (locus_homogeneous P S) hf hn n
  rw [locus_colon P hi hf hx he] at e
  apply e.trans
  unfold hilbert
  rw [h']

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

def pieceHeight (P : A → I → F) (S : Set A) (n : ℕ) :=
  grassHeight (evaluationSpace (fun y : S => P y) n)

theorem arith_cut_grass (hi : @IsIrreducible A (zariski P) S) (ht : T ⊆ S)
    (hf : f.IsHomogeneous d) {x : A} (hx : x ∈ S) (he : eval (P x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T))
    (h : ∀ x ∈ S, eval (P x) f = ∑ t, a t * veronese d (P x) (m t)) :
    ∀ᶠ n in atTop, pieceHeight P T (n+d) + pieceHeight P S n ≤ pieceHeight P S (n+d) +
      (hilbert (locusIdeal P S) n:ℝ) * (absHeight a + Real.log (Fintype.card K)) := by
  have ha : a ≠ 0 := by
    intro hz
    exact he (by simp [h x hx,hz])
  have h₀ : f ∈ locusIdeal P T := hs.1 ((le_sup_right :
    Ideal.span {f} ≤ locusIdeal P S ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _)))
  filter_upwards [arith_cut_hilbert hi hf hx he hs] with n hr
  let V := evaluationSpace (fun y : S => P y) (n+d)
  let U := evaluationSpace (fun y : T => P y) (n+d)
  let W := evaluationSpace (fun y : S => P y) n
  have h₁ : U ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.val,ht y.prop⟩,rfl⟩
  have h₂ : U ≤ LinearMap.ker (sliceProjection a m n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change sliceProjection a m n (veronese (n+d) (P y.val)) = 0
    rw [sliceProjection_apply h (ht y.prop),locus_eval P h₀ y.prop,zero_smul]
  have h₃ : V.map (sliceProjection a m n) = W := sliceProjection_image hi hf hx he h n
  simp only [hilbert_rank] at hr
  have h₄ : finrank F V = finrank F W + finrank F U := by exact_mod_cast hr
  have h₅ := sparseProjection_height ha (fun j : Fin n → I => fun t => Fin.append j (m t)) V
  unfold sliceProjection at h₂ h₃
  dsimp only at h₅
  rw [sparseProjection_exact h₁ h₂ h₃ h₄,h₃] at h₅
  rw [hilbert_rank,Int.cast_natCast]
  exact h₅

end
end Bogomolov
