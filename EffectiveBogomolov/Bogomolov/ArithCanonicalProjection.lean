import Bogomolov.ArithProjectionDegree
import Bogomolov.ArithCanonicalLimit

/-! Projection formula for the canonical Hilbert self-intersection on
the image under any iterated doubling. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {X A I F : Type*} [Field F] [Fintype I]
    {P : A → I → F} {S : Set A}

def arithImageMap (f : X → A) (S : Set X) (x : S) : f '' S :=
  ⟨f x,mem_image_of_mem f x.prop⟩

theorem arithImageMap_onto (f : X → A) (S : Set X) :
    Function.Surjective (arithImageMap f S) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem arith_locus_image (P : A → I → F) (f : X → A) (S : Set X) :
    hilbert (locusIdeal P (f '' S)) =
      hilbert (locusIdeal (fun x : S => P (f x)) univ) := by
  let Q := fun x : f '' S => P x
  have he : (fun x : S => P (f x)) = Q ∘ arithImageMap f S := rfl
  rw [he,← arith_restrict_hilbert]
  funext n
  simp only [← powerRank_hilbert]
  exact congrArg (fun W : Submodule F ((Fin n → I) → F) => (Module.finrank F W:ℤ))
    (evaluation_onto Q (arithImageMap_onto f S) n).symm

variable [AddCommGroup A] [IsAlgClosed F]

def doubledImage (S : Set A) (k : ℕ) := (fun x => (2^k:ℕ) • x) '' S

omit [Fintype I] [IsAlgClosed F] in
theorem KummerPresentation.doubledImage_integral (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    @IsIrreducible A (zariski P) (doubledImage S k) := by
  let _ := zariski P
  exact hi.image _ (H.double_continuous k).continuousOn

theorem KummerPresentation.doubledImage_degree (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    dimension P (doubledImage S k) = dimension P S ∧ ∃ t : ℕ, 0 < t ∧
      (t:ℤ) * projectiveDegree P (doubledImage S k) =
        (4^k:ℤ)^dimension P S * projectiveDegree P S := by
  unfold dimension projectiveDegree doubledImage
  rw [arith_locus_image]
  exact H.doubled_degree hi k

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [IsAlgClosed F] in
theorem doubledImage_projectiveMean (P : A → I → F) (S : Set A) (k n : ℕ) :
    projectiveMean (doubledCoords P (doubledImage S k) n) =
      projectiveMean (doubledCoords P S (n+k)) := by
  let f := fun x : A => (2^k:ℕ) • x
  let Q := doubledCoords P (doubledImage S k) n
  have he : doubledCoords P S (n+k) = Q ∘ arithImageMap f S := by
    funext x
    change P ((2^(n+k):ℕ) • x.val) = P ((2^n:ℕ) • (2^k:ℕ) • x.val)
    rw [pow_add,mul_smul]
  rw [he,projectiveMean,projectiveMean,
    show hilbertMean (Q ∘ arithImageMap f S) = hilbertMean Q from
      funext (hilbertMean_surjective Q (arithImageMap_onto f S))]

theorem KummerPresentation.doubledImage_mean (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    upperHilbertMean P (doubledImage S k) = (4^k:ℝ) * upperHilbertMean P S := by
  apply tendsto_nhds_unique (H.upperHilbert_limit (H.doubledImage_integral hi k))
  apply (((H.upperHilbert_limit hi).comp (tendsto_add_atTop_nat k)).const_mul
    (4^k:ℝ)).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,doubledImage_projectiveMean,pow_add,div_pow,one_pow]
  field_simp

theorem KummerPresentation.doubledImage_intersection (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    ∃ t : ℕ, 0 < t ∧ (t:ℤ) * projectiveDegree P (doubledImage S k) =
      (4^k:ℤ)^dimension P S * projectiveDegree P S ∧
      t * upperHilbertIntersection P (doubledImage S k) =
        (4^k:ℝ)^(dimension P S+1) * upperHilbertIntersection P S := by
  obtain ⟨hd,t,ht,h⟩ := H.doubledImage_degree hi k
  refine ⟨t,ht,h,?_⟩
  have he := congrArg Int.cast (β := ℝ) h
  unfold upperHilbertIntersection
  rw [hd,H.doubledImage_mean hi k,pow_succ]
  push_cast at he
  linear_combination (((dimension P S:ℝ)+1) * 4^k * upperHilbertMean P S) * he

end
end Bogomolov
