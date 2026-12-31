import Bogomolov.AdditionGeometry
import Bogomolov.Statement

/-! Transversality gives a dominant finite sum-of-differences map.
No assertion that addition is continuous for the product topology is used. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section
variable {A I F : Type*} [Field F] [AddCommGroup A] {P : A → I → F} {S : Set A}

def sums (S : Set A) : ℕ → Set A
  | 0 => {0}
  | n+1 => sums S n + (S - S)

theorem diff_zero_mem (hs : S.Nonempty) : 0 ∈ S-S := by
  obtain ⟨x,hx⟩ := hs
  exact Set.mem_sub.mpr ⟨x,hx,x,hx,sub_self _⟩

theorem sums_increasing (hs : S.Nonempty) (n : ℕ) : sums S n ⊆ sums S (n+1) :=
  Set.subset_add_left _ (diff_zero_mem hs)

theorem sums_zero_mem (hs : S.Nonempty) (n : ℕ) : 0 ∈ sums S n := by
  induction n with
  | zero => exact Set.mem_singleton _
  | succ n ih => exact sums_increasing hs n ih

theorem sums_irreducible (H : KummerPresentation P)
    (hs : @IsIrreducible A (zariski P) S) (n : ℕ) :
    @IsIrreducible A (zariski P) (sums S n) := by
  let _ := zariski P
  induction n with
  | zero => exact isIrreducible_singleton
  | succ n ih => exact H.irreducible_add ih (H.irreducible_diff hs)

theorem sums_stable (H : KummerPresentation P) (hs : S.Nonempty)
    (ht : transverse P S) (n : ℕ)
    (h : @closure A (zariski P) (sums S (n+1)) ⊆ @closure A (zariski P) (sums S n)) :
    @Dense A (zariski P) (sums S n) := by
  let _ := zariski P
  let C := closure (sums S n)
  let stable (a : A) := ∀ x ∈ C, x + a ∈ C
  have base (a : A) (ha : a ∈ S-S) : stable a := by
    intro x hx
    apply h
    have hsub : (fun x => x+a) '' sums S n ⊆ sums S (n+1) := by
      rintro _ ⟨b,hb,rfl⟩
      exact Set.mem_add.mpr ⟨b,hb,a,ha,rfl⟩
    exact closure_mono hsub (image_closure_subset_closure_image (H.translate a) ⟨x,hx,rfl⟩)
  have add (a b : A) (ha : stable a) (hb : stable b) : stable (a+b) := by
    intro x hx
    rw [← add_assoc]
    exact hb _ (ha _ hx)
  have both (a : A) (ha : a ∈ AddSubgroup.closure (S-S)) : stable a ∧ stable (-a) := by
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      refine ⟨base x hx,base (-x) ?_⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_sub.mp hx
      exact Set.mem_sub.mpr ⟨v,hv,u,hu,(neg_sub u v).symm⟩
    | zero => simp [stable]
    | add x y _ _ hx hy =>
      rw [neg_add]
      exact ⟨add _ _ hx.1 hy.1, add _ _ hx.2 hy.2⟩
    | neg x _ hx => rw [neg_neg]; exact hx.symm
  have sub : (AddSubgroup.closure (S-S) : Set A) ⊆ C := by
    intro x hx
    simpa using (both x hx).1 0 (subset_closure (sums_zero_mem hs n))
  exact fun x => closure_minimal sub isClosed_closure (ht x)

variable [Fintype I]

theorem sums_dense (H : PolarizedModel P) (hs : IntegralProper P S) (ht : transverse P S) :
    @Dense A (zariski P) (sums S (ambientDim P)) := by
  let _ := zariski P
  have hstep (n : ℕ) (h : ¬ Dense (sums S n)) :
      dimension P (closure (sums S n)) < dimension P (closure (sums S (n+1))) := by
    have hir := sums_irreducible H.toKummerPresentation hs.integral
    exact dimension_strict P H.nonzero (hir n).closure.1 isClosed_closure (hir _).closure
      ⟨closure_mono (sums_increasing hs.integral.1 n),
        fun he => h (sums_stable H.toKummerPresentation hs.integral.1 ht n he)⟩
  have lower (n : ℕ) (h : ¬ Dense (sums S n)) : n ≤ dimension P (closure (sums S n)) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hp : ¬ Dense (sums S n) := fun hn => h (hn.mono (sums_increasing hs.integral.1 n))
      exact Nat.succ_le_of_lt ((ih hp).trans_lt (hstep n hp))
  by_contra h
  have lt := dimension_strict P H.nonzero
    (sums_irreducible H.toKummerPresentation hs.integral (ambientDim P)).closure.1
    isClosed_closure H.integral (Set.ssubset_univ_iff.mpr (mt dense_iff_closure_eq.mpr h))
  exact (lower _ h).not_gt lt

theorem sums_representation (S : Set A) (n : ℕ) :
    sums S n = range (fun z : Fin n → S × S => ∑ i, ((z i).1.val - (z i).2.val)) := by
  induction n with
  | zero => simp [sums,Set.range_const]
  | succ n ih =>
    rw [sums,ih]
    ext x
    constructor
    · rintro ⟨_,⟨z,rfl⟩,_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      refine ⟨Fin.cons (⟨a,ha⟩,⟨b,hb⟩) z,?_⟩
      dsimp only
      rw [Fin.sum_univ_succ]
      simp [add_comm]
    · rintro ⟨z,rfl⟩
      dsimp only
      rw [Fin.sum_univ_succ,add_comm ((z 0).1.val - (z 0).2.val)]
      exact Set.mem_add.mpr ⟨_,⟨fun i : Fin n => z i.succ,rfl⟩,_,Set.mem_sub.mpr
        ⟨_,(z 0).1.prop,_,(z 0).2.prop,rfl⟩,rfl⟩
end
end Bogomolov
