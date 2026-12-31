import Bogomolov.Veronese

/-! Continuity in the Zariski topology uses the Segre embedding.
Separate continuity then gives irreducibility of sums and differences. -/
namespace Bogomolov
open MvPolynomial Set
open scoped Pointwise
noncomputable section
variable {I J A B F : Type*} [Field F] {P : A → I → F} {Q : B → J → F}

theorem chart_continuous {u : A → B}
    (h : ∀ x, ∃ (m : ℕ) (p : J → MvPolynomial I F) (c : A → F),
      (∀ j, (p j).IsHomogeneous m) ∧ c x ≠ 0 ∧
      ∀ y, (fun j => eval (P y) (p j)) = c y • Q (u y)) :
    @Continuous A B (zariski P) (zariski Q) u := by
  rw [continuous_def]
  intro S hS x hx
  obtain ⟨d,f,hf,hx',h'⟩ := hS (u x) hx
  obtain ⟨m,p,c,hm,hc,he⟩ := h x
  have he' (y : A) : eval (P y) (aeval p f) = c y ^ d * eval (Q (u y)) f := by
    rw [eval_substitute,he,hf.eval_smul]
  refine ⟨m*d,aeval p f,hf.aeval p hm,?_,fun y hy => h' _ ?_⟩
  · rw [he']
    exact mul_ne_zero (pow_ne_zero _ hc) hx'
  · rw [he'] at hy
    exact right_ne_zero_of_mul hy

def segreSquare (P : A → I → F) (x : A × A) := segre P x.1 x.2

theorem segre_fst (hn : ∀ x, P x ≠ 0) :
    @Continuous (A × A) A (zariski (segreSquare P)) (zariski P) Prod.fst := by
  apply chart_continuous
  intro x
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn x.2)
  refine ⟨1,fun i => X (i,j),fun y => P y.2 j,fun _ => isHomogeneous_X F _,hj,fun y => ?_⟩
  funext i
  simp [segreSquare,segre,mul_comm]

theorem segre_snd (hn : ∀ x, P x ≠ 0) :
    @Continuous (A × A) A (zariski (segreSquare P)) (zariski P) Prod.snd := by
  apply chart_continuous
  intro x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x.1)
  refine ⟨1,fun j => X (i,j),fun y => P y.1 i,fun _ => isHomogeneous_X F _,hi,fun y => ?_⟩
  funext j
  simp [segreSquare,segre]

theorem segre_slice_first (P : A → I → F) (x : A) :
    @Continuous A (A × A) (zariski P) (zariski (segreSquare P)) (fun y => (x,y)) := by
  apply regular_continuous (fun k => C (P x k.1) * X k.2) (fun _ => isHomogeneous_C_mul_X ..)
  intro y
  exact ⟨1,one_ne_zero,by ext; simp [segreSquare,segre]⟩

theorem segre_slice_second (P : A → I → F) (y : A) :
    @Continuous A (A × A) (zariski P) (zariski (segreSquare P)) (fun x => (x,y)) := by
  apply regular_continuous (fun k => C (P y k.2) * X k.1) (fun _ => isHomogeneous_C_mul_X ..)
  intro x
  exact ⟨1,one_ne_zero,by ext; simp [segreSquare,segre,mul_comm]⟩

theorem irreducible_image₂ [TopologicalSpace A] [TopologicalSpace B] {N : Type*}
    [TopologicalSpace N] (f : A → B → N)
    (h1 : ∀ a, Continuous (f a)) (h2 : ∀ b, Continuous (fun a => f a b))
    {S : Set A} {T : Set B} (hs : IsIrreducible S) (ht : IsIrreducible T) :
    IsIrreducible (Set.image2 f S T) := by
  refine ⟨hs.1.image2 ht.1,?_⟩
  rintro U V hU hV ⟨_,⟨x,hx,y,hy,rfl⟩,hu⟩ ⟨_,⟨a,ha,b,hb,rfl⟩,hv⟩
  obtain ⟨z,hz,hzu,hzv⟩ := hs.2 _ _ (hU.preimage (h2 y)) (hV.preimage (h2 b))
    ⟨x,hx,hu⟩ ⟨a,ha,hv⟩
  obtain ⟨w,hw,hwu,hwv⟩ := ht.2 _ _ (hU.preimage (h1 z)) (hV.preimage (h1 z))
    ⟨y,hy,hzu⟩ ⟨b,hb,hzv⟩
  exact ⟨_,⟨z,hz,w,hw,rfl⟩,hwu,hwv⟩

variable [AddCommGroup A]

theorem KummerPresentation.sum_diff (H : KummerPresentation P) :
    @Continuous (A × A) (A × A) (zariski (segreSquare P)) (zariski (segreSquare P))
      (fun z => (z.1+z.2,z.1-z.2)) :=
  regular_continuous H.forms H.quadratic (fun z => H.image z.1 z.2)

theorem KummerPresentation.translate (H : KummerPresentation P) (a : A) :
    @Continuous A A (zariski P) (zariski P) (fun x => x+a) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  exact (segre_fst H.nonzero).comp (H.sum_diff.comp (segre_slice_second P a))

theorem KummerPresentation.irreducible_add (H : KummerPresentation P)
    {S T : Set A} (hs : @IsIrreducible A (zariski P) S)
    (ht : @IsIrreducible A (zariski P) T) : @IsIrreducible A (zariski P) (S+T) := by
  let _ := zariski P
  exact irreducible_image₂ (· + ·) (fun a => by simp_rw [add_comm a]; exact H.translate a)
    H.translate hs ht

theorem KummerPresentation.irreducible_diff (H : KummerPresentation P)
    {S : Set A} (hs : @IsIrreducible A (zariski P) S) :
    @IsIrreducible A (zariski P) (S-S) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  exact irreducible_image₂ (· - ·)
    (fun a => (segre_snd H.nonzero).comp (H.sum_diff.comp (segre_slice_first P a)))
    (fun a => (segre_snd H.nonzero).comp (H.sum_diff.comp (segre_slice_second P a))) hs hs

end
end Bogomolov
