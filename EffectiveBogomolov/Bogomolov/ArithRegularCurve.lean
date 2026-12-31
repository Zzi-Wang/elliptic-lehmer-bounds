import Bogomolov.ArithRegularSeries
import Bogomolov.ArithBiMixed
import Bogomolov.ArithFlag
import Bogomolov.ArithRestriction

/-! Restricting two regular presentations along an integral
hypersurface flag. Nonconstancy is witnessed by two image points. -/
namespace Bogomolov
open Module Set MvPolynomial
noncomputable section

variable {X Y I J Z F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}
    {R : Y → Z → F} {d e : ℕ}

def arith_pull (u : X → Y) : (Y → F) →ₐ[F] X → F where
  toFun s := s ∘ u
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem series_pull (P : Y → I → F) (u : X → Y) :
    linearSeries (P ∘ u) = (linearSeries P).map (arith_pull u).toLinearMap := by
  rw [linearSeries,linearSeries,Submodule.map_span,← Set.range_comp]
  rfl

theorem RegularSeries.pull (h : RegularSeries R P d) (u : X → Y) :
    RegularSeries (R ∘ u) (P ∘ u) d := by
  intro x
  obtain ⟨c,hc,he⟩ := h (u x)
  refine ⟨c ∘ u,hc,fun i => ?_⟩
  rw [series_pull,← Submodule.map_pow]
  exact ⟨_,he i,rfl⟩

def NonconstantSeries (P : Y → I → F) :=
  ∃ x y i j, P x i * P y j ≠ P x j * P y i

variable [Fintype I] [Fintype J] [Fintype Z]

theorem NonconstantSeries.dimension_pos (h : NonconstantSeries P)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski P) univ) :
    0 < dimension P univ := by
  let _ := zariski P
  obtain ⟨x,y,i,j,hxy⟩ := h
  let f := C (P x i) * MvPolynomial.X j - C (P x j) * MvPolynomial.X i
  have hf : f.IsHomogeneous 1 := (isHomogeneous_C_mul_X ..).sub (isHomogeneous_C_mul_X ..)
  let T := {z | eval (P z) f ≠ 0}ᶜ
  have hc : IsClosed T := (basic_open P hf).isClosed_compl
  have hx : x ∈ T := by simp [T,f,mul_comm]
  have hy : y ∉ T := by simpa [T,f,sub_eq_zero] using hxy
  have ht : T ⊂ univ := Set.ssubset_univ_iff.mpr ((Set.ne_univ_iff_exists_notMem T).mpr ⟨y,hy⟩)
  exact (Nat.zero_le _).trans_lt (dimension_strict P hp ⟨x,hx⟩ hc hi ht)

theorem RegularSeries.dimension_le (h : RegularSeries R P d)
    (hr : ∀ x, R x ≠ 0) (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ) : dimension P univ ≤ dimension R univ :=
  (diagonalSeries_dim_left hp hr ((h.diagonal (RegularSeries.refl R)).irreducible hi)).trans_eq
    (h.diagonal_dimension hr hp hi)

theorem RegularSeries.curve_image (h : RegularSeries R P d)
    (hr : ∀ x, R x ≠ 0) (hp : ∀ x, P x ≠ 0)
    (hc : CurveSeries R) (hn : NonconstantSeries P) : CurveSeries P := by
  have hi := h.irreducible hc.integral
  exact ⟨hi,le_antisymm ((h.dimension_le hr hp hc.integral).trans_eq hc.dim)
    (hn.dimension_pos hp hi)⟩

theorem RegularSeries.curve_joint (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hr : ∀ x, R x ≠ 0) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hc : CurveSeries R) (hn : NonconstantSeries P) : CurveSeries (diagonalSeries P Q) := by
  have hi := (h.diagonal h').irreducible hc.integral
  exact ⟨hi,le_antisymm (((h.diagonal h').dimension_le hr (diagonal_nonzero hp hq)
      hc.integral).trans_eq hc.dim)
    (((h.curve_image hr hp hc hn).dim.symm.le).trans (diagonalSeries_dim_left hp hq hi))⟩

variable {S T : Set Y} {k m : ℕ}

def arith_slice (P : Y → I → F) (T : Set Y) := P ∘ (fun x : T => x.val)

def ProjectiveFlag.restriction (hl : ProjectiveFlag R S T k m) (hr : ∀ x, R x ≠ 0)
    (hd : dimension R S = 1+k)
    (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hn : NonconstantSeries (arith_slice P T)) (hn' : NonconstantSeries (arith_slice Q T))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : CurveRestriction T I J F where
  left := arith_slice P T
  right := arith_slice Q T
  left_ne := fun _ => hp _
  right_ne := fun _ => hq _
  left_curve := (h.pull _).curve_image (fun _ => hr _) (fun _ => hp _) (hl.curve hr hd).1 hn
  right_curve := (h'.pull _).curve_image (fun _ => hr _) (fun _ => hq _) (hl.curve hr hd).1 hn'
  joint_curve := (h.pull _).curve_joint (h'.pull _)
    (fun _ => hr _) (fun _ => hp _) (fun _ => hq _) (hl.curve hr hd).1 hn
  a := a
  b := b
  a_nonneg := ha
  b_nonneg := hb

end
end Bogomolov
