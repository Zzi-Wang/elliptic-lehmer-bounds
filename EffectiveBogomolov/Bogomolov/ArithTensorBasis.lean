import Bogomolov.ArithTensorHeight

/-! The column space of a Segre evaluation matrix. -/
namespace Bogomolov
open Matrix Module Set
noncomputable section

variable {X Y I J K L F : Type*} [Field F]

theorem outerVector_mem {v : X → I → F} {w : Y → K → F}
    {x : I → F} {y : K → F} (hx : x ∈ Submodule.span F (range v))
    (hy : y ∈ Submodule.span F (range w)) :
    outerVector x y ∈ Submodule.span F (range (outerFamily v w)) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  | zero_left y _ =>
    rw [show outerVector (0 : I → F) y = 0 by ext; simp [outerVector]]
    exact Submodule.zero_mem _
  | zero_right x _ =>
    rw [show outerVector x (0 : K → F) = 0 by ext; simp [outerVector]]
    exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy =>
    rw [show outerVector (x+y) z = outerVector x z + outerVector y z by
      ext; simp [outerVector,add_mul]]
    exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hy hz =>
    rw [show outerVector x (y+z) = outerVector x y + outerVector x z by
      ext; simp [outerVector,mul_add]]
    exact Submodule.add_mem _ hy hz
  | smul_left a x y _ _ hxy =>
    rw [show outerVector (a • x) y = a • outerVector x y by ext; simp [outerVector,mul_assoc]]
    exact Submodule.smul_mem _ a hxy
  | smul_right a x y _ _ hxy =>
    rw [show outerVector x (a • y) = a • outerVector x y by
      ext; simp [outerVector,mul_left_comm]]
    exact Submodule.smul_mem _ a hxy

theorem outer_span_mono {v : X → I → F} {w : Y → K → F} {v' : J → I → F} {w' : L → K → F}
    (hv : Submodule.span F (range v) ≤ Submodule.span F (range v'))
    (hw : Submodule.span F (range w) ≤ Submodule.span F (range w')) :
    Submodule.span F (range (outerFamily v w)) ≤ Submodule.span F (range (outerFamily v' w')) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact outerVector_mem (hv (Submodule.subset_span (mem_range_self x)))
    (hw (Submodule.subset_span (mem_range_self y)))

theorem outer_span_eq {v : X → I → F} {w : Y → K → F} {v' : J → I → F} {w' : L → K → F}
    (hv : Submodule.span F (range v) = Submodule.span F (range v'))
    (hw : Submodule.span F (range w) = Submodule.span F (range w')) :
    Submodule.span F (range (outerFamily v w)) = Submodule.span F (range (outerFamily v' w')) :=
  le_antisymm (outer_span_mono hv.le hw.le) (outer_span_mono hv.ge hw.ge)

theorem basis_vectors_span (W : Submodule F (I → F)) (b : Basis J F W) :
    Submodule.span F (range (fun j => (b j).val)) = W := by
  change Submodule.span F (range (W.subtype ∘ b)) = W
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem basis_vectors_independent (W : Submodule F (I → F)) (b : Basis J F W) :
    LinearIndependent F (fun j => (b j).val) :=
  b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)

variable [Fintype I] [Fintype K]

def frameOf (v : X → I → F) :=
  fun i => (finBasis F (Submodule.span F (range v)) i).val

theorem frameOf_span (v : X → I → F) :
    Submodule.span F (range (frameOf v)) = Submodule.span F (range v) :=
  basis_vectors_span _ _

theorem frameOf_independent (v : X → I → F) : LinearIndependent F (frameOf v) :=
  basis_vectors_independent _ _

theorem outer_rank (v : X → I → F) (w : Y → K → F) :
    finrank F (Submodule.span F (range (outerFamily v w))) =
      finrank F (Submodule.span F (range v)) * finrank F (Submodule.span F (range w)) := by
  rw [← outer_span_eq (frameOf_span v) (frameOf_span w),
    finrank_eq_card_basis (Basis.span (outerFamily_independent (frameOf_independent v)
      (frameOf_independent w))),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem absHeight_reindex (x : I → F) (e : K ≃ I) : absHeight (x ∘ e) = absHeight x := by
  refine le_antisymm (absHeight_select x e) ?_
  have ht := absHeight_select (x ∘ e) e.symm
  simpa [Function.comp_assoc] using ht

theorem grassHeight_of_basis [Fintype J] [DecidableEq J] (W : Submodule F (I → F))
    (b : Basis J F W) :
    grassHeight W = absHeight (minors (fun j => (b j).val)) := by
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let c := b.reindex e
  let u := Equiv.arrowCongr e (Equiv.refl I)
  have h : minors (fun i => (c i).val) ∘ u = minors (fun j => (b j).val) := by
    funext a
    unfold Function.comp minors
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp [c,u,Equiv.arrowCongr]
  rw [grassHeight_eq W c,← h,absHeight_reindex]

theorem grassHeight_span_eq [Fintype J] [DecidableEq J] {v : J → I → F}
    (hv : LinearIndependent F v) :
    grassHeight (Submodule.span F (range v)) = absHeight (minors v) := by
  rw [grassHeight_of_basis _ (Basis.span hv)]
  simp only [Basis.coe_span_apply]

theorem grassHeight_outer (v : X → I → F) (w : Y → K → F)
    (hv : 0 < finrank F (Submodule.span F (range v)))
    (hw : 0 < finrank F (Submodule.span F (range w))) :
    let V := Submodule.span F (range v)
    let W := Submodule.span F (range w)
    let G := grassHeight (Submodule.span F (range (outerFamily v w)))
    let S := (finrank F W : ℝ)*grassHeight V + finrank F V*grassHeight W
    S ≤ G ∧ G ≤ S + Real.log (finrank F V * finrank F W).factorial := by
  let V := Submodule.span F (range v)
  let W := Submodule.span F (range w)
  have : Nonempty (Fin (finrank F V)) := ⟨⟨0,hv⟩⟩
  have : Nonempty (Fin (finrank F W)) := ⟨⟨0,hw⟩⟩
  dsimp only
  rw [← outer_span_eq (frameOf_span v) (frameOf_span w),grassHeight_span_eq
    (outerFamily_independent (frameOf_independent v) (frameOf_independent w))]
  have l := outer_minor_lower (frameOf_independent v) (frameOf_independent w)
  have u := outer_minor_upper (frameOf_independent v) (frameOf_independent w)
  simp only [Fintype.card_prod,Fintype.card_fin] at l u
  exact ⟨l,u⟩

end
end Bogomolov
