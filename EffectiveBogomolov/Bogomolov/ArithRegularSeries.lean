import Bogomolov.ArithBiRational

/-! Regular projective maps specified by homogeneous coordinate
expressions on charts. Tensor products and their restrictions preserve
this property. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {Y I J Z F : Type*} [Field F] {R : Y → Z → F}
    {P : Y → I → F} {Q : Y → J → F} {d e : ℕ}

def RegularSeries (R : Y → Z → F) (P : Y → I → F) (d : ℕ) : Prop :=
  ∀ x, ∃ c : Y → F, c x ≠ 0 ∧ ∀ i, c * (fun y => P y i) ∈ (linearSeries R)^d

theorem RegularSeries.rational [Nonempty Y] (h : RegularSeries R P d) :
    ∃ c, RationalSeries R P d c := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨c,hc,he⟩ := h x
  exact ⟨c,Function.ne_iff.mpr ⟨x,hc⟩,he⟩

theorem RegularSeries.refl (P : Y → I → F) : RegularSeries P P 1 := by
  intro x
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  rw [one_mul,pow_one]
  exact coordinate_section _ _

theorem RegularSeries.diagonal (h : RegularSeries R P d) (h' : RegularSeries R Q e) :
    RegularSeries R (diagonalSeries P Q) (d+e) := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  obtain ⟨b,hb,hf⟩ := h' x
  refine ⟨c*b,mul_ne_zero hc hb,fun i => ?_⟩
  change c*b*((fun y => P y i.1)*(fun y => Q y i.2)) ∈ _
  rw [mul_mul_mul_comm,pow_add]
  exact Submodule.mul_mem_mul (he _) (hf _)

theorem RegularSeries.power (h : RegularSeries R P d) (n : ℕ) :
    RegularSeries R (seriesPower P n) (d*n) := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  have hr : RationalSeries R P d c := ⟨Function.ne_iff.mpr ⟨x,hc⟩,he⟩
  refine ⟨c^n,by rw [Pi.pow_apply];exact pow_ne_zero _ hc,fun i => ?_⟩
  apply hr.power
  rw [← linearSeries_pow]
  exact coordinate_section _ _

theorem RegularSeries.pad (h : RegularSeries R P d) (hq : ∀ x, Q x ≠ 0) :
    RegularSeries (diagonalSeries Q R) P d := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hq x)
  let z : Y → F := fun x => Q x j
  refine ⟨(z^d)*c,?_,fun i => ?_⟩
  · rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_ne_zero (pow_ne_zero d hj) hc
  · rw [mul_assoc,linearSeries_diagonal,mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (coordinate_section Q j) _) (he _)

variable [Fintype Z]

theorem RegularSeries.continuous (h : RegularSeries R P d) :
    @Continuous Y Y (zariski R) (zariski P) id := by
  apply chart_continuous
  intro x
  obtain ⟨c,hc,he⟩ := h x
  rw [← linearSeries_pow] at he
  have h' (i : I) : ∃ p : MvPolynomial Z F, p.IsHomogeneous d ∧
      ∀ y, eval (R y) p = c y * P y i := by
    obtain ⟨f,hf⟩ := section_linear _ (he i)
    obtain ⟨p,hp,hf'⟩ := dual_veronese d f
    exact ⟨p,hp,fun y => (hf' _).trans (hf y).symm⟩
  choose p hp hf using h'
  exact ⟨d,p,c,hp,hc,fun y => funext fun i => hf i y⟩

theorem RegularSeries.irreducible (h : RegularSeries R P d)
    (hi : @IsIrreducible Y (zariski R) univ) : @IsIrreducible Y (zariski P) univ :=
  ⟨hi.1,fun s t hs ht => hi.2 s t (continuous_def.mp h.continuous s hs)
    (continuous_def.mp h.continuous t ht)⟩

variable [Fintype I]

theorem RegularSeries.diagonal_dimension (h : RegularSeries R P d)
    (hr : ∀ x, R x ≠ 0) (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ) :
    dimension (diagonalSeries P R) univ = dimension R univ := by
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨_,h'⟩ := h.rational
  rw [diagonalSeries_swap_dim]
  exact h'.dimension_eq hr hp (((RegularSeries.refl R).diagonal h).irreducible hi)

end
end Bogomolov
