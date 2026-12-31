import Bogomolov.ArithFiberSeries

/-! Transport of homogeneous cuts to the fixed geometric fibre.
The section may use a second regular projective presentation of the
same arithmetic point set. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {X Y I J F : Type*} [Field F] {P : X → I → F} {Q : X → J → F}
    {P' : Y → I → ℂ} {Q' : Y → J → ℂ} {τ : F →+* ℂ} {f : X → Y} {S T : Set X}
    {p : MvPolynomial J F} {d : ℕ}

theorem arithFiber_subset (P' : Y → I → ℂ) (f : X → Y) (h : T ⊆ S) :
    arithFiber P' f T ⊆ arithFiber P' f S := by
  let _ := zariski P'
  exact closure_mono (image_mono h)

theorem arithFiber_contains (P' : Y → I → ℂ) (f : X → Y) {x : X} (h : x ∈ S) :
    f x ∈ arithFiber P' f S := by
  let _ := zariski P'
  exact subset_closure (mem_image_of_mem f h)

theorem arithFiber_vanish (h : @Continuous Y Y (zariski P') (zariski Q') id)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x))
    (hp : p.IsHomogeneous d) (ht : ∀ x ∈ T, eval (Q x) p = 0) :
    ∀ y ∈ arithFiber P' f T, eval (Q' y) (MvPolynomial.map τ p) = 0 := by
  intro y hy
  exact (geo_scalar_closure hq y T).mp (arithFiber_mono P' f h T hy)
    p ⟨⟨d,hp⟩,fun x => ht x x.prop⟩

theorem arithFiber_nonvanish (P' : Y → I → ℂ)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x))
    (hp : p.IsHomogeneous d) {x : X} (hx : x ∈ S) (he : eval (Q x) p ≠ 0) :
    ∃ y ∈ arithFiber P' f S, eval (Q' y) (MvPolynomial.map τ p) ≠ 0 := by
  obtain ⟨c,hc,hx'⟩ := hq x
  refine ⟨f x,arithFiber_contains P' f hx,?_⟩
  rw [hx',(hp.map _).eval_smul,← MvPolynomial.map_eval]
  exact mul_ne_zero (pow_ne_zero _ hc) ((map_ne_zero τ).mpr he)

theorem arithFiber_cut [Fintype J]
    (h : @Continuous Y Y (zariski P') (zariski Q') id)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x))
    (hp : p.IsHomogeneous d)
    (ht : ∀ x ∈ T, eval (Q x) p = 0) (he : ∃ x ∈ S, eval (Q x) p ≠ 0)
    (hd : dimension Q T + 1 = dimension Q S)
    (hD : projectiveDegree Q T = d * projectiveDegree Q S) :
    (MvPolynomial.map τ p).IsHomogeneous d ∧
    (∀ y ∈ arithFiber P' f T, eval (Q' y) (MvPolynomial.map τ p) = 0) ∧
    (∃ y ∈ arithFiber P' f S, eval (Q' y) (MvPolynomial.map τ p) ≠ 0) ∧
    dimension Q' (arithFiber P' f T) + 1 = dimension Q' (arithFiber P' f S) ∧
    projectiveDegree Q' (arithFiber P' f T) = d * projectiveDegree Q' (arithFiber P' f S) := by
  obtain ⟨x,hx,hx'⟩ := he
  refine ⟨hp.map _,arithFiber_vanish h hq hp ht,arithFiber_nonvanish _ hq hp hx hx',?_⟩
  unfold dimension projectiveDegree
  rw [arithFiber_secondary_hilbert h hq T,arithFiber_secondary_hilbert h hq S]
  exact ⟨hd,hD⟩

theorem arithFiber_first_degree [Fintype I] [Fintype J]
    (hp : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ P' (f x) = c • (τ ∘ P x))
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x))
    {e : ℕ} (hr : RegularSeries P' Q' e) (S : Set X) :
    firstDegree Q' P' (arithFiber P' f S) = firstDegree Q P S := by
  let T := arithFiber P' f S
  have he : biRank (arith_slice Q' T) (arith_slice P' T) =
      biRank (arith_slice Q S) (arith_slice P S) := by
    funext k
    let Z := scaledDiagonal Q P k.1 k.2
    let Z' := scaledDiagonal Q' P' k.1 k.2
    have h₀ : RegularSeries P' Z' (e*k.1+1*k.2) :=
      (hr.power k.1).diagonal ((RegularSeries.refl _).power k.2)
    have h₁ : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Z' (f x) = c • (τ ∘ Z x) :=
      arithFiber_scale_diagonal (arithFiber_scale_power hq k.1) (arithFiber_scale_power hp k.2)
    have h₂ := arithFiber_secondary_hilbert h₀.continuous h₁ S
    have h₃ : hilbert (locusIdeal (arith_slice Z' T) univ) =
        hilbert (locusIdeal (arith_slice Z S) univ) :=
      (arith_restrict_hilbert Z' T).trans (h₂.trans (arith_restrict_hilbert Z S).symm)
    have h₄ := biRank_ray (arith_slice Q' T) (arith_slice P' T) k.1 k.2 1
    have h₅ := biRank_ray (arith_slice Q S) (arith_slice P S) k.1 k.2 1
    rw [mul_one,mul_one] at h₄ h₅
    exact h₄.trans ((congrFun h₃ 1).trans h₅.symm)
  have hd : dimension (diagonalSeries (arith_slice Q' T) (arith_slice P' T)) univ =
      dimension (diagonalSeries (arith_slice Q S) (arith_slice P S)) univ := by
    apply congrArg dimOf
    funext n
    rw [← biRank_diagonal,← biRank_diagonal,he]
  change firstDegree Q' P' T = _
  rw [firstDegree,firstDegree,projectiveMixed,projectiveMixed,hd,he]

end
end Bogomolov
