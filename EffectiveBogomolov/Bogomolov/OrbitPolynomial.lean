import Bogomolov.OrbitPair
import Bogomolov.ArithDegreePolynomial

/-! Mixed-degree scaling on a graph embedding obtained by evaluating
the degree polynomial along an infinite ray. -/
namespace Bogomolov
open Set Polynomial
noncomputable section
variable {A I J F : Type*} [Field F] [AddCommGroup A] {P : A → I → F}

theorem orbitPair_comp (P : A → I → F) (k : ℕ) (u : A →+ A) :
    orbitPair P k ∘ u = orbitPair (P ∘ u) k := by
  funext x j
  simp only [Function.comp_apply,orbitPair,diagonalSeries,outerVector,map_nsmul]

theorem orbitPair_scaledSeries (P : A → I → F) (Q : A → J → F) (S : Set A) (k a : ℕ) :
    linearSeries (arith_slice (orbitPair (scaledDiagonal Q P a 1) k) S) =
      (linearSeries (arith_slice (orbitPair Q k) S))^a *
        linearSeries (arith_slice (orbitPair P k) S) := by
  let d := fun x : S => (2^k:ℕ) • x.val
  let z := fun x : S => x.val
  change linearSeries (diagonalSeries (scaledDiagonal (Q ∘ d) (P ∘ d) a 1)
    (scaledDiagonal (Q ∘ z) (P ∘ z) a 1)) =
    (linearSeries (diagonalSeries (Q ∘ d) (Q ∘ z)))^a *
      linearSeries (diagonalSeries (P ∘ d) (P ∘ z))
  simp only [scaledDiagonal,linearSeries_diagonal,linearSeries_pow,pow_one,mul_pow]
  ac_rfl

variable [Fintype I] [IsAlgClosed F] [CharZero F] (H : PolarizedModel P)
    (u : GeoAlgebraicEnd P) {S : Set A} (hi : @IsIrreducible A (zariski P) S)

include H hi in
theorem power_pair_degree (k : ℕ) {a : ℕ} (ha : 0 < a) :
    let R := arith_slice (orbitPair P k ∘ u.toAddMonoidHom) S
    let T := arith_slice (orbitPair P k) S
    sectionProjectiveDegree ((linearSeries R)^a * linearSeries T) =
      ((1+4^k:ℕ):ℤ)^dimension P S *
      sectionProjectiveDegree ((linearSeries (arith_slice (P ∘ u.toAddMonoidHom) S))^a *
        linearSeries (arith_slice P S)) := by
  classical
  dsimp only
  let R := metricEndPower u a 1
  have hg := (metricEndModel H u ha Nat.one_pos).toKummerPresentation.orbitPair_degree hi.1 k
  have hd := metricEndPower_dimension H u ha Nat.one_pos hi
  rw [hd] at hg
  have h₀ : linearSeries (arith_slice R S) =
      (linearSeries (arith_slice (P ∘ u.toAddMonoidHom) S))^a * linearSeries (arith_slice P S) := by
    change linearSeries (scaledDiagonal (arith_slice (P ∘ u.toAddMonoidHom) S)
      (arith_slice P S) a 1) = _
    rw [scaledDiagonal,linearSeries_diagonal,linearSeries_pow,linearSeries_pow,pow_one]
  rw [orbitPair_comp,← orbitPair_scaledSeries,sectionProjectiveDegree_eq,slice_degree,
    ← h₀,sectionProjectiveDegree_eq,slice_degree]
  exact hg.2

include H hi in
theorem orbitPair_degreePolynomial (k : ℕ) :
    degreePolynomial (arith_slice (orbitPair P k ∘ u.toAddMonoidHom) S)
        (arith_slice (orbitPair P k) S) (dimension P S) =
      C (((1+4^k:ℕ):ℚ)^dimension P S) *
        degreePolynomial (arith_slice (P ∘ u.toAddMonoidHom) S) (arith_slice P S) (dimension P S) := by
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  obtain ⟨e,h'⟩ := H.orbitPair_endo (u := u.toAddMonoidHom) h k
  have ho := orbitPair_nonzero H.nonzero k
  have ht : @IsIrreducible A (zariski (orbitPair P k)) S := by
    rw [H.orbitPair_topology];exact hi
  have hr := (H.orbitPair_degree hi.1 k).1
  have hl : RegularSeries (arith_slice P S) (arith_slice (P ∘ u.toAddMonoidHom) S) d :=
    h.pull (Subtype.val : S → A)
  have hL : RegularSeries (arith_slice (orbitPair P k) S)
      (arith_slice (orbitPair P k ∘ u.toAddMonoidHom) S) e := h'.pull (Subtype.val : S → A)
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun n : ℕ => (↑(n+1 : ℕ):ℚ)) :=
    (Nat.cast_injective (R := ℚ)).comp (fun _ _ he => Nat.succ.inj he)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨a,rfl⟩
  have h₁ := hL.degreePolynomial_eval (fun _ => ho _) (fun _ => ho _)
    (arith_restrict_integral ht) ((slice_dimension _ S).trans hr) (a+1)
  have h₂ := hl.degreePolynomial_eval (fun _ => H.nonzero _) (fun _ => H.nonzero _)
    (arith_restrict_integral hi) (slice_dimension _ S) (a+1)
  change Polynomial.eval (↑(a+1:ℕ):ℚ) _ = Polynomial.eval (↑(a+1:ℕ):ℚ) _
  rw [h₁,Polynomial.eval_mul,Polynomial.eval_C,h₂,power_pair_degree H u hi _ (Nat.succ_pos _)]
  push_cast
  rfl

include H hi in
theorem orbitPair_firstDegree (hr : 0 < dimension P S) (k : ℕ) :
    firstDegree (orbitPair P k ∘ u.toAddMonoidHom) (orbitPair P k) S =
      ((1+4^k:ℕ):ℤ)^dimension P S * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  have he := congrArg (fun p : ℚ[X] => p.coeff 1) (orbitPair_degreePolynomial H u hi k)
  rw [degreePolynomial_coeff _ _ hr,coeff_C_mul,degreePolynomial_coeff _ _ hr,
    Nat.choose_one_right,mul_left_comm _ (↑(dimension P S):ℚ)] at he
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne') he
  unfold firstDegree
  exact_mod_cast h

end
end Bogomolov

