import Bogomolov.ArithFlagIndex
import Bogomolov.MetricProduct

/-! Regular presentations of the two genuinely off-diagonal
directions on a square. The denominator is read off from the opposite
factor of the addition-difference equations. -/
namespace Bogomolov
open Set
noncomputable section
variable {X I J Z F : Type*} [Field F] {d e : ℕ}

theorem RegularSeries.trans {P : X → I → F} {Q : X → J → F} {R : X → Z → F}
    (h : RegularSeries R Q d) (h' : RegularSeries Q P e) : RegularSeries R P (d*e) := by
  intro x
  obtain ⟨c,hc,h₁⟩ := h x
  obtain ⟨b,hb,h₂⟩ := h' x
  have hr : RationalSeries R Q d c := ⟨Function.ne_iff.mpr ⟨x,hc⟩,h₁⟩
  refine ⟨c^e*b,?_,fun i => ?_⟩
  · rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_ne_zero (pow_ne_zero _ hc) hb
  · rw [mul_assoc]
    exact hr.power (h₂ i)

variable {A : Type*} [AddCommGroup A] [Fintype I] {P : A → I → F}

def sumSeries (P : A → I → F) (x : A × A) := P (x.1+x.2)

def differenceSeries (P : A → I → F) (x : A × A) := P (x.1-x.2)

omit [Fintype I] [AddCommGroup A] in
theorem square_series_fst (hp : ∀ x, P x ≠ 0) :
    RegularSeries (segreSquare P) (P ∘ Prod.fst) 1 := by
  intro z
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hp z.2)
  refine ⟨fun x => P x.2 j,hj,fun i => ?_⟩
  rw [pow_one,mul_comm]
  exact coordinate_section (segreSquare P) (i,j)

omit [Fintype I] [AddCommGroup A] in
theorem square_series_snd (hp : ∀ x, P x ≠ 0) :
    RegularSeries (segreSquare P) (P ∘ Prod.snd) 1 := by
  intro z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp z.1)
  refine ⟨fun x => P x.1 i,hi,fun j => ?_⟩
  rw [pow_one]
  exact coordinate_section (segreSquare P) (i,j)

theorem KummerPresentation.regular_sum (H : KummerPresentation P) :
    RegularSeries (segreSquare P) (sumSeries P) 2 := by
  choose c hc he using H.image
  intro z
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (H.nonzero (z.1-z.2))
  refine ⟨fun x => c x.1 x.2 * P (x.1-x.2) j,mul_ne_zero (hc _ _) hj,fun i => ?_⟩
  have h : (fun x : A × A => c x.1 x.2 * P (x.1-x.2) j) * (fun x => sumSeries P x i) =
      (fun x => MvPolynomial.eval (segreSquare P x) (H.forms (i,j))) := by
    funext x
    have e := congrFun (he x.1 x.2) (i,j)
    change _ = c _ _ * (P _ i * P _ j) at e
    rw [Pi.mul_apply]
    unfold sumSeries segreSquare
    exact (show c x.1 x.2 * P (x.1-x.2) j * P (x.1+x.2) i =
      c x.1 x.2 * (P (x.1+x.2) i * P (x.1-x.2) j) by ring).trans e.symm
  rw [h]
  exact series_of_homogeneous (H.quadratic _)

theorem KummerPresentation.regular_difference (H : KummerPresentation P) :
    RegularSeries (segreSquare P) (differenceSeries P) 2 := by
  choose c hc he using H.image
  intro z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (H.nonzero (z.1+z.2))
  refine ⟨fun x => c x.1 x.2 * P (x.1+x.2) i,mul_ne_zero (hc _ _) hi,fun j => ?_⟩
  have h : (fun x : A × A => c x.1 x.2 * P (x.1+x.2) i) *
      (fun x => differenceSeries P x j) =
      (fun x => MvPolynomial.eval (segreSquare P x) (H.forms (i,j))) := by
    funext x
    rw [Pi.mul_apply,mul_assoc]
    exact (congrFun (he x.1 x.2) (i,j)).symm
  rw [h]
  exact series_of_homogeneous (H.quadratic _)


variable {Q : A → J → F}

omit [Fintype I] [AddCommGroup A] in
theorem RegularSeries.square (h : RegularSeries P Q d) (hp : ∀ x, P x ≠ 0) :
    RegularSeries (segreSquare P) (segreSquare Q) (d+d) := by
  have h₁ := (square_series_fst hp).trans (h.pull Prod.fst)
  have h₂ := (square_series_snd hp).trans (h.pull Prod.snd)
  rw [one_mul] at h₁ h₂
  exact h₁.diagonal h₂

theorem KummerPresentation.sum_pull (H : KummerPresentation P) (h : RegularSeries P Q d) :
    RegularSeries (segreSquare P) (sumSeries Q) (2*d) :=
  H.regular_sum.trans (h.pull (fun x : A × A => x.1+x.2))

theorem KummerPresentation.difference_pull (H : KummerPresentation P) (h : RegularSeries P Q d) :
    RegularSeries (segreSquare P) (differenceSeries Q) (2*d) :=
  H.regular_difference.trans (h.pull (fun x : A × A => x.1-x.2))

variable [Fintype J] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {S T : Set (A × A)} {k m : ℕ}

theorem KummerPresentation.off_flag_index (H : KummerPresentation P)
    (h : RegularSeries P Q d) (hq : ∀ x, Q x ≠ 0)
    (hl : ProjectiveFlag (segreSquare P) S T k m) (hd : dimension (segreSquare P) S = 1+k)
    {B : A × A → J → F} (hs : B = sumSeries Q ∨ B = differenceSeries Q)
    (he : firstDegree B (segreSquare P) S = firstDegree (segreSquare Q) (segreSquare P) S) :
    curveDifference (graphRestriction (segreSquare P) B T)
      (graphRestriction (segreSquare P) (segreSquare Q) T) 1 1 ≤ 0 := by
  have hb : RegularSeries (segreSquare P) B (2*d) := by
    rcases hs with rfl|rfl
    · exact H.sum_pull h
    · exact H.difference_pull h
  have hn : ∀ x, B x ≠ 0 := by
    rcases hs with rfl|rfl <;> exact fun _ => hq _
  exact hl.curve_index hb (h.square H.nonzero) hn
    (fun x => outerVector_ne (hq x.1) (hq x.2)) (H.productModel H).nonzero
    (H.productModel H).closed hd he

end
end Bogomolov
