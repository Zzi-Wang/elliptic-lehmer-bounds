import Bogomolov.ArithLaplacian

/-! Orthogonal correction by a whole fibre. The centered solution of
the intersection equations exists over the original ordered field. -/
namespace Bogomolov
open Finset
noncomputable section
variable {I K : Type*} [Field K] [Fintype I] [LinearOrder K] [IsStrictOrderedRing K]
    {w : I → I → K}

def augmentedFibre (w : I → I → K) : (I → K) →ₗ[K] (I → K) :=
  fibreLaplacian w + LinearMap.pi fun _ => ∑ i, LinearMap.proj i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem augmentedFibre_apply (w : I → I → K) (x : I → K) (i : I) :
    augmentedFibre w x i = fibreLaplacian w x i + ∑ j, x j := by
  simp only [augmentedFibre,LinearMap.add_apply,Pi.add_apply,LinearMap.pi_apply,
    LinearMap.sum_apply,LinearMap.proj_apply]

theorem augmentedFibre_sum (hw : ∀ i j, w i j = w j i) (x : I → K) :
    ∑ i, augmentedFibre w x i = (Fintype.card I:K) * ∑ i, x i := by
  simp only [augmentedFibre_apply,sum_add_distrib,fibreLaplacian_sum hw,zero_add,
    sum_const,card_univ,nsmul_eq_mul]

theorem augmentedFibre_injective (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (hc : FibreConnected w) :
    Function.Injective (augmentedFibre w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  funext i
  have : Nonempty I := ⟨i⟩
  have hI : (Fintype.card I:K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : ∑ j, x j = 0 := by
    apply mul_left_cancel₀ hI
    rw [← augmentedFibre_sum hw,hx]
    simp
  have hL (j : I) : fibreLaplacian w x j = 0 := by
    have := congrFun hx j
    rwa [augmentedFibre_apply,hz,add_zero,Pi.zero_apply] at this
  have hP : fibrePair w x x = 0 := by simp [fibrePair,hL]
  have h := (fibrePair_zero_iff hw hn hc x).mp hP
  rw [sum_congr rfl (fun j _ => h j i),sum_const,card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hI

/-- The sign ensures that adding the correction cancels the original degrees. -/
def fibreCorrection (hw : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j)
    (hc : FibreConnected w) : (I → K) →ₗ[K] (I → K) :=
  -(LinearEquiv.ofInjectiveEndo (augmentedFibre w)
    (augmentedFibre_injective hw hn hc)).symm.toLinearMap

theorem fibreCorrection_spec (hw : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j)
    (hc : FibreConnected w) {d : I → K} (hd : ∑ i, d i = 0) :
    let x := fibreCorrection hw hn hc d
    (∑ i, x i) = 0 ∧ ∀ i, d i + fibreLaplacian w x i = 0 := by
  intro x
  have he : augmentedFibre w x = -d := by
    let e := LinearEquiv.ofInjectiveEndo (augmentedFibre w) (augmentedFibre_injective hw hn hc)
    change augmentedFibre w (-e.symm d) = -d
    rw [map_neg]
    exact congrArg Neg.neg (e.apply_symm_apply d)
  have hx : ∑ i, x i = 0 := by
    cases isEmpty_or_nonempty I with
    | inl hem => simp
    | inr hne =>
      apply mul_left_cancel₀ (show (Fintype.card I:K) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
      rw [← augmentedFibre_sum hw,he]
      simp [hd]
  refine ⟨hx,fun i => ?_⟩
  have h := congrFun he i
  rw [augmentedFibre_apply,hx,add_zero,Pi.neg_apply] at h
  exact add_eq_zero_iff_eq_neg.mpr (by rw [h,neg_neg])

theorem fibreCorrection_unique (hw : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j)
    (hc : FibreConnected w) {d x : I → K} (hd : ∑ i, d i = 0)
    (hx : (∑ i, x i) = 0) (h : ∀ i, d i + fibreLaplacian w x i = 0) :
    x = fibreCorrection hw hn hc d := by
  obtain ⟨hz,he⟩ := fibreCorrection_spec hw hn hc hd
  apply augmentedFibre_injective hw hn hc
  funext i
  rw [augmentedFibre_apply,augmentedFibre_apply,hx,hz]
  exact congrArg (· + 0) (add_left_cancel ((h i).trans (he i).symm))

theorem fibrePair_sub (hw : ∀ i j, w i j = w j i) (x y : I → K) :
    fibrePair w (x-y) (x-y) = fibrePair w x x + fibrePair w y y - 2*fibrePair w x y := by
  rw [two_mul]
  nth_rw 2 [fibrePair_symm hw x y]
  simp only [fibrePair,map_sub,Pi.sub_apply,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Self-intersection after adding a vertical divisor to a fixed horizontal
class of square H and vertical degrees d. -/
def correctedSquare (w : I → I → K) (H : K) (d x : I → K) :=
  H + 2 * (∑ i, x i * d i) + fibrePair w x x

theorem correctedSquare_identity (hw : ∀ i j, w i j = w j i)
    {d x : I → K} (h : ∀ i, d i + fibreLaplacian w x i = 0) (H : K) (y : I → K) :
    correctedSquare w H d y = H - fibrePair w x x + fibrePair w (y-x) (y-x) := by
  have he : ∑ i, y i * d i = -fibrePair w y x := by
    rw [fibrePair,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [add_eq_zero_iff_eq_neg.mp (h i),mul_neg]
  rw [correctedSquare,he,fibrePair_sub hw]
  ring

theorem correctedSquare_maximal (hw : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j)
    (hc : FibreConnected w) {d : I → K} (hd : ∑ i, d i = 0) (H : K) (y : I → K) :
    let x := fibreCorrection hw hn hc d
    correctedSquare w H d y ≤ correctedSquare w H d x ∧
      (correctedSquare w H d y = correctedSquare w H d x ↔
        ∀ i j, (y-x) i = (y-x) j) := by
  intro x
  have h := (fibreCorrection_spec hw hn hc hd).2
  rw [correctedSquare_identity hw h H y,correctedSquare_identity hw h H x]
  have hz : fibrePair w (x-x) (x-x) = 0 := by simp [fibrePair]
  rw [hz,add_zero]
  exact ⟨add_le_of_nonpos_right (fibrePair_nonpos hw hn _),
    add_eq_left.trans (fibrePair_zero_iff hw hn hc _)⟩

end
end Bogomolov
