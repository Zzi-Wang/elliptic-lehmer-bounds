import SchemeBridge.ArithSlices

/-! The coordinate version of the theorem has no remaining geometric
inputs beyond the data of the polarized model and the subvariety. -/

open Bogomolov Set NumberField
noncomputable section
namespace SchemeBridge
variable {F A I : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} (H : PolarizedModel P) {m : ℕ} {S : Set A}

include H in
theorem projective_both (hm : 0 < m) (hs : IntegralProper P S)
    (hd : 0 < dimension P S) (ht : transverse P S) :
    ObstructionBound P m S ∧ DegreeBound P m S := by
  classical
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hr' : dimension P S = 1+r := hr.trans (Nat.add_comm r 1)
  obtain ⟨B,⟨hB⟩,hc,h,hsB,n,⟨D⟩⟩ := simultaneous_model H S
  have : Nonempty (InfinitePlace B) := by
    by_contra! h₀
    have ha := archWeight_sum B
    simp [Finset.univ_eq_empty] at ha
  obtain ⟨w⟩ := this
  exact bound_of_covariance D H hs ht w (covariance_at_minimum _ _ H hs
    (fun _ hμ => covariance_unconditional D H hs w h hsB hr' ht hμ)) hm

theorem effective_projective (P : A → I → F) : EffectiveBogomolov P :=
  fun H _ hm _ hs hd ht => (projective_both H hm hs hd ht).1

end SchemeBridge
end
