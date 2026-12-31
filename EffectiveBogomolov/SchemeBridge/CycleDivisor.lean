import SchemeBridge.MeanCycle
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.Codimension
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClass.WeilDivisorCycle
open CategoryTheory AlgebraicGeometry Stacks.Chow TopologicalSpace
open scoped TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [IsIntegral X]

variable {n : ℤ} (hn : schemeDeltaDimension (fieldChowSituation K) p = (n : EInt))

include hn in
theorem cycles_in_codim_one :
    cyclesOfDimension (fieldChowSituation K) p (n - 1) =
      AlgebraicCycle.weilDivisors X ℤ := by
  ext c
  rw [mem_cyclesOfDimension_iff_forall_point,AlgebraicCycle.mem_weilDivisors]
  exact ⟨fun h x hx =>
    (relativeDimension_eq_sub_one_iff_coheight_eq_one (fieldChowSituation K) p hn x).mp
      (h x hx),fun h x hx =>
    (relativeDimension_eq_sub_one_iff_coheight_eq_one (fieldChowSituation K) p hn x).mpr
      (h hx)⟩

def cycleCast {G : Type*} [AddCommGroup G] {V W : AddSubgroup G} (h : V = W) :
    V ≃+ W where
  toFun v := ⟨v.val, h ▸ v.prop⟩
  invFun w := ⟨w.val, h.symm ▸ w.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Codimension-one cycle representatives are exactly Weil divisors.
This equivalence acts before passing to rational equivalence. -/
def cycleDivisor : cyclesAt p (n-1) ≃+ WeilDivisor X :=
  (cycleCast (cycles_in_codim_one p hn)).trans weilDivisorAddEquiv.symm

theorem cycleDivisor_apply (c : cyclesAt p (n-1)) (Z : PrimeDivisor X) :
    (cycleDivisor p hn c).val Z = c.val Z.genericPoint := rfl

theorem cycleDivisor_value (c : cyclesAt p (n-1)) :
    weilDivisorAlgebraicCycle (cycleDivisor p hn c) = c.val := by
  have h := weilDivisorAddEquiv.apply_symm_apply
    (cycleCast (cycles_in_codim_one p hn) c)
  exact congrArg Subtype.val h

def rationalDivisor :
    ℚ ⊗[ℤ] cyclesAt p (n-1) ≃ₗ[ℚ] ℚ ⊗[ℤ] (WeilDivisor X) :=
  LinearEquiv.baseChange ℤ ℚ _ _ (cycleDivisor p hn).toIntLinearEquiv

theorem rationalDivisor_tmul (q : ℚ) (c : cyclesAt p (n-1)) :
    rationalDivisor p hn (q ⊗ₜ[ℤ] c) = q ⊗ₜ[ℤ] (cycleDivisor p hn c) := by
  rfl

end SchemeBridge
end
