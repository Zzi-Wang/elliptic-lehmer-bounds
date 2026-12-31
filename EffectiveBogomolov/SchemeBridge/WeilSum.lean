import SchemeBridge.MeanDivisor

/-! On a proper variety the locally finite Weil divisor of the mean is a
finite sum. Consequently any assignment of line bundles to prime divisors
can be extended by an actual finite sum with integral coefficients. -/
open CategoryTheory AlgebraicGeometry Stacks.Chow
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

theorem weil_finite (D : WeilDivisor A.left) : (Function.support D.val).Finite := by
  have : CompactSpace A.left := isCompact_univ_iff.mp
    (by simpa using A.hom.isProperMap.isCompact_preimage isCompact_univ)
  have hh := (mem_weilDivisor_iff D.val).mp D.prop
  refine hh.finite_nonempty_of_compact.subset fun Z hZ => ?_
  have he : D.val Z ≠ 0 := hZ
  simp only [Set.mem_ofPred_eq,ite_eq_right he,Z.support_eq_closure]
  exact Set.nonempty_of_mem (subset_closure (Set.mem_singleton Z.genericPoint))

variable {G : Type*} [AddCommGroup G] (f : PrimeDivisor A.left → G)

theorem prime_terms_finite (D : WeilDivisor A.left) :
    (Function.support (fun Z => D.val Z • f Z)).Finite :=
  (weil_finite A D).subset fun Z hZ hzero => hZ (by simp only [hzero,zero_smul])

def weilSum : WeilDivisor A.left →+ G where
  toFun D := ∑ᶠ Z, D.val Z • f Z
  map_zero' := by simp
  map_add' D E := by
    simp only [AddSubgroup.coe_add,Pi.add_apply,add_smul]
    exact finsum_add_distrib (prime_terms_finite A f D) (prime_terms_finite A f E)

theorem weilSum_formula (D : WeilDivisor A.left) :
    weilSum A f D = ∑ᶠ Z, D.val Z • f Z := rfl

theorem weilSum_finset (D : WeilDivisor A.left) :
    weilSum A f D = ∑ Z ∈ (weil_finite A D).toFinset, D.val Z • f Z := by
  rw [weilSum_formula]
  apply finsum_eq_sum_of_support_subset
  intro Z hZ
  apply (Set.Finite.mem_toFinset _).mpr
  exact fun hzero => hZ (by simp only [hzero,zero_smul])

def rationalWeilSum : ℚ ⊗[ℤ] (WeilDivisor A.left) →ₗ[ℚ] ℚ ⊗[ℤ] G :=
  (weilSum A f).toIntLinearMap.baseChange ℚ

theorem rationalWeilSum_mean (L : Polarization A) (Z : Subvar A.left) :
    rationalWeilSum A f (meanDivisor L Z) =
      (-(dim Z.val.subscheme:ℚ) / (2*(integralDegree L Z:ℚ))) ⊗ₜ[ℤ]
        (weilSum A f (mixedDivisor L Z L.line)) := rfl


theorem map_weilSum {H : Type*} [AddCommGroup H] (g : G →+ H)
    (D : WeilDivisor A.left) : g (weilSum A f D) = weilSum A (g ∘ f) D := by
  rw [weilSum_finset, map_sum, weilSum_finset]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul g _ _

end SchemeBridge
end
