import Bogomolov.HilbertExact

/-! Bihomogeneous pieces for two families of coordinates. The component
of bidegree (m,n) is exactly the product of powers of the two spans. -/
namespace Bogomolov
open MvPolynomial Module Set
noncomputable section

def biWeight (I J : Type*) : I ⊕ J → ℕ × ℕ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))

variable (I J F : Type*) [Field F]

abbrev biPiece (k : ℕ × ℕ) := weightedHomogeneousSubmodule F (biWeight I J) k

def biLeft : Submodule F (MvPolynomial (I ⊕ J) F) :=
  Submodule.span F (Set.range (fun i : I => X (.inl i)))

def biRight : Submodule F (MvPolynomial (I ⊕ J) F) :=
  Submodule.span F (Set.range (fun j : J => X (.inr j)))

def biStage (k : ℕ × ℕ) := (biLeft I J F)^k.1 * (biRight I J F)^k.2

theorem biStage_add (k l : ℕ × ℕ) :
    biStage I J F (k+l) = biStage I J F k * biStage I J F l := by
  simp only [biStage,Prod.fst_add,Prod.snd_add,pow_add]
  ac_rfl

theorem biStage_variable (i : I ⊕ J) : X i ∈ biStage I J F (biWeight I J i) := by
  cases i with
  | inl i =>
    simp only [biStage,biWeight,Sum.elim_inl,pow_one,pow_zero,mul_one]
    exact Submodule.subset_span (Set.mem_range_self _)
  | inr j =>
    simp only [biStage,biWeight,Sum.elim_inr,pow_one,pow_zero,one_mul]
    exact Submodule.subset_span (Set.mem_range_self _)

theorem biStage_nsmul (k : ℕ × ℕ) (n : ℕ) :
    biStage I J F (n • k) = (biStage I J F k)^n := by
  induction n with
  | zero => simp [biStage]
  | succ n ih => rw [succ_nsmul,biStage_add,ih,pow_succ]

theorem biStage_monomial (d : (I ⊕ J) →₀ ℕ) (r : F) :
    monomial d r ∈ biStage I J F (Finsupp.weight (biWeight I J) d) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero,biStage]
    simp only [Prod.fst_zero,Prod.snd_zero,pow_zero,one_mul]
    exact Submodule.algebraMap_mem r
  | single_add i n d _ _ ih =>
    rw [add_comm,monomial_add_single,map_add,Finsupp.weight_single,biStage_add,biStage_nsmul]
    exact Submodule.mul_mem_mul ih (Submodule.pow_mem_pow _ (biStage_variable _ _ _ i) _)

theorem biPiece_pow {U : Submodule F (MvPolynomial (I ⊕ J) F)} {k : ℕ × ℕ}
    (h : U ≤ biPiece I J F k) (n : ℕ) :
    U^n ≤ biPiece I J F (n • k) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul,Submodule.one_le]
    exact isWeightedHomogeneous_one F (biWeight I J)
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact Submodule.mul_le.mpr fun _ hx _ hy => weightedHomogeneousSubmodule_mul _ _ _
      (Submodule.mul_mem_mul (ih hx) (h hy))

theorem biPiece_eq (k : ℕ × ℕ) : biPiece I J F k = biStage I J F k := by
  apply le_antisymm
  · intro p hp
    change p.IsWeightedHomogeneous (biWeight I J) k at hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | monomial d r he => rw [← he]; exact biStage_monomial _ _ _ _ _
  have hL : biLeft I J F ≤ biPiece I J F (1,0) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact isWeightedHomogeneous_X F (biWeight I J) (.inl i)
  have hR : biRight I J F ≤ biPiece I J F (0,1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact isWeightedHomogeneous_X F (biWeight I J) (.inr j)
  have he : k.1 • ((1,0) : ℕ × ℕ) + k.2 • ((0,1) : ℕ × ℕ) = k := by
    ext <;> simp
  apply Submodule.mul_le.mpr
  intro x hx y hy
  exact he ▸ weightedHomogeneousSubmodule_mul (biWeight I J) _ _
    (Submodule.mul_mem_mul (biPiece_pow _ _ _ hL k.1 hx) (biPiece_pow _ _ _ hR k.2 hy))

variable [Finite I] [Finite J]

theorem biPiece_finite (k : ℕ × ℕ) : Module.Finite F (biPiece I J F k) := by
  rw [biPiece_eq,biStage]
  apply Module.Finite.iff_fg.mpr
  exact ((Submodule.fg_span (Set.finite_range _)).pow _).mul
    ((Submodule.fg_span (Set.finite_range _)).pow _)

end
end Bogomolov
