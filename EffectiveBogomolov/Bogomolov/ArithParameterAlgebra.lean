import Bogomolov.ArithPencilKernel
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic

/-! A purely transcendental change of coefficient field. Tensoring
with the original function field gives a domain. -/
namespace Bogomolov
open Module TensorProduct Polynomial Finset
open scoped TensorProduct
noncomputable section

variable (K F L : Type*) [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

def pencilInclude : L →ₐ[K] (F ⊗[K] L) := Algebra.TensorProduct.includeRight

def parameterMap (u : F) : L[X] →+* (F ⊗[K] L) :=
  Polynomial.eval₂RingHom (pencilInclude K F L).toRingHom (u ⊗ₜ[K] (1:L))

theorem parameterMap_monomial (u : F) (a : L) (i : ℕ) :
    parameterMap K F L u (monomial i a) = (u^i) ⊗ₜ[K] a := by
  change eval₂ _ _ _ = _
  rw [eval₂_monomial]
  change (1:F) ⊗ₜ[K] a * (u ⊗ₜ[K] (1:L))^i = _
  rw [Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,one_pow,mul_one]

theorem parameterMap_sum (u : F) (p : L[X]) :
    parameterMap K F L u p = ∑ i ∈ range (p.natDegree+1), (u^i) ⊗ₜ[K] p.coeff i := by
  change eval₂ _ _ _ = _
  rw [eval₂_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  change (1:F) ⊗ₜ[K] p.coeff i * (u ⊗ₜ[K] (1:L))^i = _
  rw [Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,one_pow,mul_one]

theorem pencilInclude_span (U : Submodule K L) :
    scalarSpan F (pencilInclude K F L) U = U.baseChange F := by
  apply le_antisymm
  · apply (scalarSpan_le _ _).mpr
    intro x hx
    exact ⟨(1:F) ⊗ₜ[K] (⟨x,hx⟩ : U),rfl⟩
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul]
      have he : a ⊗ₜ[K] x.val = a • pencilInclude K F L x.val := by
        rw [pencilInclude,Algebra.TensorProduct.includeRight_apply,TensorProduct.smul_tmul',
          smul_eq_mul,mul_one]
      rw [Submodule.subtype_apply,he]
      exact Submodule.smul_mem _ a (scalarSpan_mem _ _ x.prop)
    | add _ _ h₁ h₂ => rw [map_add];exact Submodule.add_mem _ h₁ h₂

theorem pencilInclude_rank (U : Submodule K L) :
    finrank F (scalarSpan F (pencilInclude K F L) U) = finrank K U := by
  rw [pencilInclude_span,Submodule.baseChange]
  have hi : Function.Injective (U.subtype.baseChange F) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ U.subtype_injective
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_baseChange]

variable {K F L}

theorem parameterMap_injective {u : F} (hu : Transcendental K u) :
    Function.Injective (parameterMap K F L u) := by
  obtain ⟨g,hg⟩ := (aeval u : K[X] →ₐ[K] F).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hu))
  have he (i : ℕ) : g (u^i) = X^i := by
    have h := LinearMap.congr_fun hg (X^i)
    simpa using h
  let pick (i : ℕ) := (TensorProduct.lid K L).toLinearMap.comp
    (((Polynomial.lcoeff K i).comp g).rTensor L)
  have select (p : L[X]) (i : ℕ) : pick i (parameterMap K F L u p) = p.coeff i := by
    rw [parameterMap_sum,map_sum]
    have ht (j : ℕ) :
        pick i ((u^j) ⊗ₜ[K] p.coeff j) = if i = j then p.coeff j else 0 := by
      simp [pick,he,coeff_X_pow,ite_smul]
    simp_rw [ht]
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i hi
      exact (coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi;omega)).symm
  intro p q hp
  ext i
  rw [← select,← select q,hp]


theorem parameterMap_cover {u : F} (hu : PencilFractions K u) (z : F ⊗[K] L) :
    ∃ a : F, a ≠ 0 ∧ ∃ p : L[X], parameterMap K F L u p = a • z := by
  have hz : z ∈ scalarSpan F (pencilInclude K F L) (⊤ : Submodule K L) := by
    rw [pencilInclude_span,Submodule.baseChange_top]
    exact Submodule.mem_top
  obtain ⟨q,hq,n,w,_,he⟩ := pencil_clear hu (f := (pencilInclude K F L).toLinearMap)
    (V := ⊤) hz
  refine ⟨aeval u q,hq,∑ i ∈ range n, monomial i (w i),?_⟩
  rw [map_sum]
  refine (sum_congr rfl fun i _ => ?_).trans he
  rw [parameterMap_monomial,AlgHom.toLinearMap_apply,pencilInclude,
    Algebra.TensorProduct.includeRight_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem parameterTensor_domain (L : Type*) [Field L] [Algebra K L] {u : F}
    (ht : Transcendental K u) (hu : PencilFractions K u) : IsDomain (F ⊗[K] L) := by
  have hi := parameterMap_injective (L := L) ht
  have : Nontrivial (F ⊗[K] L) := hi.nontrivial
  have : NoZeroDivisors (F ⊗[K] L) := by
    constructor
    intro z w he
    obtain ⟨a,ha,p,hp⟩ := parameterMap_cover hu z
    obtain ⟨b,hb,q,hq⟩ := parameterMap_cover hu w
    have h : p*q = 0 := by
      apply hi
      rw [map_mul,hp,hq,smul_mul_smul_comm,he,smul_zero,map_zero]
    rcases mul_eq_zero.mp h with h|h
    · left
      rw [h,map_zero,eq_comm,smul_eq_zero,or_iff_right ha] at hp
      exact hp
    · right
      rw [h,map_zero,eq_comm,smul_eq_zero,or_iff_right hb] at hq
      exact hq
  exact NoZeroDivisors.to_isDomain _

theorem parameterEquation_ne {u : F} (ht : Transcendental K u) {x : L} (hx : x ≠ 0) (y : L) :
    pencilEquation u (pencilInclude K F L) x y ≠ 0 := by
  have h : parameterMap K F L u (monomial 1 x - monomial 0 y) =
      pencilEquation u (pencilInclude K F L) x y := by
    rw [map_sub,parameterMap_monomial,parameterMap_monomial,pow_one,pow_zero,pencilEquation,
      pencilInclude,Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.includeRight_apply,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  intro he
  have h' : monomial 1 x - monomial 0 y = (0 : L[X]) :=
    parameterMap_injective ht (h.trans (he.trans (map_zero _).symm))
  have := congrArg (fun p : L[X] => p.coeff 1) h'
  simp [coeff_monomial,hx] at this

variable (K F L) [Algebra F L] [IsScalarTower K F L]

def pencilEval : F ⊗[K] L →ₐ[F] L :=
  Algebra.TensorProduct.lift (Algebra.ofId F L) (AlgHom.id K L) (fun _ _ => Commute.all _ _)

theorem pencilEval_include (x : L) : pencilEval K F L (pencilInclude K F L x) = x := by
  rw [pencilInclude,Algebra.TensorProduct.includeRight_apply,pencilEval,
    Algebra.TensorProduct.lift_tmul,map_one,one_mul,AlgHom.id_apply]

end
end Bogomolov
