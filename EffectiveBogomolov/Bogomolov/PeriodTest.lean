import Bogomolov.RationalTest
import Bogomolov.ArchTransport

/-! The invariant alternating form on the period lattice supplies a
rational separating system for pullbacks of the polarization. -/
namespace Bogomolov
open Module Set NumberField
open scoped RealInnerProductSpace
noncomputable section
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

def polarizationGram (T : Module.End ℝ E) := LinearMap.adjoint T * T

theorem polarizationGram_inner (T : Module.End ℝ E) (x y : E) :
    ⟪x,polarizationGram T y⟫ = ⟪T x,T y⟫ := by
  exact LinearMap.adjoint_inner_right T _ _

def periodTest (b : Basis ι ℝ E) (J : E ≃ₗᵢ[ℝ] E) (ij : ι × ι) :
    Module.End ℝ E →ₗ[ℝ] ℝ where
  toFun T := ⟪J (b ij.1),T (b ij.2)⟫
  map_add' _ _ := by rw [LinearMap.add_apply,inner_add_right]
  map_smul' _ _ := by rw [LinearMap.smul_apply,real_inner_smul_right,RingHom.id_apply,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem periodTest_zero (b : Basis ι ℝ E) (J : E ≃ₗᵢ[ℝ] E)
    (T : Module.End ℝ E) (h : ∀ ij, periodTest b J ij T = 0) : T = 0 := by
  apply b.ext
  intro j
  have hz (x : E) : ⟪J x,T (b j)⟫ = 0 := by
    rw [← b.sum_repr x,map_sum,sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,real_inner_smul_left,show ⟪J (b i),T (b j)⟫ = 0 from h (i,j),mul_zero]
  have hu := hz (J.symm (T (b j)))
  rw [J.apply_symm_apply,inner_self_eq_zero] at hu
  exact hu

theorem periodTest_integral {T : Type u} [One T] (ρ : T → Module.End ℝ E)
    (b : Basis ι ℝ E) (J : E ≃ₗᵢ[ℝ] E)
    (hc : ∀ t x, ρ t (J x) = J (ρ t x))
    (hi : ∀ t i j, ∃ n : ℤ, ⟪J (ρ t (b i)),ρ t (b j)⟫ = (n:ℝ)) (h : T → ℝ)
    (he : FamilyBalance (fun t => polarizationGram (ρ t)) h) :
    ∃ L : Module.End ℝ E →ₗ[ℝ] ℝ, ∀ t, L (polarizationGram (ρ t)) = h t := by
  refine he.functional (periodTest b J) ?_ (fun _ _ => periodTest_zero b J _)
  rintro ⟨i,j⟩ t
  obtain ⟨n,hn⟩ := hi t i j
  refine ⟨n,?_⟩
  change ⟪J (b i),polarizationGram (ρ t) (b j)⟫ = _
  rw [polarizationGram_inner,hc,hn,Rat.cast_intCast]

end
end Bogomolov

