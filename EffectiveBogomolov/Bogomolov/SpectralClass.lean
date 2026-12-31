import Bogomolov.MixedPower
import Bogomolov.SpectralPolynomial
import Bogomolov.VolumePencil
namespace Bogomolov
open Module Polynomial Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
  [Fintype ι] (b : OrthonormalBasis ι ℝ E) (q : ι → ℝ)

theorem diagonal_quadratic (T : Module.End ℝ E) (h : ∀ i, T (b i) = q i • b i) (x : E) :
    ⟪x,T x⟫ = ∑ i, q i * ⟪b i,x⟫^2 := by
  have he := congrArg T (b.sum_repr x)
  rw [← he,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,b.repr_apply_apply,h,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x (b i)]
  ring

theorem diagonal_positive (T : Module.End ℝ E) (h : ∀ i, T (b i) = q i • b i)
    (hq : ∀ i, 0 < q i) (x : E) (hx : x ≠ 0) : 0 < ⟪x,T x⟫ := by
  have hn : ∃ i, ⟪b i,x⟫ ≠ 0 := by
    by_contra! he
    apply hx
    have h1 := b.sum_repr x
    simpa [b.repr_apply_apply,he] using h1.symm
  obtain ⟨i,hi⟩ := hn
  rw [diagonal_quadratic b q T h]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hq j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hq i) (sq_pos_of_ne_zero hi)⟩

variable {L : Type*} [AddCommGroup L] [Module ℚ L] (S : ℕ → L)

def classCombination {N : ℕ} (a : Fin N → ℚ) : L := ∑ i, a i • S i.val

theorem rational_image {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : L →+ M) (a : ℚ) (x : L) :
    f (a • x) = (a:ℝ) • f x := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ ℝ)
  exact map_rat_smul f a x

theorem classCombination_image {N : ℕ} (a : Fin N → ℚ)
    (T : Module.End ℝ E) (f : L →+ Module.End ℝ E) (hS : ∀ n, f (S n) = T^n) :
    f (classCombination S a) = aeval T (polyOf (castVector a)) := by
  unfold classCombination polyOf castVector
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rational_image,hS,map_mul,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul]

theorem classCombination_positive {N : ℕ} (a : Fin N → ℚ)
    (T : Module.End ℝ E) (f : L →+ Module.End ℝ E) (hS : ∀ n, f (S n) = T^n)
    (ht : ∀ i, T (b i) = q i • b i)
    (h : ∀ i, (polyOf (castVector a)).eval (q i) ∈ Ioo (0:ℝ) 1)
    (x : E) (hx : x ≠ 0) :
    0 < ⟪x,f (classCombination S a) x⟫ ∧ 0 < ⟪x,f (S 0 - classCombination S a) x⟫ := by
  rw [map_sub,hS,pow_zero,classCombination_image S a T f hS]
  have he (i : ι) := Module.End.aeval_apply_of_mem_apply_eq_smul (ht i)
    (p := polyOf (castVector a))
  constructor
  · exact diagonal_positive b _ _ he (fun i => (h i).1) x hx
  · apply diagonal_positive b (fun i => 1 - (polyOf (castVector a)).eval (q i)) _ _
      (fun i => sub_pos.mpr (h i).2) x hx
    intro i
    rw [LinearMap.sub_apply,he,sub_smul,one_smul]
    rfl


theorem simultaneous_class_approx {V : Type*} (b' : V → OrthonormalBasis ι ℝ E)
    (T : V → Module.End ℝ E) (f : V → L →+ Module.End ℝ E)
    (hS : ∀ v n, f v (S n) = T v^n)
    (ht : ∀ v i, T v (b' v i) = q i • b' v i) (i : ι) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : ℕ → Fin N → ℚ),
      polyOf c = projectorPolynomial q i ∧
      Tendsto (fun n => castVector (a n)) atTop (𝓝 c) ∧
      (∀ n v x, x ≠ 0 → 0 < ⟪x,f v (classCombination S (a n)) x⟫ ∧
        0 < ⟪x,f v (S 0 - classCombination S (a n)) x⟫) ∧
      ∀ v x, Tendsto (fun n => f v (classCombination S (a n)) x) atTop
        (𝓝 ((aeval (T v) (projectorPolynomial q i)) x)) := by
  obtain ⟨N,c,a,hc,ha,hp,-⟩ := rational_spectral_approx q i
  refine ⟨N,c,a,hc,ha,fun n v =>
    classCombination_positive (b' v) q S (a n) (T v) (f v) (hS v) (ht v) (hp n),?_⟩
  intro v x
  have h (j : ι) : Tendsto (fun n => f v (classCombination S (a n)) (b' v j)) atTop
      (𝓝 ((aeval (T v) (projectorPolynomial q i)) (b' v j))) := by
    simp_rw [fun n => classCombination_image S (a n) (T v) (f v) (hS v),
      Module.End.aeval_apply_of_mem_apply_eq_smul (ht v j),← hc]
    exact (((polyOf_continuous _ (q j)).continuousAt.tendsto.comp ha).smul_const _)
  have hh := tendsto_finsetSum Finset.univ (fun j _ => (h j).const_smul ((b' v).repr x j))
  simp only [← map_smul,← map_sum,(b' v).sum_repr] at hh
  exact hh

end
end Bogomolov
