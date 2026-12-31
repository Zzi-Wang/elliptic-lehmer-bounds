import Bogomolov.GeoTanTraceTransport
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Trace moments, multiplicities and the common characteristic polynomial
of a family of symmetric endomorphisms. -/
namespace Bogomolov
open Polynomial Module LinearMap
open scoped RealInnerProductSpace
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem polynomial_moment_eq {a : I → ℝ} {b : J → ℝ}
    (h : ∀ n : ℕ, ∑ i, (a i)^n = ∑ j, (b j)^n) (p : ℝ[X]) :
    ∑ i, p.eval (a i) = ∑ j, p.eval (b j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add,Finset.sum_add_distrib,hp,hq]
  | monomial n c => simp only [eval_monomial,← Finset.mul_sum,h n]

private theorem lagrange_count (a : I → ℝ) (s : Finset ℝ) (ha : ∀ i, a i ∈ s)
    (x : ℝ) (hx : x ∈ s) :
    ∑ i, (Lagrange.basis s _root_.id x).eval (a i) =
      ((Finset.univ.val.map a).count x : ℝ) := by
  have hi : Set.InjOn (_root_.id : ℝ → ℝ) s := Function.injective_id.injOn
  have he (i : I) : (Lagrange.basis s _root_.id x).eval (a i) = if x = a i then 1 else 0 := by
    split
    · rename_i h
      rw [← h]
      exact Lagrange.eval_basis_self hi hx
    · rename_i h
      exact Lagrange.eval_basis_of_ne (v := _root_.id) h (ha i)
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Multiset.count_map,← Finset.filter_val,Finset.card_val]

theorem eigen_multiset_of_moments {a : I → ℝ} {b : J → ℝ}
    (h : ∀ n : ℕ, ∑ i, (a i)^n = ∑ j, (b j)^n) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  ext x
  let s := insert x (Finset.univ.image a ∪ Finset.univ.image b)
  have hm : x ∈ s := Finset.mem_insert_self _ _
  have ha (i) : a i ∈ s := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  have hb (j) : b j ∈ s := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))
  have he := polynomial_moment_eq h (Lagrange.basis s _root_.id x)
  rw [lagrange_count a s ha x hm, lagrange_count b s hb x hm] at he
  exact_mod_cast he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S T : Module.End ℝ E}

theorem trace_symmetric_power (hs : S.IsSymmetric) (n : ℕ) :
    trace ℝ E (S^n) = ∑ i, (hs.eigenvalues rfl i)^n := by
  let b := hs.eigenvectorBasis rfl
  have he (i) (m : ℕ) : (S^m) (b i) = (hs.eigenvalues rfl i)^m • b i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hs.apply_eigenvectorBasis,smul_smul,pow_succ]
      rfl
  rw [trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one]

theorem charpoly_of_power_traces (hs : S.IsSymmetric) (ht : T.IsSymmetric)
    (h : ∀ n : ℕ, trace ℝ E (S^n) = trace ℝ E (T^n)) :
    S.charpoly = T.charpoly := by
  simp only [trace_symmetric_power hs,trace_symmetric_power ht] at h
  have he := eigen_multiset_of_moments h
  rw [hs.charpoly_eq rfl,ht.charpoly_eq rfl]
  have hp := congrArg (fun L : Multiset ℝ => (L.map fun a => X - C a).prod) he
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod_map_val,RCLike.ofReal_real_eq_id,
    id_eq] using hp

variable {R V : Type*} [Ring R] {F : V → R →+* Module.End ℝ E}
    {Q : V → Module.End ℝ E}

theorem GeoAmbientTrace.power_eq (h : GeoAmbientTrace F) {v w : V}
    {u : R} {c : ℝ} (hc : c ≠ 0) (hv : F v u = c • S) (hw : F w u = c • T) (n : ℕ) :
    trace ℝ E (S^n) = trace ℝ E (T^n) := by
  have hp := h.linear v w (u^n)
  rw [map_pow (F v),map_pow (F w),hv,hw,smul_pow,smul_pow,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at hp
  exact mul_left_cancel₀ (pow_ne_zero _ hc) hp

theorem simultaneous_charpoly (h : GeoAmbientTrace F) (h' : GeoWeightedTrace F Q)
    (hs : ∀ v, (Q v).IsSymmetric)
    (hr : ∀ v, ∃ (n : ℕ) (u : R), 0 < n ∧ F v u = (n:ℝ) • Q v) (v w : V) :
    (Q v).charpoly = (Q w).charpoly := by
  obtain ⟨n,u,hn,hu⟩ := hr v
  exact charpoly_of_power_traces (hs v) (hs w) (h.power_eq (Nat.cast_ne_zero.mpr hn.ne') hu
    (geo_simultaneous_transport h h' hs hr hu w))

end
end Bogomolov

