import Bogomolov.MetricLift
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Rigidity of lifts on an integral projective locus. A proportionality
factor between two tuples of the same degree without a common base point
acts linearly in high Veronese degree, so takes only finitely many
values. Its level sets are closed. This will fix all scalar ambiguities
by the value at the origin. -/

open MvPolynomial Set Module
namespace Bogomolov
noncomputable section

variable {I J F A : Type*} [Field F] {P : A → I → F} {d m n : ℕ} [Fintype I]

theorem metric_monomial_factor [Nonempty I] (h : Fintype.card I * m ≤ n)
    (u : Fin n → I) :
    ∃ (i : I) (s : Finset (Fin n)), s.card = m ∧ ∀ x : I → F,
      veronese n x u = x i ^ m * ∏ k ∈ sᶜ, x (u k) := by
  classical
  obtain ⟨i,hi⟩ := Fintype.exists_le_card_fiber_of_mul_le_card u
    (n := m) (by simpa using h)
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hi
  refine ⟨i,s,hc,fun x => ?_⟩
  have he : ∏ k ∈ s, x (u k) = x i ^ m := by
    rw [Finset.prod_congr rfl (g := fun _ => x i) (fun k hk =>
      congrArg x (Finset.mem_filter.mp (hs hk)).2),Finset.prod_const,hc]
  exact (Finset.prod_mul_prod_compl s (fun k => x (u k))).symm.trans (by rw [he])

theorem metric_veronese_action [Nonempty I] {c : A → F} (b : I → MvPolynomial I F)
    (hb : ∀ i, (b i).IsHomogeneous m)
    (he : ∀ x i, eval (P x) (b i) = c x * P x i ^ m)
    (h : Fintype.card I * m ≤ n) :
    ∃ T : Module.End F ((Fin n → I) → F), ∀ x,
      T (veronese n (P x)) = c x • veronese n (P x) := by
  classical
  have hm (u : Fin n → I) : ∃ p : MvPolynomial I F, p.IsHomogeneous n ∧
      ∀ x, eval (P x) p = c x * veronese n (P x) u := by
    obtain ⟨i,s,hs,hu⟩ := metric_monomial_factor (F := F) h u
    refine ⟨b i * ∏ k ∈ sᶜ, X (u k),?_,fun x => ?_⟩
    · have hq := IsHomogeneous.prod sᶜ (fun k => X (u k) : Fin n → MvPolynomial I F)
        (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)
      have hc : m + sᶜ.card = n := by
        have hl := Finset.card_le_univ s
        rw [Finset.card_compl,Fintype.card_fin]
        rw [Fintype.card_fin] at hl
        omega
      simpa [hc] using (hb i).mul hq
    · rw [map_mul,he,hu,map_prod,mul_assoc]
      simp only [eval_X]
  choose p hp hpe using hm
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  let T : Module.End F ((Fin n → I) → F) :=
    { toFun := fun y u => ∑ w, a (u,w) * y w
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm] }
  refine ⟨T,fun x => funext fun u => ?_⟩
  exact (ha (P x) u).trans (hpe u x)

variable [Fintype J] [IsAlgClosed F] {f g : J → MvPolynomial I F} {c : A → F}

theorem projective_ratio_finite (hn : ∀ x, P x ≠ 0) (hc : projectivelyClosed P)
    (hf : ∀ j, (f j).IsHomogeneous d) (hg : ∀ j, (g j).IsHomogeneous d)
    (hnz : ∀ x, (fun j => eval (P x) (g j)) ≠ 0)
    (he : ∀ x j, eval (P x) (f j) = c x * eval (P x) (g j)) :
    (range c).Finite := by
  rcases isEmpty_or_nonempty A with ha | ha
  · exact Set.finite_range c
  have : Nonempty I := (Function.ne_iff.mp (hn ha.some)).nonempty
  obtain ⟨m,q,hq,hq'⟩ := homogeneous_certificate hc g hg hnz
  let b (i : I) := ∑ j, q (i,j) * f j
  have hb (i : I) : (b i).IsHomogeneous (m+d) :=
    IsHomogeneous.sum _ _ _ fun j _ => (hq (i,j)).mul (hf j)
  have heb (x : A) (i : I) : eval (P x) (b i) = c x * P x i ^ (m+d) := by
    rw [← hq' x i,Finset.mul_sum]
    unfold b
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,he,mul_left_comm]
  obtain ⟨T,hT⟩ := metric_veronese_action b hb heb (le_refl _)
  apply T.finite_hasEigenvalue.subset
  rintro _ ⟨x,rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hT x),veronese_ne _ (hn x)⟩

theorem projective_ratio_constant (hn : ∀ x, P x ≠ 0) (hc : projectivelyClosed P)
    (hi : @IsIrreducible A (zariski P) univ)
    (hf : ∀ j, (f j).IsHomogeneous d) (hg : ∀ j, (g j).IsHomogeneous d)
    (hnz : ∀ x, (fun j => eval (P x) (g j)) ≠ 0)
    (he : ∀ x j, eval (P x) (f j) = c x * eval (P x) (g j)) :
    ∀ x y, c x = c y := by
  classical
  let _ := zariski P
  have h := projective_ratio_finite hn hc hf hg hnz he
  let L (a : F) := {x | c x = a}
  have hl (a : F) : IsClosed (L a) := by
    rw [← isOpen_compl_iff]
    intro x hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hnz x)
    have hja : eval (P x) (g j) ≠ 0 := hj
    refine ⟨d,f j - C a * g j,(hf j).sub ((hg j).C_mul a),?_,fun y hy => ?_⟩
    · rw [map_sub,map_mul,eval_C,he,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hx) hja
    · rw [map_sub,map_mul,eval_C,he,← sub_mul] at hy
      exact sub_ne_zero.mp (left_ne_zero_of_mul hy)
  obtain ⟨s,hs,hs'⟩ := isIrreducible_iff_sUnion_isClosed.mp hi (h.toFinset.image L)
    (fun _ hz => by obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz; exact hl a)
    (fun x _ => ⟨L (c x),Finset.mem_image.mpr
      ⟨c x,h.mem_toFinset.mpr (mem_range_self x),rfl⟩,rfl⟩)
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
  exact fun x y => (show c x = a from hs' (mem_univ x)).trans
    (show c y = a from hs' (mem_univ y)).symm


/-- Equality at one point fixes the scalar on an integral projective
locus once the degrees on the two sides agree. -/
theorem projective_rigidity (hn : ∀ x, P x ≠ 0) (hc : projectivelyClosed P)
    (hi : @IsIrreducible A (zariski P) univ)
    (hf : ∀ j, (f j).IsHomogeneous d) (hg : ∀ j, (g j).IsHomogeneous d)
    (hnz : ∀ x, (fun j => eval (P x) (g j)) ≠ 0)
    (he : ∀ x, ∃ c : F, (fun j => eval (P x) (f j)) = c • (fun j => eval (P x) (g j)))
    (x₀ : A) (h₀ : ∀ j, eval (P x₀) (f j) = eval (P x₀) (g j)) :
    ∀ x j, eval (P x) (f j) = eval (P x) (g j) := by
  choose c h using he
  have e (x : A) (j : J) : eval (P x) (f j) = c x * eval (P x) (g j) := congrFun (h x) j
  have h₁ : c x₀ = 1 := (smul_left_inj (hnz x₀)).mp
    ((h x₀).symm.trans ((funext h₀).trans (one_smul _ _).symm))
  intro x j
  rw [e,projective_ratio_constant hn hc hi hf hg hnz e x x₀,h₁,one_mul]

end
end Bogomolov
