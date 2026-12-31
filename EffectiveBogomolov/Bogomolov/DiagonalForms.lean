import Bogomolov.Biforms
import Bogomolov.HilbertRank
import Bogomolov.LeadingTerm
import Bogomolov.ArithLeading

/-! Comparing global sections with projective degrees via the diagonal
embedding into a product. Only an arithmetic progression of degrees is
needed for the leading term. -/
namespace Bogomolov
open Filter MvPolynomial Module
noncomputable section
variable {I F A : Type*} [Field F] [Fintype I]

theorem biform_diagonal {d e : ℕ} {G : MvPolynomial (I ⊕ I) F}
    (hG : G.IsWeightedHomogeneous (biWeight I I) (d,e)) :
    ∃ H : MvPolynomial I F, H.IsHomogeneous (d+e) ∧
      ∀ x : I → F, eval (Sum.elim x x) G = eval x H := by
  classical
  have aux (m : G.support) :
      ∃ H : MvPolynomial I F, H.IsHomogeneous (d+e) ∧ ∀ x : I → F,
        eval (Sum.elim x x) (monomial m.val (G.coeff m.val)) = eval x H := by
    obtain ⟨u,v,h⟩ := ordered_bimonomial (F := F) m.val (hG (mem_support_iff.mp m.prop))
    refine ⟨C (G.coeff m.val) * (tensorForm u * tensorForm v),
      ((tensorForm_hom _).mul (tensorForm_hom _)).C_mul _,fun x => ?_⟩
    rw [h,map_mul,eval_C,map_mul,eval_tensorForm,eval_tensorForm]
  choose H hH hh using aux
  refine ⟨∑ m, H m, IsHomogeneous.sum _ _ _ (fun m _ => hH m),fun x => ?_⟩
  conv_lhs => rw [G.as_sum]
  rw [map_sum,map_sum,← Finset.sum_attach]
  exact Finset.sum_congr rfl fun m _ => hh m x

omit [Fintype I] in
theorem block_tensor {d : ℕ} (u : Fin d → I) (s : I → I ⊕ I)
    {a : ℕ × ℕ} (ha : ∀ i, biWeight I I (s i) = a) :
    (tensorForm (s ∘ u) : MvPolynomial _ F).IsWeightedHomogeneous
      (biWeight I I) (d • a) := by
  have h := IsWeightedHomogeneous.prod (R := F) Finset.univ (fun i => X (s (u i)))
    (fun _ => a) (w := biWeight I I) (fun i _ => by
      simpa only [ha] using isWeightedHomogeneous_X (R := F) (biWeight I I) (s (u i)))
  simpa [tensorForm] using h

theorem diagonal_lift (d e : ℕ) {H : MvPolynomial I F} (hh : H.IsHomogeneous (d+e)) :
    ∃ G : MvPolynomial (I ⊕ I) F, G.IsWeightedHomogeneous (biWeight I I) (d,e) ∧
      ∀ x, eval (Sum.elim x x) G = eval x H := by
  obtain ⟨a,ha⟩ := homogeneous_tensor hh
  let G (u : Fin (d+e) → I) : MvPolynomial (I ⊕ I) F :=
    C (a u) * (tensorForm (Sum.inl ∘ u ∘ Fin.castAdd e) *
      tensorForm (Sum.inr ∘ u ∘ Fin.natAdd d))
  refine ⟨∑ u, G u,IsWeightedHomogeneous.sum _ _ _ (fun u _ => ?_),fun x => ?_⟩
  · have he : (d • ((1:ℕ),(0:ℕ)) + e • ((0:ℕ),(1:ℕ))) = (d,e) := by ext <;> simp
    have hm := ((block_tensor (F := F) (u ∘ Fin.castAdd e) Sum.inl
      (a := (1,0)) (fun _ => rfl)).mul
       (block_tensor (u ∘ Fin.natAdd d) Sum.inr (a := (0,1)) (fun _ => rfl))).C_mul (a u)
    rw [he] at hm
    exact hm
  · rw [ha,map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [G,eval_tensorForm,veronese,Fin.prod_univ_add]


theorem hilbert_restriction (P : A → I → F) (S : Set A) (n : ℕ) :
    hilbert (locusIdeal P S) n = (finrank F (LinearMap.range (restrictForms P S n)) : ℤ) := by
  have : Module.Finite F (homogeneousSubmodule I F n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have ha := (restrictForms P S n).finrank_range_add_finrank_ker
  rw [hilbert,← restrict_ker,Submodule.finrank_map_subtype_eq]
  omega

def diagonalEvals (P : A → I → F) (S : Set A) (d e : ℕ) : Set (S → F) :=
  {f | ∃ G : MvPolynomial (I ⊕ I) F, G.IsWeightedHomogeneous (biWeight I I) (d,e) ∧
    ∀ x : S, eval (Sum.elim (P x) (P x)) G = f x}

theorem diagonal_range (P : A → I → F) (S : Set A) (d e : ℕ) :
    diagonalEvals P S d e = (LinearMap.range (restrictForms P S (d+e)) : Set (S → F)) := by
  ext f
  constructor
  · rintro ⟨G,hG,hf⟩
    obtain ⟨H,hH,he⟩ := biform_diagonal hG
    refine ⟨⟨H,hH⟩,funext fun x => ?_⟩
    rw [restrictForms_apply,← hf,he]
  · rintro ⟨H,rfl⟩
    obtain ⟨G,hG,he⟩ := diagonal_lift d e (show H.val.IsHomogeneous (d+e) from H.prop)
    exact ⟨G,hG,fun x => (he _).trans (restrictForms_apply P S (d+e) H x).symm⟩

theorem diagonal_dimension {W : Type*} [AddCommGroup W] [Module F W]
    (P : A → I → F) (S : Set A) (d e : ℕ)
    (v : W →ₗ[F] S → F) (hv : Function.Injective v)
    (h : Set.range v = diagonalEvals P S d e) :
    hilbert (locusIdeal P S) (d+e) = (finrank F W : ℤ) := by
  rw [diagonal_range] at h
  have he : LinearMap.range v = LinearMap.range (restrictForms P S (d+e)) :=
    SetLike.coe_injective h
  rw [hilbert_restriction,← he,LinearMap.finrank_range_of_inj hv]

theorem dilate_top_difference {f g : ℕ → ℤ} {d q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {a b : ℤ} (hf : ∀ᶠ n in atTop, diff d f n = a) (hg : ∀ᶠ n in atTop, diff d g n = b)
    (he : ∀ᶠ n in atTop, f (q*n) = g (k*(q*n))) : a = (k:ℤ)^d * b := by
  have h1 : ∀ᶠ n in atTop, diff d (fun n => f (q*n)) n = (q:ℤ)^d*a := by
    simpa using arith_diff_dilate hf q hq 0
  have h2 : ∀ᶠ n in atTop, diff d (fun n => g (k*(q*n))) n = (q:ℤ)^d*((k:ℤ)^d*b) := by
    simpa using arith_diff_dilate (arith_diff_dilate hg k hk 0) q hq 0
  have h3 := arith_diff_congr (f := fun n => f (q*n)) (g := fun n => g (k*(q*n))) he d
  obtain ⟨n,hn,hn',hn''⟩ := (h1.and (h2.and h3)).exists
  exact mul_left_cancel₀ (pow_ne_zero d (by positivity : (q:ℤ) ≠ 0))
    (hn.symm.trans (hn''.trans hn'))


theorem degree_from_subsequence (P : A → I → F) (S : Set A)
    {d q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hd : dimension P S = d)
    {b : ℤ} {g : ℕ → ℤ} {p : Polynomial ℚ} (hp : p.degree < (d:WithBot ℕ))
    (hg : ∀ᶠ n : ℕ in atTop, (g n : ℚ) =
      (b:ℚ) / d.factorial * (n:ℚ)^d + p.eval (n:ℚ))
    (he : ∀ᶠ n in atTop, hilbert (locusIdeal P S) (q*n) = g (k*(q*n))) :
    projectiveDegree P S = (k:ℤ)^d*b := by
  have ht := (hilbert_numerical (locus_homogeneous P S)).degree
  unfold dimension at hd
  rw [hd] at ht
  exact dilate_top_difference hq hk ht (eventual_top_difference hp hg) he

theorem normalized_degree_from_subsequence (P : A → I → F) (S : Set A)
    {d q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hd : dimension P S = d)
    {b : ℤ} {g : ℕ → ℤ} {p : Polynomial ℚ} (hp : p.degree < (d:WithBot ℕ))
    (hg : ∀ᶠ n : ℕ in atTop, (g n : ℚ) =
      (b:ℚ) / d.factorial * (n:ℚ)^d + p.eval (n:ℚ))
    (he : ∀ᶠ n in atTop, hilbert (locusIdeal P S) (q*n) = g (k*(q*n))) (m : ℕ) :
    geomDegree P (k*m) S = (b:ℝ) / (m:ℝ)^d := by
  rw [geomDegree,degree_from_subsequence P S hq hk hd hp hg he,hd,Nat.cast_mul,
    mul_pow,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    mul_div_mul_left _ _ (pow_ne_zero _ (by positivity : (k:ℝ) ≠ 0))]

end
end Bogomolov
