import Bogomolov.MetricCone

/-! A homogeneous map without base points has bounded local logarithmic
error on the whole cone after arbitrary field extension. A certificate
over the original field gives the lower bound even at new points. -/

open MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J K L A : Type*} [Fintype I] [Fintype J] [Field K] [Field L]
    {m d : ℕ} {P : A → I → K} {p : J → MvPolynomial I K}

def formsEval (p : J → MvPolynomial I K) (x : I → K) := fun j => eval x (p j)

omit [Fintype I] [Fintype J] in
theorem formsEval_map (σ : K →+* L) (p : J → MvPolynomial I K) (x : I → K) :
    formsEval (MvPolynomial.map σ ∘ p) (σ ∘ x) = σ ∘ formsEval p x :=
  funext fun j => (map_eval σ x (p j)).symm

omit [Fintype I] [Fintype J] in
theorem formsEval_scale (hp : ∀ j, (p j).IsHomogeneous d) (c : K) (x : I → K) :
    formsEval p (c • x) = (c^d) • formsEval p x :=
  funext fun j => (hp j).eval_smul c x

theorem forms_certificate_extension [IsAlgClosed K] (hc : projectivelyClosed P)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (σ : K →+* L) :
    ∃ m, ∃ q : I × J → MvPolynomial I L, (∀ u, (q u).IsHomogeneous m) ∧
      ∀ x ∈ metricCone (fun a => σ ∘ P a), ∀ i,
        ∑ j, formsEval q x (i,j) * formsEval (MvPolynomial.map σ ∘ p) x j = x i ^ (m+d) := by
  obtain ⟨m,q,hq,he⟩ := homogeneous_certificate hc p hp hn
  let p' := MvPolynomial.map σ ∘ p
  let q' := MvPolynomial.map σ ∘ q
  refine ⟨m,q',fun u => (hq u).map σ,fun x hx i => ?_⟩
  let b := ∑ j, q' (i,j) * p' j
  have hb : b.IsHomogeneous (m+d) :=
    IsHomogeneous.sum _ _ _ (fun j _ => ((hq (i,j)).map σ).mul ((hp j).map σ))
  have h (z : I → L) : eval z b = ∑ j, formsEval q' z (i,j) * formsEval p' z j := by
    simp [b,formsEval]
  change (∑ j, formsEval q' x (i,j) * formsEval p' x j) = _
  rw [← h,← show eval x (X i) = x i from eval_X i,← map_pow]
  refine metricCone_eval hx hb (isHomogeneous_X_pow _ _) fun a => ?_
  rw [h,map_pow,eval_X]
  unfold p' q'
  rw [formsEval_map,formsEval_map]
  simpa only [Function.comp_apply,formsEval,map_sum,map_mul,map_pow] using congrArg σ (he a i)

omit [Fintype I] in
theorem forms_nonzero {q : I × J → MvPolynomial I K} {x : I → K}
    (hx : x ≠ 0) (he : ∀ i, ∑ j, formsEval q x (i,j) * formsEval p x j = x i ^ m) :
    formsEval p x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  intro h
  apply pow_ne_zero m hi
  rw [← he]
  simp [h]

variable (v : AbsoluteValue K ℝ)

theorem forms_norm_bound (hp : ∀ j, (p j).IsHomogeneous d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, coordNorm v (formsEval p x) ≤ C * coordNorm v x ^ d := by
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  exact ⟨max 1 (Nat.card (Fin d → I) * coordNorm v a),lt_of_lt_of_le zero_lt_one
    (le_max_left _ _),fun x => by
      rw [show formsEval p x = homogeneousEval a x from (funext (ha x)).symm]
      exact (coordNorm_eval_bound v a x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (coordNorm_nonneg v x) _))⟩

theorem forms_log_bound (hp : ∀ j, (p j).IsHomogeneous d)
    {q : I × J → MvPolynomial I K} (hq : ∀ u, (q u).IsHomogeneous m) :
    ∃ C : ℝ, ∀ x : I → K, x ≠ 0 →
      (∀ i, ∑ j, formsEval q x (i,j) * formsEval p x j = x i ^ (m+d)) →
      |coordLog v (formsEval p x) - d * coordLog v x| ≤ C := by
  obtain ⟨U,hu,hU⟩ := forms_norm_bound v hp
  obtain ⟨V,hv,hV⟩ := forms_norm_bound v hq
  let B := (Nat.card J:ℝ) * V + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨max (Real.log U) (Real.log B),fun x hx he => ?_⟩
  have hx' := coordNorm_pos v hx
  have hy := coordNorm_pos v (forms_nonzero hx he)
  have hlow : coordNorm v x ^ d ≤ B * coordNorm v (formsEval p x) := by
    have hi : x ^ (m+d) = fun i => ∑ j, formsEval q x (i,j) * formsEval p x j :=
      funext fun i => (he i).symm
    have h1 : coordNorm v x ^ (m+d) ≤ (Nat.card J:ℝ) *
        coordNorm v (formsEval q x) * coordNorm v (formsEval p x) := by
      rw [← coordNorm_power v hx,hi]
      exact v.iSup_abv_linearMap_apply_le _ _
    apply le_of_mul_le_mul_left _ (pow_pos hx' m)
    rw [← pow_add]
    apply h1.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV x)
      (Nat.cast_nonneg (α := ℝ) (Nat.card J))) hy.le).trans
    rw [← mul_assoc (Nat.card J:ℝ)]
    have hb' : (Nat.card J:ℝ) * V ≤ B := le_add_of_nonneg_right zero_le_one
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb'
      (pow_nonneg hx'.le _)) hy.le).trans
    exact le_of_eq (by ring)
  have h1 := Real.log_le_log hy (hU x)
  have h2 := Real.log_le_log (pow_pos hx' d) hlow
  rw [Real.log_mul hu.ne' (pow_ne_zero _ hx'.ne'),Real.log_pow] at h1
  rw [Real.log_mul hb.ne' hy.ne',Real.log_pow] at h2
  unfold coordLog
  rw [abs_le]
  constructor <;> linarith [le_max_left (Real.log U) (Real.log B),
    le_max_right (Real.log U) (Real.log B)]


theorem forms_extension_bound [IsAlgClosed K] (hc : projectivelyClosed P)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (σ : K →+* L) (w : AbsoluteValue L ℝ) :
    ∃ C : ℝ, ∀ x ∈ metricCone (fun a => σ ∘ P a),
      formsEval (MvPolynomial.map σ ∘ p) x ≠ 0 ∧
      |coordLog w (formsEval (MvPolynomial.map σ ∘ p) x) - d * coordLog w x| ≤ C := by
  obtain ⟨m,q,hq,he⟩ := forms_certificate_extension hc hp hn σ
  obtain ⟨C,hC⟩ := forms_log_bound w (p := MvPolynomial.map σ ∘ p)
    (fun j => (hp j).map σ) hq
  exact ⟨C,fun x hx => ⟨forms_nonzero hx.1 (he x hx),hC x hx.1 (he x hx)⟩⟩

end
end Bogomolov
