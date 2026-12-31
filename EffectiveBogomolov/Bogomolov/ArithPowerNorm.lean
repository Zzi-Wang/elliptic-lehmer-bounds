import Bogomolov.ArithPowerDominance
import Bogomolov.MetricJensen

/-! Archimedean estimates uniform over all coefficient phases.
Only the weighted coordinate lengths enter the exceptional set. -/
namespace Bogomolov
open Set MvPolynomial Filter
noncomputable section

variable {I A F : Type*} [Fintype I] [Field F]
    {P : A → I → F} {S T : Set A} {n : ℕ}
    (f : ArithPowerCut P S T n) (τ : F →+* ℂ) (z : I → ℂ)

theorem ArithPowerCut.norm_coeff (t : ArithPowerIndex I) :
    ‖τ (f.coeff t)‖ = (arithPowerWeight I t:ℝ) := by
  obtain ⟨u,⟨m,hm,hu⟩,hc⟩ := f.phase t
  have h : ‖τ u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow,hu,map_one]) hm.ne'
  rw [← hc,map_mul,map_natCast,norm_mul,Complex.norm_natCast,h,mul_one]

def ArithPowerCut.term (t : ArithPowerIndex I) :=
  τ (f.coeff t) * (z (geoPolarIndex I t).1 * z (geoPolarIndex I t).2^(n^2))

theorem ArithPowerCut.eval_map :
    eval z (MvPolynomial.map τ f.p) = ∑ t, f.term τ z t := by
  simp [f.formula,geoCombination,geoPolarForms,MvPolynomial.smul_eq_C_mul,term]

theorem ArithPowerCut.term_norm (b : ℝ) (t : ArithPowerIndex I) :
    ‖f.term τ z t‖ * b^(n^2+1) = arithPowerTerm (fun i => ‖z i‖ * b) n t := by
  rw [term,norm_mul,norm_mul,norm_pow,f.norm_coeff,arithPowerTerm,mul_pow,pow_succ b (n^2)]
  ring

theorem arith_power_triangle (v : ArithPowerIndex I → ℂ) (t : ArithPowerIndex I)
    {b L : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ L) (he : ∀ u, u ≠ t → ‖v u‖ * b ≤ L) :
    ‖v t‖ * b ≤ ‖∑ u, v u‖ * b + Fintype.card (I × I) * L := by
  let F := (Finset.univ : Finset (ArithPowerIndex I)).erase t
  have h : ‖v t‖ ≤ ‖∑ u, v u‖ + ‖∑ u ∈ F, v u‖ := by
    have h₁ : (∑ u, v u) - ∑ u ∈ F, v u = v t := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),add_sub_cancel_left]
    exact h₁ ▸ norm_sub_le (∑ u, v u) (∑ u ∈ F, v u)
  apply (mul_le_mul_of_nonneg_right h hb).trans
  rw [add_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (norm_sum_le F v) hb).trans
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul F _ L (fun u hu => he u (Finset.mem_erase.mp hu).1)).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

theorem arith_power_dominate {v : ArithPowerIndex I → ℂ} {b : ℝ} {w : I → ℝ}
    (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) (he : ∀ u, ‖v u‖ * b = arithPowerTerm w n u)
    (h : ArithPowerGood w n) (i : I) : w i ^ (n^2+1) ≤ ‖∑ u, v u‖ * b := by
  obtain ⟨t,ht,hm,hg⟩ := h
  let M := w (geoPolarIndex I t).2
  let L := (arithPowerBase I:ℝ)^t.val * M^(n^2+1)
  have hM : 0 ≤ M := hw _
  have hL : 0 ≤ L := by unfold L; positivity
  have h₀ := arith_power_triangle v t hb hL fun u hu => (he u).trans_le (hg u hu)
  have eq : ‖v t‖ * b = (Fintype.card (I × I) + 1:ℝ) * L := by
    rw [he,arithPowerTerm_diag ht,pow_succ' _ t.val,mul_assoc]
    simp only [L,M,arithPowerBase,Nat.cast_add,Nat.cast_one]
  have h₁ : w i ^ (n^2+1) ≤ L := (pow_le_pow_left₀ (hw i) (hm i) _).trans
    (le_mul_of_one_le_left (pow_nonneg hM _) (one_le_pow₀ (arithPowerBase_one_le I)))
  rw [eq,add_mul,one_mul] at h₀
  exact h₁.trans (le_of_add_le_add_left (h₀.trans_eq (add_comm _ _)))

def arithPowerLength (I : Type*) [Fintype I] : ℝ :=
  ∑ t : ArithPowerIndex I, (arithPowerWeight I t:ℝ)

theorem ArithPowerCut.upper {b : ℝ} (hb : 0 ≤ b) :
    ‖eval z (MvPolynomial.map τ f.p)‖ * b^(n^2+1) ≤
      arithPowerLength I * (coordNorm complexValue z * b)^(n^2+1) := by
  rw [f.eval_map]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hb _)).trans ?_
  rw [Finset.sum_mul,arithPowerLength,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [f.term_norm]
  exact arithPowerTerm_le (fun i => mul_nonneg (norm_nonneg _) hb)
    (fun i => mul_le_mul_of_nonneg_right (Finite.le_ciSup_of_le i le_rfl) hb) n t

theorem ArithPowerCut.lower {b : ℝ} (hb : 0 ≤ b)
    (hg : ArithPowerGood (fun i => ‖z i‖ * b) n) :
    (coordNorm complexValue z * b)^(n^2+1) ≤ ‖eval z (MvPolynomial.map τ f.p)‖ * b^(n^2+1) := by
  have _ : Nonempty I := ⟨(geoPolarIndex I hg.choose).1⟩
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun j => complexValue (z j))
  rw [f.eval_map,coordNorm,← hi]
  exact arith_power_dominate (pow_nonneg hb _)
    (fun i => mul_nonneg (norm_nonneg _) hb) (f.term_norm τ z b) hg i

end
end Bogomolov
