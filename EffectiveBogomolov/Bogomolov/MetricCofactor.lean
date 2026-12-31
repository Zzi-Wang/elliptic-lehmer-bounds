import Bogomolov.MetricPeriodic

/-! The cofactor divergence identity in complex directions. Swapping
the active row and the differentiated row reverses the permutation
sign and leaves the mixed partial unchanged. -/

open Matrix Equiv
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {Γ : AddSubgroup E} {f : E → ℂ}
    (a b : ι → E) (A : ι → ι → E → ℂ)

def metricClosedRows (a b : ι → E) (A : ι → ι → E → ℂ) : Prop :=
  ∀ i j k x, metricPartial (a j) (b j) (A i k) x = metricPartial (a k) (b k) (A i j) x

def metricCofactor (i : ι) (σ : Equiv.Perm ι) (x : E) :=
  ∏ k ∈ Finset.univ.erase i, A k (σ k) x

def metricMatrixAt (x : E) := Matrix.of fun i j => A i j x

def metricRow (a b : ι → E) (f : E → ℂ) (x : E) := fun j => metricPartial (a j) (b j) f x

def metricSign (σ : Equiv.Perm ι) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem metricSign_swap (σ : Equiv.Perm ι) {i j : ι} (h : i ≠ j) :
    metricSign (σ * Equiv.swap i j) = -metricSign σ := by
  simp [metricSign,Perm.sign_mul,Perm.sign_swap h]

theorem metric_signed_cancel {i j : ι} (h : i ≠ j) (u : Equiv.Perm ι → ℂ)
    (he : ∀ σ, u (σ * Equiv.swap i j) = u σ) : ∑ σ, metricSign σ * u σ = 0 := by
  have hh := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => metricSign σ * u σ)
  change (∑ σ, metricSign (σ * Equiv.swap i j) * u (σ * Equiv.swap i j)) = _ at hh
  simp_rw [fun σ => metricSign_swap σ h,he,neg_mul,Finset.sum_neg_distrib] at hh
  linear_combination -hh / 2

theorem metricCofactor_periodic (hA : ∀ i j, MetricPeriodic Γ (A i j))
    (i : ι) (σ : Equiv.Perm ι) : MetricPeriodic Γ (metricCofactor A i σ) :=
  MetricPeriodic.prod _ fun k _ => hA k (σ k)

theorem metric_cofactor_divergence (hA : ∀ i j, MetricPeriodic Γ (A i j))
    (hc : metricClosedRows a b A) (i : ι) (x : E) :
    (∑ σ : Equiv.Perm ι, metricSign σ *
      metricPartial (a (σ i)) (b (σ i)) (metricCofactor A i σ) x) = 0 := by
  have he (σ : Equiv.Perm ι) :
      metricPartial (a (σ i)) (b (σ i)) (metricCofactor A i σ) x =
      ∑ j ∈ Finset.univ.erase i,
        metricPartial (a (σ i)) (b (σ i)) (A j (σ j)) x *
          ∏ k ∈ (Finset.univ.erase i).erase j, A k (σ k) x :=
    metricPartial_prod _ _ _ (fun k _ => hA k (σ k)) x
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hij := (Finset.mem_erase.mp hj).1.symm
  apply metric_signed_cancel hij
  intro σ
  simp only [Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [hc j (σ j) (σ i) x]
  refine congrArg₂ (· * ·) rfl ?_
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
  rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1 hkj]

theorem metric_det_row_expansion (i : ι) (f : E → ℂ) (x : E) :
    ((metricMatrixAt A x).updateRow i (metricRow a b f x)).det =
      ∑ σ : Equiv.Perm ι, metricSign σ *
        (metricPartial (a (σ i)) (b (σ i)) f x * metricCofactor A i σ x) := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Matrix.updateRow_self]
  unfold metricSign metricRow metricCofactor
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
  exact Finset.prod_congr rfl fun k hk => by
    rw [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
    rfl

theorem metric_det_divergence (hA : ∀ i j, MetricPeriodic Γ (A i j))
    (hc : metricClosedRows a b A) (i : ι) (hf : MetricPeriodic Γ f) (x : E) :
    ((metricMatrixAt A x).updateRow i (metricRow a b f x)).det =
      ∑ σ : Equiv.Perm ι, metricSign σ * metricPartial (a (σ i)) (b (σ i))
        (fun z => f z * metricCofactor A i σ z) x := by
  have he (σ : Equiv.Perm ι) :
      metricSign σ * metricPartial (a (σ i)) (b (σ i)) (fun z => f z * metricCofactor A i σ z) x =
      metricSign σ * (metricPartial (a (σ i)) (b (σ i)) f x * metricCofactor A i σ x) +
      f x * (metricSign σ * metricPartial (a (σ i)) (b (σ i)) (metricCofactor A i σ) x) := by
    rw [metricPartial_mul _ _ hf (metricCofactor_periodic A hA i σ)]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,metric_cofactor_divergence a b A hA hc,
    mul_zero,add_zero,metric_det_row_expansion]

end
end Bogomolov
