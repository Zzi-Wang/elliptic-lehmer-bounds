import Bogomolov.GeoTanAway
import Bogomolov.GeoTanSmallCover

/-! A smooth cutoff that removes finitely many small balls. Overlaps
cost only the sum of the bounds for the individual factors. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def geoCutError (b : E → ℝ) (x : E) := ‖1-b x‖ + ‖fderiv ℝ b x‖

theorem geoCutError_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : ‖f x‖ ≤ 1) (h' : ‖g x‖ ≤ 1) :
    geoCutError (f*g) x ≤ geoCutError f x + geoCutError g x := by
  have ha : ‖1-f x*g x‖ ≤ ‖1-f x‖ + ‖1-g x‖ := by
    rw [show 1-f x*g x = (1-f x) + f x*(1-g x) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hb : ‖fderiv ℝ (f*g) x‖ ≤ ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ := by
    rw [fderiv_mul hf hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h)
      (mul_le_of_le_one_left (norm_nonneg _) h')
  unfold geoCutError
  rw [Pi.mul_apply]
  linarith

theorem geo_cut_field {f : E → ℝ} {V : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ V x) {C : ℝ}
    (h₁ : ‖V x‖ ≤ C) (h₂ : ‖fderiv ℝ V x‖ ≤ C) :
    ‖fderiv ℝ (V-f • V) x‖ ≤ geoCutError f x * C := by
  have he : V-f • V = (fun y => 1 - f y) • V := by
    funext y
    change V y - f y • V y = (1-f y) • V y
    rw [sub_smul,one_smul]
  rw [he,fderiv_smul (show DifferentiableAt ℝ (fun y => 1-f y) x from
    (differentiableAt_const _).sub hf) hv,fderiv_const_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,norm_neg,geoCutError,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem geo_cut_single (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (r : ℝ), 0 < r → r < 1 →
      ∃ b : E → ℝ, ContDiff ℝ 1 b ∧ (∀ x, ‖b x‖ ≤ 1) ∧
        (∀ x ∈ ball a r, b x = 0) ∧
        ∀ x, geoCutError b x ≤ (ball a (3*r)).indicator (fun _ => C / r) x := by
  let β : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  have hβ : ContDiff ℝ 1 (β : E → ℝ) := β.contDiff (n := 1)
  obtain ⟨B,hB⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hβ.continuous_fderiv one_ne_zero)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨1+B,by positivity,fun a r hr hr' => ?_⟩
  let T := fun y : E => r⁻¹ • (y-a)
  let b := fun y => 1 - β (T y)
  have ht : ContDiff ℝ 1 T := (contDiff_id.sub contDiff_const).const_smul _
  have hnorm (y : E) : ‖T y‖ = r⁻¹ * dist y a := by
    rw [dist_eq_norm]
    simp only [T,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hr]
  refine ⟨b,contDiff_const.sub (hβ.comp ht),fun y => ?_,fun y hy => ?_,fun y => ?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by unfold b; linarith [β.le_one (x := T y)],
      sub_le_self _ β.nonneg⟩
  · have hmem : T y ∈ closedBall (0:E) β.rIn := by
      rw [mem_closedBall,dist_zero_right,hnorm,inv_mul_le_iff₀ hr]
      change dist y a ≤ r*1
      rw [mul_one]
      exact (mem_ball.mp hy).le
    exact sub_eq_zero.mpr (β.one_of_mem_closedBall hmem).symm
  have hd : HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).sub_const a).const_smul _
  have he : fderiv ℝ b y =
      -((fderiv ℝ (β : E → ℝ) (T y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) := by
    change fderiv ℝ (fun z => 1 - ((β : E → ℝ) ∘ T) z) y = _
    rw [fderiv_const_sub,((hβ.differentiable one_ne_zero (T y)).hasFDerivAt.comp y hd).fderiv]
  rw [geoCutError,he,norm_neg,show 1-b y = β (T y) by unfold b; ring]
  by_cases hy : y ∈ ball a (3*r)
  · rw [Set.indicator_of_mem hy]
    have h₁ : ‖β (T y)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg β.nonneg]; exact β.le_one
    refine (add_le_add h₁ (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hr]
    have h₂ : r⁻¹ * ‖ContinuousLinearMap.id ℝ E‖ ≤ r⁻¹ :=
      mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    refine (add_le_add le_rfl (mul_le_mul (hB (T y)) h₂ (by positivity) hB₀)).trans ?_
    rw [add_div,div_eq_mul_inv B]
    exact add_le_add ((le_div_iff₀ hr).mpr (by linarith)) le_rfl
  · have hnot : T y ∉ tsupport (β : E → ℝ) := by
      rw [β.tsupport_eq,mem_closedBall,dist_zero_right,hnorm,inv_mul_le_iff₀ hr]
      have hh : 3*r ≤ dist y a := le_of_not_gt hy
      change ¬ dist y a ≤ r * 2
      linarith
    have hz : β (T y) = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.self_of_nhds
    rw [Set.indicator_of_notMem hy,hz,fderiv_of_notMem_tsupport ℝ hnot]
    simp

theorem geo_cut_finite (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ → E) (r : ℕ → ℝ), (∀ i, 0 < r i) → (∀ i, r i < 1) →
      ∀ s : Finset ℕ, ∃ b : E → ℝ, ContDiff ℝ 1 b ∧ (∀ y, ‖b y‖ ≤ 1) ∧
        (∀ y ∈ ⋃ i ∈ s, ball (x i) (r i), b y = 0) ∧
        ∀ y, geoCutError b y ≤
          ∑ i ∈ s, (ball (x i) (3*r i)).indicator (fun _ => C / r i) y := by
  obtain ⟨C,hC,h⟩ := geo_cut_single E
  refine ⟨C,hC,fun x r hr hr' s => ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,contDiff_const,fun _ => norm_one.le,by simp,by simp [geoCutError]⟩
  | @insert i t hi ih =>
    obtain ⟨f,hf,hf',hf₀,hf₁⟩ := h (x i) (r i) (hr i) (hr' i)
    obtain ⟨g,hg,hg',hg₀,hg₁⟩ := ih
    refine ⟨f*g,hf.mul hg,fun y => ?_,fun y hy => ?_,fun y => ?_⟩
    · rw [Pi.mul_apply,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf' _)).trans (hg' _)
    · rw [Finset.set_biUnion_insert] at hy
      rw [Pi.mul_apply]
      exact mul_eq_zero.mpr (hy.imp (hf₀ y) (hg₀ y))
    · rw [Finset.sum_insert hi]
      exact (geoCutError_mul (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)
        (hf' y) (hg' y)).trans (add_le_add (hf₁ y) (hg₁ y))

end
end Bogomolov