import Bogomolov.MetricGreen

/-! Exact finite-support decomposition over a number field. Infinite
places are counted with their multiplicities. Finite places carry the
absolute values from the product formula of the ring of integers. -/
namespace Bogomolov
open Filter NumberField Module Topology
noncomputable section
variable {I K : Type*} [Field K] [NumberField K]

def placeMean (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  ((∑ v : InfinitePlace K, (v.mult:ℝ) * f v.val) +
    ∑ᶠ v : FinitePlace K, f v.val) / finrank ℚ K

def finiteLocalSupport (f : AbsoluteValue K ℝ → ℝ) : Prop :=
  ∀ᶠ v : FinitePlace K in cofinite, f v.val = 0

theorem finiteLocalSupport.support {f : AbsoluteValue K ℝ → ℝ} (hf : finiteLocalSupport f) :
    Function.HasFiniteSupport (fun v : FinitePlace K => f v.val) :=
  eventually_cofinite.mp hf

theorem finiteLocalSupport.add {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (hg : finiteLocalSupport g) :
    finiteLocalSupport (fun v => f v + g v) := by
  unfold finiteLocalSupport
  filter_upwards [hf,hg] with v hv hv'
  rw [hv,hv',add_zero]

theorem finiteLocalSupport.sub {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (hg : finiteLocalSupport g) :
    finiteLocalSupport (fun v => f v - g v) := by
  unfold finiteLocalSupport
  filter_upwards [hf,hg] with v hv hv'
  rw [hv,hv',sub_zero]

theorem finiteLocalSupport.mul {f : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (c : ℝ) : finiteLocalSupport (fun v => c*f v) := by
  unfold finiteLocalSupport
  filter_upwards [hf] with v hv
  rw [hv,mul_zero]

theorem placeMean_add {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (hg : finiteLocalSupport g) :
    placeMean (fun v => f v + g v) = placeMean f + placeMean g := by
  unfold placeMean
  simp only [mul_add,Finset.sum_add_distrib, finsum_add_distrib hf.support hg.support]
  ring

theorem placeMean_sub {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (hg : finiteLocalSupport g) :
    placeMean (fun v => f v - g v) = placeMean f - placeMean g := by
  unfold placeMean
  simp only [mul_sub,Finset.sum_sub_distrib, finsum_sub_distrib hf.support hg.support]
  ring

theorem placeMean_mul (f : AbsoluteValue K ℝ → ℝ) (c : ℝ) :
    placeMean (fun v => c * f v) = c * placeMean f := by
  unfold placeMean
  simp only [← mul_div_assoc,mul_add, Finset.mul_sum, mul_finsum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem unit_outside {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : FinitePlace K in cofinite, v.val x = 1 :=
  eventually_cofinite.mpr (FinitePlace.hasFiniteMulSupport hx)

theorem coordinates_integral [Finite I] (x : I → K) :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ i, v.val (x i) ≤ 1 := by
  apply eventually_all.mpr
  intro i
  by_cases hi : x i = 0
  · exact Eventually.of_forall fun v => by rw [hi,map_zero]; exact zero_le_one
  · exact (unit_outside hi).mono fun _ he => he.le

theorem norm_outside [Finite I] {x : I → K} (hx : x ≠ 0) :
    ∀ᶠ v : FinitePlace K in cofinite, coordNorm v.val x = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  filter_upwards [coordinates_integral x,unit_outside (show x i ≠ 0 from hi)] with v hv hu
  exact le_antisymm (coordNorm_le v.val zero_le_one hv) (Finite.le_ciSup_of_le i hu.ge)

theorem coordLog_support [Finite I] {x : I → K} (hx : x ≠ 0) :
    finiteLocalSupport (fun v => coordLog v x) :=
  (norm_outside hx).mono fun v h => by change Real.log (coordNorm v.val x) = 0; rw [h,Real.log_one]

theorem placeMean_coordLog [Finite I] {x : I → K} (hx : x ≠ 0) :
    placeMean (fun v => coordLog v x) = normalizedHeight x := by
  have hp := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx] at hp
  have ha (v : InfinitePlace K) : 0 < ⨆ i, v (x i) := coordNorm_pos v.val hx
  have hf (v : FinitePlace K) : 0 < ⨆ i, v (x i) := coordNorm_pos v.val hx
  rw [normalizedHeight,Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx,
    Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
    Real.log_prod (fun v _ => pow_ne_zero _ (ha v).ne'),Real.log_finprod hf]
  simp only [Real.log_pow,placeMean,coordLog,coordNorm,FinitePlace.coe_apply,InfinitePlace.coe_apply]

theorem placeMean_principal {x : K} (hx : x ≠ 0) :
    placeMean (fun v => Real.log (v x)) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have ha (v : InfinitePlace K) : 0 < v x := v.val.pos_iff.mpr hx
  have hf (v : FinitePlace K) : 0 < v x := v.val.pos_iff.mpr hx
  have hh := congrArg Real.log h
  rw [Real.log_one,Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_prod (fun v _ => pow_ne_zero _ (ha v).ne'),Real.log_finprod hf] at hh
  simp only [Real.log_pow,InfinitePlace.coe_apply,FinitePlace.coe_apply] at hh
  unfold placeMean
  rw [hh,zero_div]

theorem placeMean_tendsto (u : ℕ → AbsoluteValue K ℝ → ℝ) (f : AbsoluteValue K ℝ → ℝ)
    (ht : ∀ v, Tendsto (fun n => u n v) atTop (𝓝 (f v)))
    (hs : ∀ᶠ v : FinitePlace K in cofinite, ∀ n, u n v.val = 0) :
    Tendsto (fun n => placeMean (u n)) atTop (𝓝 (placeMean f)) := by
  classical
  let T := (eventually_cofinite.mp hs).toFinset
  have hT (v : FinitePlace K) (h : v ∉ T) : ∀ n, u n v.val = 0 := by
    simpa [T] using h
  have h1 (n : ℕ) : (∑ᶠ v : FinitePlace K, u n v.val) = ∑ v ∈ T, u n v.val := by
    apply finsum_eq_sum_of_support_subset
    exact fun v hv => Classical.byContradiction fun h => hv (hT v h n)
  have h2 : (∑ᶠ v : FinitePlace K, f v.val) = ∑ v ∈ T, f v.val := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    by_contra h
    exact hv (tendsto_nhds_unique (ht v.val)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hT v h n).symm)))
  unfold placeMean
  simp_rw [h1,h2]
  exact ((tendsto_finsetSum _ (fun v _ => (ht v.val).const_mul (v.mult:ℝ))).add
    (tendsto_finsetSum T (fun v _ => ht v.val))).div_const _

end
end Bogomolov
