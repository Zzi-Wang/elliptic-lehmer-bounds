import Bogomolov.GeoTanCurve

/-! A locally additive real curve extends to a global one-parameter
subgroup by subdivision. Compatibility of all sufficiently fine
subdivisions is exact. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section
variable {A : Type*} [AddCommGroup A] {γ : ℝ → A} {r : ℝ}

theorem geo_local_multiple (h0 : γ 0 = 0)
    (hγ : ∀ a b : ℝ, ‖a‖ < r → ‖b‖ < r → γ (a+b) = γ a + γ b)
    (x : ℝ) (n : ℕ) (h : ‖(n:ℝ)*x‖ < r) : γ ((n:ℝ)*x) = n • γ x := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hs : ‖(n:ℝ)*x‖ + ‖x‖ = ‖((n+1:ℕ):ℝ)*x‖ := by
      rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs ((↑(n+1):ℝ)),
        abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),Nat.cast_add,Nat.cast_one]
      ring
    have h' := hs.trans_lt h
    have ha : ‖(n:ℝ)*x‖ < r := by linarith [norm_nonneg x]
    have hb : ‖x‖ < r := by linarith [norm_nonneg ((n:ℝ)*x)]
    rw [Nat.cast_succ,add_mul,one_mul,hγ _ _ ha hb,ih ha,succ_nsmul]

theorem geo_local_division (h0 : γ 0 = 0)
    (hγ : ∀ a b : ℝ, ‖a‖ < r → ‖b‖ < r → γ (a+b) = γ a + γ b)
    {x : ℝ} (hx : ‖x‖ < r) {n : ℕ} (hn : 0 < n) : γ x = n • γ (x/n) := by
  have h : (n:ℝ) * (x/n) = x := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have he := geo_local_multiple h0 hγ (x/n) n (by rw [h]; exact hx)
  rwa [h] at he

theorem geo_extend_local (hr : 0 < r) (h0 : γ 0 = 0)
    (hγ : ∀ a b : ℝ, ‖a‖ < r → ‖b‖ < r → γ (a+b) = γ a + γ b) :
    ∃ g : ℝ →+ A, ∀ᶠ x in 𝓝 0, g x = γ x := by
  have h (x : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ ‖x/n‖ < r := by
    have ht : Tendsto (fun n : ℕ => x / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (eventually_gt_atTop 0).and
      (ht.eventually (eventually_of_mem (Metric.ball_mem_nhds (0:ℝ) hr) fun _ ha => by simpa using ha))
  choose k hk hv using fun x => (h x).exists
  let f := fun x => k x • γ (x / k x)
  have hf (x : ℝ) {n : ℕ} (hn : 0 < n ∧ ‖x/n‖ < r) : f x = n • γ (x/n) := by
    unfold f
    rw [geo_local_division h0 hγ (hv x) hn.1,geo_local_division h0 hγ hn.2 (hk x),
      div_right_comm,smul_comm]
  have he (x : ℝ) (hx : ‖x‖ < r) : f x = γ x :=
    (geo_local_division h0 hγ hx (hk x)).symm
  have hz : f 0 = 0 := (he 0 (by simpa using hr)).trans h0
  have ha (x y : ℝ) : f (x+y) = f x + f y := by
    obtain ⟨n,hn,hx,hy⟩ := ((h (x+y)).and ((h x).and (h y))).exists
    rw [hf _ hn,hf _ hx,hf _ hy,add_div,hγ _ _ hx.2 hy.2,smul_add]
  refine ⟨⟨⟨f,hz⟩,ha⟩,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with y hy
  exact he y (by simpa using hy)

variable [TopologicalSpace A] [IsTopologicalAddGroup A] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C : GeoAddChart A E)

theorem GeoAddChart.one_parameter (v : E) :
    ∃ g : ℝ →+ A, ContinuousAt g 0 ∧ HasStrictDerivAt (C.c ∘ g) v 0 := by
  obtain ⟨γ,r,hr,h0,hc,hd,ha⟩ := C.local_curve v
  obtain ⟨g,hg⟩ := geo_extend_local hr h0 ha
  change g =ᶠ[𝓝 0] γ at hg
  exact ⟨g,hc.congr_of_eventuallyEq hg,hd.congr_of_eventuallyEq (hg.symm.fun_comp _)⟩

end
end Bogomolov
