import Bogomolov.MetricStokesBox

/-! Uniform subdivision and cancellation of transports on a periodic
grid. Every small parallelogram admits a single chart, although a
global nonvanishing section on the whole torus need not exist. -/

open Set Metric
namespace Bogomolov
noncomputable section

theorem metric_cyclic_product (n : ℕ) (f : ℕ → ℂ) (hf : f n = f 0) (hn : f 0 ≠ 0) :
    (∏ i ∈ Finset.range n, f (i+1)) = ∏ i ∈ Finset.range n, f i := by
  have h := Finset.prod_range_succ' f n
  rw [Finset.prod_range_succ,hf] at h
  exact mul_right_cancel₀ hn h.symm

theorem metric_grid_cancel (n : ℕ) (p q : ℕ → ℕ → ℂ)
    (hp : ∀ i j, p i j ≠ 0) (hq : ∀ i j, q i j ≠ 0)
    (hp' : ∀ i, p i n = p i 0) (hq' : ∀ j, q n j = q 0 j)
    {c : ℂ} (he : ∀ i < n, ∀ j < n, p i j * q (i+1) j = c * (q i j * p i (j+1))) :
    c^(n*n) = 1 := by
  let s := Finset.range n
  have hx : (∏ i ∈ s, ∏ j ∈ s, p i (j+1)) = ∏ i ∈ s, ∏ j ∈ s, p i j :=
    Finset.prod_congr rfl fun i _ => metric_cyclic_product n _ (hp' i) (hp i 0)
  have hy : (∏ i ∈ s, ∏ j ∈ s, q (i+1) j) = ∏ i ∈ s, ∏ j ∈ s, q i j := by
    rw [Finset.prod_comm,Finset.prod_comm (f := q)]
    exact Finset.prod_congr rfl fun j _ =>
      metric_cyclic_product n (fun i => q i j) (hq' j) (hq 0 j)
  have h : (∏ i ∈ s, ∏ j ∈ s, p i j * q (i+1) j) =
      ∏ i ∈ s, ∏ j ∈ s, c * (q i j * p i (j+1)) :=
    Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj =>
      he i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,show s.card = n from Finset.card_range n,
    hx,hy,← pow_mul] at h
  have h₁ : (∏ i ∈ s, ∏ j ∈ s, p i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hp i j
  have h₂ : (∏ i ∈ s, ∏ j ∈ s, q i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hq i j
  apply mul_right_cancel₀ (mul_ne_zero h₂ h₁)
  rw [one_mul,← h,mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def metricGrid (u v : E) (a b : ℕ) := a • u + b • v

omit [NormedSpace ℝ E] in
theorem metricGrid_fst (u v : E) (a b : ℕ) :
    metricGrid u v (a+1) b = metricGrid u v a b + u := by
  rw [metricGrid,metricGrid,add_smul,one_smul,add_right_comm]

omit [NormedSpace ℝ E] in
theorem metricGrid_snd (u v : E) (a b : ℕ) :
    metricGrid u v a (b+1) = metricGrid u v a b + v := by
  rw [metricGrid,metricGrid,add_smul,one_smul,add_assoc]

theorem metricGrid_box (u v : E) (n a b : ℕ) (z : ℝ × ℝ) :
    let p := (n:ℝ)⁻¹ • u
    let q := (n:ℝ)⁻¹ • v
    metricBox (metricGrid p q a b) p q z =
      metricBox 0 u v ((a:ℝ)/n + z.1/n,(b:ℝ)/n + z.2/n) := by
  dsimp only [metricBox,metricGrid]
  rw [← Nat.cast_smul_eq_nsmul ℝ a,← Nat.cast_smul_eq_nsmul ℝ b]
  simp only [zero_add,smul_smul,add_smul,div_eq_mul_inv]
  abel

theorem metricGrid_dist {n : ℕ} (a b : ℕ) {z : ℝ × ℝ} (hz : z ∈ metricSquare) :
    dist (((a:ℝ)/n + z.1/n,(b:ℝ)/n + z.2/n) : ℝ × ℝ)
      ((a:ℝ)/n,(b:ℝ)/n) ≤ 1/(n:ℝ) := by
  have h (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist ((i:ℝ)/n+t/n) ((i:ℝ)/n) ≤ 1/(n:ℝ) := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (div_nonneg ht.1 (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right ht.2 (Nat.cast_nonneg _)
  rw [Prod.dist_eq]
  exact max_le (h a _ hz.1) (h b _ hz.2)

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

theorem metric_fine_grid (u v : polarizationSpace H) :
    ∃ n : ℕ, 0 < n ∧
      ∀ a < n, ∀ b < n, ∃ i : I, let p := (n:ℝ)⁻¹ • u
                                  let q := (n:ℝ)⁻¹ • v
                                  metricBoxChart H i (metricGrid p q a b) p q := by
  let ψ := metricBox 0 u v
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun z =>
    (metricBox_deriv 0 u v z).continuousAt
  let U := fun i => ψ ⁻¹' metricChart H i
  have ho (i) : IsOpen (U i) := (metricChart_open H i).preimage hc
  have hcover : metricSquare ⊆ ⋃ i, U i := fun z _ =>
    mem_iUnion.mpr (metricChart_cover H (ψ z))
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact metricSquare from isCompact_Icc.prod isCompact_Icc) ho hcover
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < 1/δ).trans hn
  have hsmall : 1/(n:ℝ) < δ := (div_lt_iff₀ hn').mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  have hmem (i : ℕ) (hi : i < n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast hi.le)⟩
  refine ⟨n,Nat.cast_pos.mp hn',fun a ha b hb => ?_⟩
  obtain ⟨i,hi⟩ := h ((a:ℝ)/n,(b:ℝ)/n) ⟨hmem a ha,hmem b hb⟩
  refine ⟨i,fun z hz => ?_⟩
  rw [metricGrid_box]
  exact hi (Metric.mem_ball.mpr ((metricGrid_dist a b hz).trans_lt hsmall))


theorem metric_period_transport (hQ : Q.represents P) (u v : polarizationSpace H)
    (hu : u ∈ (geoExp H).ker) (hv : v ∈ (geoExp H).ker) :
    Complex.exp (metricCurvature H Q u v) = 1 := by
  obtain ⟨n,hn,he⟩ := metric_fine_grid H u v
  let p := (n:ℝ)⁻¹ • u
  let q := (n:ℝ)⁻¹ • v
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : n • p = u := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ hn' u
  have hq : n • q = v := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ hn' v
  let a := fun i j => metricTransport H Q (metricGrid p q i j) p
  let b := fun i j => metricTransport H Q (metricGrid p q i j) q
  have ha (i : ℕ) : a i n = a i 0 := by
    unfold a metricGrid
    rw [hq,zero_smul,add_zero,metricTransport_translate H Q hQ v hv]
  have hb (j : ℕ) : b n j = b 0 j := by
    unfold b metricGrid
    rw [hp,zero_smul,zero_add,add_comm u,metricTransport_translate H Q hQ u hu]
  have h (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      a i j * b (i+1) j = Complex.exp (metricCurvature H Q p q) * (b i j * a i (j+1)) := by
    obtain ⟨k,hk⟩ := he i hi j hj
    unfold a b
    rw [metricGrid_fst,metricGrid_snd]
    exact hk.flat_relation H Q hQ
  have hc := metric_grid_cancel n a b (fun i j => metricTransport_ne H Q (metricGrid p q i j) p)
    (fun i j => metricTransport_ne H Q (metricGrid p q i j) q) ha hb h
  rw [← Complex.exp_natCast_mul,← metricCurvature_nsmul H Q hQ,hp,hq] at hc
  exact hc

/-- The period pairing of the actual canonical metric is integral. -/
theorem metricOmega_integral (hQ : Q.represents P) (u v : polarizationSpace H)
    (hu : u ∈ (geoExp H).ker) (hv : v ∈ (geoExp H).ker) :
    ∃ n : ℤ, metricOmega H Q u v = (n:ℝ) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (metric_period_transport H Q hQ u v hu hv)
  have h := congrArg Complex.im hn
  simp [metricCurvature] at h
  refine ⟨-n,?_⟩
  apply mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
  push_cast
  linarith

end
end Bogomolov
