import Bogomolov.ArithGaugeBody

/-! Approximate a simultaneous real coefficient frame by rational
rows and clear one common denominator. -/
namespace Bogomolov
open Matrix Set
noncomputable section

variable {K L J : Type*} [Field K] [Fintype L] [DecidableEq L] [Fintype J]

omit [DecidableEq L] [Fintype J] in
theorem archCombination_continuous (v : K →+* ℂ) (B : L → J → K) :
    Continuous (archCombination v B) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const

omit [Fintype L] [DecidableEq L] [Fintype J] in
theorem arith_rational_rows_dense :
    DenseRange (fun x : L → L → ℚ => fun i j => (x i j:ℝ)) :=
  DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))

theorem ConjugateGauge.rational_rows [Finite (K →+* ℂ)] (G : ConjugateGauge K J)
    (B : L → J → K) (M : Matrix L L ℝ) (hm : M.det ≠ 0)
    (h : ∀ i v, (G.gauge v).size (archCombination v B (fun l => M i l)) ≤ 1) :
    ∃ A : Matrix L L ℚ,
      (∀ i v, (G.gauge v).size (archCombination v B (fun l => (A i l:ℝ))) ≤ 2) ∧
      |M.det| ≤ 2*|(A.map (fun q => (q:ℝ))).det| := by
  let S := {x : L → L → ℝ | ∀ i v, (G.gauge v).size (archCombination v B (x i)) < 2}
  let T := {x : L → L → ℝ | |M.det| < 2*|(Matrix.of x).det|}
  have hs : IsOpen S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_lt
      ((G.gauge v).continuous.comp ((archCombination_continuous v B).comp (continuous_apply i)))
      continuous_const
  have ht : IsOpen T := by
    have hc : Continuous (fun x : L → L → ℝ => Matrix.of x) :=
      continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
    exact isOpen_lt continuous_const (continuous_const.mul hc.matrix_det.abs)
  have hn : (S ∩ T).Nonempty := by
    refine ⟨fun i j => M i j,fun i v => lt_of_le_of_lt (h _ _) (by norm_num),?_⟩
    change |M.det| < 2*|M.det|
    linarith [abs_pos.mpr hm]
  obtain ⟨x,hx,hx'⟩ := arith_rational_rows_dense.exists_mem_open (hs.inter ht) hn
  exact ⟨Matrix.of x,fun i v => (hx i v).le,hx'.le⟩

omit [DecidableEq L] in
theorem arith_integer_matrix (A : Matrix L L ℚ) :
    ∃ (d : ℤ) (Z : Matrix L L ℤ), d ≠ 0 ∧ ∀ i j, (Z i j:ℚ) = d * A i j := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : L × L => A p.1 p.2)
  choose z hz using hd
  refine ⟨d.val,Matrix.of fun i j => z (i,j),nonZeroDivisors.ne_zero d.prop,fun i j => ?_⟩
  simpa using hz (i,j)

omit [Fintype L] [DecidableEq L] in
theorem arith_integer_real {A : Matrix L L ℚ} {Z : Matrix L L ℤ} {d : ℤ}
    (h : ∀ i j, (Z i j:ℚ) = d*A i j) :
    Z.map (fun z => (z:ℝ)) = (d:ℝ) • A.map (fun a => (a:ℝ)) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  exact_mod_cast h i j

omit [DecidableEq L] [Fintype J] in
theorem archCombination_scale (v : K →+* ℂ) (B : L → J → K) (z : L → ℝ) (c : ℝ) :
    archCombination v B (fun l => c*z l) = (c:ℂ) • archCombination v B z := by
  funext j
  simp [archCombination,archRow,Finset.mul_sum,mul_assoc]

theorem ConjugateGauge.integer_rows [Finite (K →+* ℂ)] (G : ConjugateGauge K J)
    (B : L → J → K) (M : Matrix L L ℝ) (hm : M.det ≠ 0)
    (h : ∀ i v, (G.gauge v).size (archCombination v B (fun l => M i l)) ≤ 1)
    (R : ℝ) :
    ∃ (D : ℝ) (Z : Matrix L L ℤ), 0 < D ∧ R ≤ D ∧ Z.det ≠ 0 ∧
      (∀ i v, (G.gauge v).size (archCombination v B (fun l => (Z i l:ℝ))) ≤ D) ∧
      |M.det| * D^Fintype.card L ≤ 2^(Fintype.card L+1)*|(Z.det:ℝ)| := by
  obtain ⟨A,ha,he⟩ := G.rational_rows B M hm h
  obtain ⟨d,W,hd,hw⟩ := arith_integer_matrix A
  obtain ⟨n,hn⟩ := exists_nat_gt (max R 0)
  have hn₁ := (le_max_right _ _).trans_lt hn
  have hd' : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd
  let Z := (n:ℤ) • W
  let c := (n:ℝ) * d
  have hc : 0 < |c| := by unfold c;positivity
  have hZ : Z.map (fun z => (z:ℝ)) = c • A.map (fun q => (q:ℝ)) := by
    unfold c
    rw [← smul_smul,← arith_integer_real hw]
    ext i j
    simp only [Z,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
  have hz : |(Z.det:ℝ)| = |c|^Fintype.card L * |(A.map (fun q => (q:ℝ))).det| := by
    rw [Int.cast_det,hZ,Matrix.det_smul,abs_mul,abs_pow]
  have h₁ : |M.det| * (2*|c|)^Fintype.card L ≤ 2^(Fintype.card L+1)*|(Z.det:ℝ)| := by
    rw [hz,pow_succ,mul_pow]
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤
      (2:ℝ)^Fintype.card L * |c|^Fintype.card L)).trans_eq
    ring
  refine ⟨2*|c|,Z,by positivity,?_,?_,?_,h₁⟩
  · apply ((le_max_left _ _).trans hn.le).trans
    unfold c
    rw [abs_mul,abs_of_pos hn₁]
    nlinarith
  · intro h₀
    rw [h₀,Int.cast_zero,abs_zero,mul_zero] at h₁
    exact (show 0 < |M.det| * (2*|c|)^Fintype.card L by positivity).not_ge h₁
  · intro i v
    have he' : (fun l => (Z i l:ℝ)) = fun l => c*(A i l:ℝ) :=
      funext fun j => congrArg (fun z : Matrix L L ℝ => z i j) hZ
    rw [he',archCombination_scale,ComplexGauge.scale,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (ha i v) hc.le

end
end Bogomolov
