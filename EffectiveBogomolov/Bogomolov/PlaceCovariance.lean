import Bogomolov.TorusSample

/-! Arithmetic input to the real heat argument, in the form of an
entrywise covariance bound for all centred real test polynomials. The arithmetic
proof for the archimedean samples is in SchemeBridge.ArithSlices. -/
namespace Bogomolov
open MeasureTheory Module Real Set
noncomputable section

variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]
    (M : V → TorusSample E X ι κ) (w : V → ℝ)

def PlaceCovariance (q : ι → ℝ) (g r μ : ℝ) : Prop :=
  ∀ (i j : ι) (F : V → E → ℝ) (A G : ℝ),
    (∀ v, Trig (M v).periods (F v)) →
    (∀ v, (∫ x, F v ((M v).p x) ∂(M v).ρ) = 0) →
    (∀ v y, |F v y| ≤ A) →
    (∑ v, w v * ∫ x, tangentSq (M v).T (M v).p (F v) x ∂(M v).ρ) ≤ G^2 →
    (∑ v, w v * |pairing (M v).b (M v).ρ (M v).p (M v).T i j (F v)|)^4 ≤
      9*g^2*r^4*(24*g^3)*min (q i) (q j)*max (q i) (q j)^2*μ*A^2*G^2

def combinedEntry (q : ι → ℝ) (R : ℝ) (f : V → E → ℝ) (i j : ι) (s : ℝ) :=
  ∑ v, w v * |(M v).coefficient q R (f v) i j s|

variable [DecidableEq ι] {q : ι → ℝ} {g r μ R s : ℝ} {f : V → E → ℝ}

omit [DecidableEq ι] in
theorem combinedEntry_integrable (hq : ∀ i, 0 < q i) (hf : ∀ v, Trig (M v).periods (f v))
    (R : ℝ) (i j : ι) : IntegrableOn (combinedEntry M w q R f i j) (Ioi 0) :=
  integrable_finsetSum _ fun v _ =>
    (Integrable.abs ((M v).coeff_integrable hq (hf v) R i j)).const_mul (w v)

omit [DecidableEq ι] [Fintype ι] in
private theorem test_parameters (hq : ∀ i, 0 < q i)
    (hR : 0 < R) (hs : 0 < s) (i j : ι) :
    (2*(1/(width q R s i * width q R s j)))^2 ≤
      4 / ((R^2+s*min (q i) (q j))*(R^2+s*max (q i) (q j))) ∧
    (2*g)^2*(1/(width q R s i * width q R s j))^2/s =
      (2*g)^2 / (s*(R^2+s*min (q i) (q j))*(R^2+s*max (q i) (q j))) := by
  have hi := hq i
  have hj := hq j
  have h : (width q R s i * width q R s j)^2 =
      (R^2+s*min (q i) (q j))*(R^2+s*max (q i) (q j)) := by
    rw [mul_pow,width,width,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    rcases le_total (q i) (q j) with le | le
    · rw [min_eq_left le,max_eq_right le]
    · rw [min_eq_right le,max_eq_left le,mul_comm]
  rw [mul_pow,div_pow,h,one_pow]
  constructor
  · norm_num [div_eq_mul_inv]
  · simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem PlaceCovariance.entry_bound (hc : PlaceCovariance M w q g r μ)
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (hq : ∀ i, 0 < q i)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hg : 1 ≤ g) (hr : 0 ≤ r) (hrg : r ≤ g) (hm : 0 ≤ μ)
    (n : (Fintype.card ι : ℝ) = 2*g) (hR : 0 < R) (hs : 0 < s)
    (hf : ∀ v, Trig (M v).periods (f v)) (hb : ∀ v y, |f v y| ≤ 1) (i j : ι) :
    |combinedEntry M w q R f i j s| ≤
      8*g^3*μ^((1:ℝ)/4)*spectral (min (q i) (q j)) (max (q i) (q j)) R s := by
  let u := min (q i) (q j)
  let v := max (q i) (q j)
  have hu : 0 < u := lt_min (hq i) (hq j)
  have hv : 0 < v := (hq i).trans_le (le_max_left _ _)
  let B := 1/(width q R s i * width q R s j)
  let F := fun l => (M l).test q R (f l) i j s
  let G := √((2*g)^2*B^2/s)
  have hG : G^2 = (2*g)^2*B^2/s := Real.sq_sqrt (by positivity)
  have ht := test_parameters (g := g) hq hR hs i j
  have hT (l : V) := (((hf l).evolve (M l).b q R s).hess (M l).b i j)
  apply component_bound hm hu hv hg hr hrg hR hs (A := 2*B) (G := G) _ ht.1
    (hG.trans ht.2).le
  apply hc i j F
  · exact fun l => (hT l).centred _ _
  · exact fun l => centred_integral _ _ (M l).hp (hT l)
  · exact fun l => hess_centred_bound (M l).b _ _ (hf l) (hb l) hq hR hs i j
  · rw [hG]
    calc
      _ ≤ ∑ l, w l * ((2*g)^2*B^2/s) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hw l)
        have h := hess_centred_energy (M l).b (M l).ρ (M l).p (M l).hp (M l).hT
          (M l).ortho hq (hQ l).diag (hf l) (hb l) hR hs i j
        rw [n] at h
        exact h
      _ = _ := by rw [← Finset.sum_mul,hws,one_mul]

end
end Bogomolov
