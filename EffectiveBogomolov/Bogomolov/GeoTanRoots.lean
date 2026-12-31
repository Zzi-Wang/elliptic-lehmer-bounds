import Bogomolov.GeoTanSpecialize
import Mathlib.Analysis.Normed.Field.Approximation

/-! Continuity facts for monic specializations. The local existence of
a selected root uses the product of the distances to all roots. Cauchy's
bound supplies compactness for the remaining coordinates. -/
namespace Bogomolov
open Set Module MvPolynomial Filter Topology Metric MeasureTheory
open scoped NNReal
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem geo_polynomial_dense {f : MvPolynomial J ℂ} (hf : f ≠ 0) :
    Dense {z | eval z f ≠ 0} := by
  let μ := Measure.hausdorffMeasure (X := J → ℂ) (finrank ℝ (J → ℂ))
  have he := geo_polynomial_ae μ hf
  rw [dense_iff_inter_open]
  intro U hU hu
  by_contra hn
  have hs : U ⊆ {z | ¬ eval z f ≠ 0} := fun y hy hh => hn ⟨y,hy,hh⟩
  exact (hU.measure_pos μ hu).ne' (measure_mono_null hs (ae_iff.mp he))

theorem geo_near_root {p : Polynomial ℂ} (hp : p.Monic) {w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ‖p.eval w‖ < ε^p.natDegree) :
    ∃ z, p.IsRoot z ∧ dist z w < ε := by
  have hs := IsAlgClosed.splits p
  by_contra! hn
  have hle : ∀ z ∈ p.roots, ε ≤ ‖w - z‖ := by
    intro z hz
    rw [← dist_eq_norm,dist_comm]
    exact hn _ ((Polynomial.mem_roots hp.ne_zero).mp hz)
  have he := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun _ => ε) (fun z => ‖w-z‖) (fun _ _ => hε.le) hle
  simp only [Multiset.map_const',Multiset.prod_replicate,← hs.natDegree_eq_card_roots] at he
  apply h.not_ge
  refine he.trans_eq ?_
  rw [hs.eval_eq_prod_roots_of_monic hp]
  exact p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun z => w-z)

def geoPairEval (p : Polynomial (MvPolynomial J ℂ)) (x : (J → ℂ) × ℂ) :=
  Polynomial.eval x.2 (p.map (eval x.1))

omit [Fintype J] in
theorem geoPairEval_continuous (p : Polynomial (MvPolynomial J ℂ)) : Continuous (geoPairEval p) := by
  unfold geoPairEval
  induction p using Polynomial.induction_on with
  | C f =>
    simp only [Polynomial.map_C,Polynomial.eval_C]
    exact f.continuous_eval.comp continuous_fst
  | add p q hp hq =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [Polynomial.map_mul,Polynomial.map_X,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.map_pow,Polynomial.eval_pow,Polynomial.map_C,Polynomial.eval_C]
    exact ((a.continuous_eval.comp continuous_fst).mul (continuous_snd.pow n)).mul continuous_snd

omit [Fintype J] in
theorem geoCauchyBound_continuous {p : Polynomial (MvPolynomial J ℂ)} (hp : p.Monic) :
    Continuous (fun t => (p.map (eval t)).cauchyBound) := by
  simp only [Polynomial.cauchyBound,hp.natDegree_map,(hp.map _).leadingCoeff,
    nnNorm_one,div_one,Polynomial.coeff_map]
  exact (Continuous.finset_sup_apply (f := fun i t => ‖eval t (p.coeff i)‖₊)
    (fun i _ => (p.coeff i).continuous_eval.nnNorm)).add continuous_const

theorem geo_root_approx {p : Polynomial (MvPolynomial J ℂ)} (hp : p.Monic)
    {t : J → ℂ} {w : ℂ} (hw : (p.map (eval t)).IsRoot w)
    {g : MvPolynomial J ℂ} (hg : g ≠ 0) :
    (t,w) ∈ closure {z : (J → ℂ) × ℂ | eval z.1 g ≠ 0 ∧
      (p.map (eval z.1)).IsRoot z.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : Continuous (fun u => ‖geoPairEval p (u,w)‖) :=
    ((geoPairEval_continuous p).comp (continuous_id.prodMk continuous_const)).norm
  have he : geoPairEval p (t,w) = 0 := hw
  have hu : IsOpen {u | ‖geoPairEval p (u,w)‖ < ε^p.natDegree} := isOpen_lt h continuous_const
  have ht : ‖geoPairEval p (t,w)‖ < ε^p.natDegree := by rw [he,norm_zero]; positivity
  obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := mem_closure_iff.mp (geo_polynomial_dense hg t) _
    (hu.inter isOpen_ball) ⟨ht,mem_ball_self hε⟩
  obtain ⟨z,hz,hz'⟩ := geo_near_root (hp.map (eval y)) (w := w) hε
    (by rw [hp.natDegree_map]; exact hy)
  refine ⟨(y,z),⟨hy'',hz⟩,?_⟩
  rw [dist_comm,Prod.dist_eq]
  exact max_lt hy' hz'

omit [Fintype J] in
theorem geo_bounded_roots (p : I → Polynomial (MvPolynomial J ℂ))
    (hp : ∀ i, (p i).Monic) {u : ℕ → J → ℂ} {t : J → ℂ}
    (hu : Tendsto u atTop (𝓝 t)) (z : ℕ → I → ℂ)
    (hz : ∀ n i, ((p i).map (eval (u n))).IsRoot (z n i)) :
    ∃ (x : I → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 x) ∧
      ∀ i, ((p i).map (eval t)).IsRoot (x i) := by
  have he (i : I) : BddAbove (range fun n => ((p i).map (eval (u n))).cauchyBound) :=
    (((geoCauchyBound_continuous (hp i)).continuousAt (x := t)).tendsto.comp hu).bddAbove_range
  choose c hc using he
  let C := fun i => (c i:ℝ)
  have h (n) : z n ∈ closedBall (0 : I → ℂ) ‖C‖ := by
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h₁ := (hz n i).norm_lt_cauchyBound ((hp i).map _).ne_zero
    have h₂ : ‖z n i‖ ≤ C i := h₁.le.trans (hc i (mem_range_self n))
    exact h₂.trans ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _))
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq h
  refine ⟨x,φ,hφ,hx,fun i => ?_⟩
  have ht := (hu.comp hφ.tendsto_atTop).prodMk_nhds (tendsto_pi_nhds.mp hx i)
  have hl := ((geoPairEval_continuous (p i)).continuousAt (x := (t,x i))).tendsto.comp ht
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (show
      geoPairEval (p i) (u (φ n),z (φ n) i) = 0 from hz _ _).symm))

end
end Bogomolov