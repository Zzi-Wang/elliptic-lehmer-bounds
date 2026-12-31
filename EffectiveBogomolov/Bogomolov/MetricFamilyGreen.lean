import Bogomolov.MetricFamilyModel
import Bogomolov.MetricNormalize

/-! Exact additivity of the canonical metric on simultaneous
endomorphism graphs, including all finite places. -/

open Set Filter Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I A F ι : Type*} [Field F] [IsAlgClosed F] [Fintype I] [AddCommGroup A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {P : A → I → F} {u : ι → AddMonoid.End A}
    (G : PolarizedModel (metricFamily P u))
    (Q : QuarticLift I F m) (D : QuarticLift (ι → I) F n)
    (hQ : Q.rigid P) (hD : D.rigid (metricFamily P u))

include G hQ hD in
theorem metricFamily_step (x : A) :
    D.step (metricFamily P u x) = metricTensorPoint (fun i => Q.step (P (u i x))) := by
  obtain ⟨p,hp,he⟩ := metricTensorPoint_forms ι Q.forms Q.forms_homogeneous
  have hh (x : A) : formsEval p (metricFamily P u x) =
      metricTensorPoint (fun i => Q.step (P (u i x))) := by
    have h := he (fun i => P (u i x))
    simp_rw [show ∀ v, formsEval Q.forms v = Q.step v from Q.eval_forms] at h
    exact h
  have hz : formsEval p (metricFamily P u 0) = metricFamily P u 0 := by
    rw [hh]
    simp only [map_zero,hQ.2]
    funext w
    simp only [metricFamily,metricTensorPoint,map_zero]
  have hi (y) : ∃ c : F, c ≠ 0 ∧
      formsEval p (metricFamily P u y) = c • metricFamily P u (2 • y) := by
    choose a ha he' using fun i => hQ.1.2.2 (u i y)
    refine ⟨∏ i, a i,Finset.prod_ne_zero_iff.mpr fun _ _ => ha _,?_⟩
    rw [hh]
    simp_rw [he']
    rw [metricTensorPoint_smul]
    funext k
    simp only [metricTensorPoint,metricFamily,Pi.smul_apply,map_nsmul]
  obtain ⟨k,Z,hZ,hZ'⟩ := rigid_lift_of_forms G.closed G.nonzero p hp hi hz
  exact (G.rigid_step D Z hD hZ x).trans ((hZ' _).trans (hh x))

include G hQ hD in
theorem metricFamily_iterate (x : A) (k : ℕ) :
    D.step^[k] (metricFamily P u x) = metricTensorPoint (fun i => Q.step^[k] (P (u i x))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    choose c hc he using fun i => Q.orbit hQ.1 (u i x) k
    have he' (i) : Q.step^[k] (P (u i x)) = c i • P (u i ((2^k:ℕ) • x)) := by
      rw [map_nsmul,he]
    simp_rw [Function.iterate_succ_apply',ih,he',Q.step_scale]
    rw [metricTensorPoint_smul,metricTensorPoint_smul,D.step_scale,Finset.prod_pow]
    exact congrArg ((∏ i, c i)^4 • ·) (metricFamily_step G Q D hQ hD ((2^k:ℕ) • x))

include G hQ hD in
theorem metricFamily_rigidGreen (w : AbsoluteValue F ℝ) (x : A) :
    D.green w (metricFamily P u x) = ∑ i, Q.green w (P (u i x)) := by
  apply tendsto_nhds_unique (D.green_limit w (D.valid_of_represents hD.1 x))
  have h (i) := Q.green_limit w (Q.valid_of_represents hQ.1 (u i x))
  apply (tendsto_finsetSum Finset.univ (fun i _ => h i)).congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only [QuarticLift.stage]
  rw [metricFamily_iterate G Q D hQ hD,metricTensorPoint_log w
    (fun i => (Q.valid_iterate (Q.valid_of_represents hQ.1 (u i x)) k).1),Finset.mul_sum]

include G hD in
theorem metricFamily_green (h : Q.represents P) (w : AbsoluteValue F ℝ) :
    ∃ C : ℝ, ∀ (x : A) (s : ι → F), (∀ i, s i ≠ 0) →
      D.green w (metricTensorPoint (fun i => s i • P (u i x))) =
        (∑ i, Q.green w (s i • P (u i x))) + C := by
  obtain ⟨c,hc,hr⟩ := Q.rigid_adjust h
  refine ⟨∑ _i : ι, Real.log (w c) / 3,fun x s hs => ?_⟩
  rw [metricTensorPoint_smul]
  change D.green w ((∏ i, s i) • metricFamily P u x) = _
  rw [D.green_scale w (D.valid_of_represents hD.1 x)
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => hs _)),
    metricFamily_rigidGreen G _ D hr hD,map_prod,
    Real.log_prod (fun _ _ => w.ne_zero_iff.mpr (hs _))]
  simp_rw [fun i => Q.adjust_green hc w (Q.valid_of_represents h (u i x)),
    fun i => Q.green_scale w (Q.valid_of_represents h (u i x)) (hs i),
    Finset.sum_add_distrib]
  rw [add_assoc]

end
end Bogomolov
