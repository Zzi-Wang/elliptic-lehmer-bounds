import Bogomolov.MetricGreen
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Algebra.MvPolynomial

/-! Continuity of the canonical potential and the quotient topology on
the closed projective locus of the lift. -/

open Filter Topology Projectivization
namespace Bogomolov
noncomputable section

variable {I J K : Type*} [Fintype I] [Field K] {m : ℕ}
    (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)

def QuarticLift.locus (Q : QuarticLift I K m) : Set (Projectivization K (I → K)) :=
  {p | Q.valid p.rep}

theorem QuarticLift.valid_scale_iff (x : I → K) {c : K} (hc : c ≠ 0) :
    Q.valid (c • x) ↔ Q.valid x := by
  refine ⟨fun h => ?_,fun h => Q.valid_scale h hc⟩
  simpa [inv_smul_smul₀ hc] using Q.valid_scale h (inv_ne_zero hc)

theorem QuarticLift.mk_mem_locus {x : I → K} (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ Q.locus ↔ Q.valid x := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K x hx
  change Q.valid (Projectivization.mk K x hx).rep ↔ _
  rw [← ha]
  exact Q.valid_scale_iff x a.ne_zero

variable [TopologicalSpace K]

theorem coordNorm_continuous (hv : Continuous v) : Continuous (coordNorm (I := I) v) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · unfold coordNorm
    simpa using (continuous_const (X := I → K) (y := (0:ℝ)))
  · unfold coordNorm
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _
      (f := fun i (x : I → K) => v (x i)) fun i _ => hv.comp (continuous_apply i)

variable [IsTopologicalRing K]

theorem homogeneousEval_continuous {d : ℕ} (a : J × (Fin d → I) → K) :
    Continuous (homogeneousEval a) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun u _ => continuous_const.mul
    (continuous_finsetProd _ fun k _ => continuous_apply (u k))

theorem QuarticLift.step_continuous : Continuous Q.step :=
  homogeneousEval_continuous Q.coeff

theorem QuarticLift.stage_continuous (hv : Continuous v) (n : ℕ) :
    ContinuousOn (fun x => Q.stage v x n) {x | Q.valid x} := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ (fun x hx =>
    (coordNorm_pos v (Q.valid_iterate hx n).1).ne'))
  exact ((coordNorm_continuous v hv).comp (Q.step_continuous.iterate n)).continuousOn

theorem QuarticLift.green_continuous (hv : Continuous v) :
    ContinuousOn (Q.green v) {x | Q.valid x} :=
  (Q.green_uniform v).continuousOn (Eventually.of_forall (Q.stage_continuous v hv)).frequently

theorem QuarticLift.locus_continuousOn {T : Type*} [TopologicalSpace T]
    (f : Projectivization K (I → K) → T) {g : (I → K) → T} (hg : ContinuousOn g {x | Q.valid x})
    (he : ∀ x, ∀ h : Q.valid x, f (Projectivization.mk K x h.1) = g x) :
    ContinuousOn f Q.locus := by
  rw [continuousOn_iff_continuous_domRestrict,
    (isOpenQuotientMap_mk'.restrictPreimage Q.locus).isQuotientMap.continuous_iff]
  let s := (Projectivization.mk' K) ⁻¹' Q.locus
  let r : s → (I → K) := fun x => x.val.val
  have hv (x : s) : Q.valid (r x) := (Q.mk_mem_locus x.val.property).mp x.property
  have hr : Continuous r := continuous_subtypeVal.comp continuous_subtypeVal
  exact (hg.comp_continuous hr hv).congr (fun x => (he (r x) (hv x)).symm)

variable [T2Space K]

theorem QuarticLift.certified_closed : IsClosed {x | Q.certified x} := by
  simp only [QuarticLift.certified,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ ((continuous_apply i).pow _)
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply (i,j)).comp (homogeneousEval_continuous Q.inverse)).mul
      ((continuous_apply j).comp Q.step_continuous)

theorem QuarticLift.locus_closed : IsClosed Q.locus := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have h : (Projectivization.mk' K) ⁻¹' Q.locus =
      ⋂ n : ℕ, (fun x : {x : I → K // x ≠ 0} => Q.step^[n] x.val) ⁻¹'
        {x | Q.certified x} := by
    ext x
    simp only [Set.mem_preimage,mk'_eq_mk,Q.mk_mem_locus,QuarticLift.valid,
      Set.mem_iInter,Set.mem_ofPred]
    exact and_iff_right x.property
  rw [h]
  exact isClosed_iInter fun n => Q.certified_closed.preimage
    ((Q.step_continuous.iterate n).comp continuous_subtypeVal)

end
end Bogomolov
