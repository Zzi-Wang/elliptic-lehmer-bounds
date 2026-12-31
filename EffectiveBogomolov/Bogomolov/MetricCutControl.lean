import Bogomolov.MetricCutCost

/-! Stability of the cut inequality under addition, negation,
and uniform approximation of a continuous periodic test tensor. -/

open Set Module LinearMap MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (L : Module.End ℝ E)

def MetricCutControlled (G : GeoTestSpace E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (n : ℕ) (F : Fin n → E → ℝ) (u : Fin n → E) (δ : ℝ), 0 < δ ∧
    (∀ i, ContDiff ℝ 2 (F i) ∧ (∀ z ∈ geoPeriods H e, ∀ x, F i (z+x) = F i x) ∧
      (∀ x, 0 ≤ F i x)) ∧
    ∀ S T : Set A, IntegralProper P S → IntegralProper P T → ∀ q : ℝ, 0 < q →
      (metricCellMeasure H e T).real univ =
        q*(∫ x, geoLeviTrace H e S L x ∂metricCellMeasure H e S) →
      (∀ i, GeoCutApprox H e S T L (fun x => F i x • rankOne ℝ (u i) (u i)) q δ) →
      GeoCutApprox H e S T L G q ε

variable {H e L} {G M : GeoTestSpace E} {S T : Set A} {q a b : ℝ}

theorem GeoCutApprox.weaken (h : GeoCutApprox H e S T L G q a) (hab : a ≤ b) :
    GeoCutApprox H e S T L G q b :=
  h.trans (mul_le_mul_of_nonneg_right hab measureReal_nonneg)

theorem GeoCutApprox.neg (h : GeoCutApprox H e S T L G q a) :
    GeoCutApprox H e S T L (-G) q a := by
  have hc (V : Submodule ℝ E) (Z : E →L[ℝ] E) :
      geoProjTrace V (-Z) = -geoProjTrace V Z := by
    rw [← neg_one_smul ℝ Z,metricProjTrace_smul,neg_one_mul]
  have hm (Q Z : E →L[ℝ] E) :
      geoMixedWeight L Q (-Z) = -geoMixedWeight L Q Z := by
    rw [← neg_one_smul ℝ Z,geoMixedWeight_smul,neg_one_mul]
  simp only [GeoCutApprox,geoCutMoment,geoMixedMoment,Pi.neg_apply,hc,hm,integral_neg,neg_div,
    neg_sub_neg]
  rw [abs_sub_comm]
  exact h

theorem GeoCutApprox.add (hs : IntegralProper P S) (ht : IntegralProper P T)
    (hG : Continuous G) (hM : Continuous M)
    (h : GeoCutApprox H e S T L G q a) (h' : GeoCutApprox H e S T L M q b) :
    GeoCutApprox H e S T L (G + M) q (a+b) := by
  have hc (V : Submodule ℝ E) (Z Y : E →L[ℝ] E) :
      geoProjTrace V (Z+Y) = geoProjTrace V Z + geoProjTrace V Y := by
    simpa only [one_smul,one_mul] using metricProjTrace_linear V Z Y 1 1 1
  have hm (Q Z Y : E →L[ℝ] E) :
      geoMixedWeight L Q (Z+Y) = geoMixedWeight L Q Z + geoMixedWeight L Q Y := by
    simpa only [one_smul,one_mul] using metricMixed_linear L Q Z Y 1 1 1
  simp only [GeoCutApprox,geoCutMoment,geoMixedMoment,Pi.add_apply,hc,hm]
  rw [integral_add (metricTrace_integrable H e ht G hG) (metricTrace_integrable H e ht M hM),
    integral_add (metricMixedWeight_integrable L H e hs hG)
      (metricMixedWeight_integrable L H e hs hM),add_div,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem MetricCutControlled.neg (h : MetricCutControlled H e L G) :
    MetricCutControlled H e L (-G) := by
  intro ε hε
  obtain ⟨n,F,u,δ,hδ,hF,h⟩ := h ε hε
  exact ⟨n,F,u,δ,hδ,hF,fun S T hs ht q hq hm ha => (h S T hs ht q hq hm ha).neg⟩

theorem MetricCutControlled.add (h : MetricCutControlled H e L G)
    (h' : MetricCutControlled H e L M) (hG : Continuous G) (hM : Continuous M) :
    MetricCutControlled H e L (G + M) := by
  intro ε hε
  obtain ⟨n,F,u,δ,hδ,hF,h⟩ := h _ (half_pos hε)
  obtain ⟨m,K,v,η,hη,hK,h'⟩ := h' _ (half_pos hε)
  refine ⟨n+m,Fin.append F K,Fin.append u v,min δ η,lt_min hδ hη,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hF j
    · rw [Fin.append_right]
      exact hK j
  · intro S T hs ht q hq hm ha
    apply GeoCutApprox.weaken (GeoCutApprox.add hs ht hG hM
      (h S T hs ht q hq hm _) (h' S T hs ht q hq hm _)) (le_of_eq (add_halves ε))
    · intro i
      have hi := ha (Fin.castAdd m i)
      simp only [Fin.append_left] at hi
      exact hi.weaken (min_le_left _ _)
    · intro i
      have hi := ha (Fin.natAdd n i)
      simp only [Fin.append_right] at hi
      exact hi.weaken (min_le_right _ _)

theorem metricCutControlled_zero (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (L : Module.End ℝ E) :
    MetricCutControlled H e L 0 := by
  intro ε hε
  refine ⟨0,Fin.elim0,Fin.elim0,1,one_pos,(fun i => Fin.elim0 i),?_⟩
  intro S T hs ht q hq hm _
  exact (metricCut_small L H e hs ht hq hm (G := 0) (b := 0) (by simp)).weaken
    (by simpa using hε.le)

theorem metricCutControlled_sum {ι : Type*} (s : Finset ι) (g : ι → GeoTestSpace E)
    (hg : ∀ i, MetricCutControlled H e L (g i)) (hc : ∀ i, Continuous (g i)) :
    MetricCutControlled H e L (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact metricCutControlled_zero H e L
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (hg i).add ih (hc i)
    rw [show (∑ j ∈ s, g j) = (fun x => ∑ j ∈ s, g j x) from funext fun _ => Finset.sum_apply ..]
    exact continuous_finsetSum s fun j _ => hc j


theorem metricCutControlled_uniform (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (L : Module.End ℝ E)
    (hG : Continuous G) (h : ∀ b : ℝ, 0 < b → ∃ M : GeoTestSpace E,
      MetricCutControlled H e L M ∧ Continuous M ∧ (∀ x, ‖G x - M x‖ ≤ b)) :
    MetricCutControlled H e L G := by
  intro ε hε
  have hc := metricCutCost_nonneg L
  let b := ε/2/(metricCutCost L+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : metricCutCost L * b ≤ ε/2 := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨M,hM,hm,hb⟩ := h b hb
  obtain ⟨n,F,u,δ,hδ,hF,h⟩ := hM _ (half_pos hε)
  refine ⟨n,F,u,δ,hδ,hF,?_⟩
  intro S T hs ht q hq he ha
  have h₁ := metricCut_small L H e hs ht hq he (G := G-M) hb
  have h₂ := GeoCutApprox.add hs ht (hG.sub hm) hm (h₁.weaken hb') (h S T hs ht q hq he ha)
  rwa [sub_add_cancel,add_halves] at h₂

end
end Bogomolov
