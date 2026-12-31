import Bogomolov.GeoTanSectionLevi
import Bogomolov.GeoTanOrientation
import Bogomolov.GeoTanSampleMean

/-! The square of a weighted section is a Laplacian subsolution.
Both the constant and the estimate are uniform for all sections of
a given degree and for a bounded interval of metric parameters. -/
namespace Bogomolov
open Set Module Filter Topology MvPolynomial MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {m n : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) {p : MvPolynomial I ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : polarizationSpace H ≃ₗ[ℝ] E) (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)
    (F : E → ℝ) {t B C : ℝ}

include hQ he in
theorem geoWeightedSection_pair (hp : p.IsHomogeneous n) (hF : ContDiff ℝ 2 F)
    (ht : |t| ≤ B) (hb : ∀ x v, ‖v‖ = 1 → |geoSecond F x v| ≤ C)
    {x : E} (hx : eval (P (geoUniform H e x)) p ≠ 0) {v : E} (hv : ‖v‖ = 1) :
    let w := geoWeightedSection H Q e F t p n;
    -(4 * (Real.pi+B*C) * n * w x) ≤
      geoSecond w x v + geoSecond w x (geoImag H.toKummerPresentation e v) := by
  let w := geoWeightedSection H Q e F t p n
  let g := geoWeightLog H Q e F t p n
  let u := geoImag H.toKummerPresentation e v
  have hu : ‖u‖ = 1 := by
    have h : u = canonicalRotation H Q e he v := rfl
    rw [h,LinearIsometryEquiv.norm_map,hv]
  have h₁ := geo_potential_smooth H Q hQ e hp hx
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_const.mul
    (h₁.add ((contDiffAt_const (c := (n:ℝ)*t)).mul hF.contDiffAt))
  have ha (y) : w x * geoSecond g x y ≤ geoSecond w x y :=
    geoSecond_exp_lower hg (geoWeightedSection_exp H Q hQ e F t hp hx) _
  have hM (y) (hy : ‖y‖ = 1) : t * geoSecond F x y ≤ B*C :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul ht (hb x y hy) (abs_nonneg _) ((abs_nonneg t).trans ht))
  have h₂ := geo_potential_pair H Q hQ e he hp hx hv
  have h₃ : -(4 * (Real.pi+B*C) * n) ≤ geoSecond g x v + geoSecond g x u := by
    unfold g u
    rw [geoWeightLog_second H Q hQ e F t hp hF hx,geoWeightLog_second H Q hQ e F t hp hF hx]
    have h₄ := mul_le_mul_of_nonneg_left (add_le_add (hM v hv) (hM u hu)) (Nat.cast_nonneg (α := ℝ) n)
    unfold u at h₄
    linarith
  change -(4 * (Real.pi+B*C) * n * w x) ≤ geoSecond w x v + geoSecond w x u
  refine le_trans ?_ (add_le_add (ha v) (ha u))
  rw [← mul_add,← neg_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] {S : Set A}

include hQ he in
theorem geoWeightedSection_lap (hs : IntegralProper P S) (hp : p.IsHomogeneous n)
    (h₀ : ∃ x ∈ S, eval (P x) p ≠ 0) (hF : ContDiff ℝ 2 F)
    (ht : |t| ≤ B) (hb : ∀ x v, ‖v‖ = 1 → |geoSecond F x v| ≤ C) :
    let w := geoWeightedSection H Q e F t p n
    ∀ᵐ x ∂geoCycleMeasure H e S, -((dimension P S * (4 * (Real.pi+B*C))) * n * w x) ≤
      geoTangentialDiv H e S (∇ w) x := by
  let w := geoWeightedSection H Q e F t p n
  let J := canonicalRotation H Q e he
  have hJ (x) : J x = geoImag H.toKummerPresentation e x := rfl
  obtain ⟨O⟩ := geo_orientation H e J hJ hs
  let _ := zariski P
  let Z := {x | eval (P x) p = 0}
  have hZ : @IsClosed _ (zariski P) Z := by
    rw [← isOpen_compl_iff]
    exact basic_open P hp
  have hs' : S ∩ Z ⊂ S := by
    obtain ⟨x,hx,hx'⟩ := h₀
    exact ⟨inter_subset_left,fun h => hx' (h hx).2⟩
  have hc := hs.closed.inter hZ
  have hn : geoCycleMeasure H e S (geoPeriodicLift H e (S ∩ Z)) = 0 := by
    rw [geoCycleMeasure,Measure.restrict_apply (geoPeriodicLift_closed H e hc).measurableSet]
    exact measure_mono_null inter_subset_left (by
      rw [geoArea_apply,geo_proper_subset_null H e hs hc hs' (by linarith),mul_zero])
  have ha : ∀ᵐ x ∂geoCycleMeasure H e S, x ∉ geoPeriodicLift H e (S ∩ Z) :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using hn)
  have hw : ContDiff ℝ 2 w := geoWeightedSection_smooth H Q hQ e F t hp hF
  filter_upwards [ha,geoCycle_mem H e hs.closed,O.basis] with x hx hx' h
  have hv : eval (P (geoUniform H e x)) p ≠ 0 := fun hy => hx ⟨hx',hy⟩
  have hl (i) := geoWeightedSection_pair H Q hQ e he F hp hF ht hb hv
    (h.1.norm_eq_one (.inl i))
  change _ ≤ geoTangentialDiv H e S (∇ w) x
  rw [geoTangentialDiv,geoProjTrace_orthonormal h.1 h.2,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp_rw [geoGradient_derivative hw]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine le_trans (le_of_eq (by ring)) (hh.trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [← O.complex]; rfl

end
end Bogomolov