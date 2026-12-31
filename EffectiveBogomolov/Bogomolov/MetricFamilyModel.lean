import Bogomolov.MetricFamilyRegular
import Bogomolov.MetricTensorPower

/-! A tensor family containing an identity factor defines a genuine
polarized projective group. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F ι : Type*} [Field F] [Fintype ι] [AddCommGroup A]
    {P : A → I → F} (u : ι → AddMonoid.End A)

def metricFamilyPair (w : ι → I × J) := (fun k => (w k).1,fun k => (w k).2)
def metricFamilyJoin (t : (ι → I) × (ι → J)) := fun k => (t.1 k,t.2 k)

theorem metricFamily_segre (P : A → I → F) (x y : A) :
    metricTensorPoint (fun i => segre P (u i x) (u i y)) =
      segre (metricFamily P u) x y ∘ metricFamilyPair := by
  funext k
  exact Finset.prod_mul_distrib

theorem metricFamily_separates (hp : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)
    (h : ∃ i, u i = 1) (x y : A) (c : F) (hc : c ≠ 0)
    (he : metricFamily P u x = c • metricFamily P u y) : x = y := by
  classical
  obtain ⟨i,hi⟩ := h
  choose w hw using fun j => Function.ne_iff.mp (hp (u j x))
  let a := fun z => ∏ j ∈ Finset.univ.erase i, P (u j z) (w j)
  have ha : a x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hw _
  have he' : a x • P x = c • a y • P y := by
    rw [show a x • P x = _ from (metricFamily_row u i hi P w x).symm,he]
    exact congrArg (fun b => c • b) (metricFamily_row u i hi P w y)
  have hy : a y ≠ 0 := by
    intro hh
    rw [hh,zero_smul,smul_zero] at he'
    exact smul_ne_zero ha (hp x) he'
  apply hs x y ((a x)⁻¹ * (c * a y)) (mul_ne_zero (inv_ne_zero ha) (mul_ne_zero hc hy))
  rw [mul_smul,mul_smul,← he',inv_smul_smul₀ ha]

variable [Fintype I] (H : PolarizedModel P) {d : ℕ}
    (hR : RegularSeries P (metricFamily P u) d) (h : ∃ i, u i = 1)

def metricFamily_model (hR : RegularSeries P (metricFamily P u) d) (h : ∃ i, u i = 1) :
    PolarizedModel (metricFamily P u) := by
  classical
  let f := metricTensorPoint_forms ι H.forms H.quadratic
  let q := f.choose
  refine ⟨⟨metricFamily_nonzero H.nonzero u,metricFamily_closed u hR h H.closed H.nonzero,
    fun k => rename metricFamilyPair (q (metricFamilyJoin k)),
    fun k => (f.choose_spec.1 _).rename_isHomogeneous,?_⟩,
    metricFamily_separates u H.nonzero H.separates h,?_⟩
  · intro x y
    choose c hc he using fun i => H.image (u i x) (u i y)
    have ht := f.choose_spec.2 (fun i => segre P (u i x) (u i y))
    have hu (i) : formsEval H.forms (segre P (u i x) (u i y)) =
        c i • segre P (u i (x+y)) (u i (x-y)) := by rw [map_add,map_sub]; exact he i
    simp_rw [hu] at ht
    rw [metricTensorPoint_smul,metricFamily_segre,metricFamily_segre] at ht
    refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),?_⟩
    funext k
    rw [eval_rename]
    exact congrFun ht (metricFamilyJoin k)
  · rw [metricFamily_topology u hR h H.nonzero]
    exact H.integral

include H hR h in
theorem metricFamily_dimension : dimension (metricFamily P u) univ = ambientDim P := by
  classical
  have hi := hR.irreducible H.integral
  exact le_antisymm
    (hR.dimension_le H.nonzero (metricFamily_nonzero H.nonzero u) H.integral)
    ((metricFamily_inverse u H.nonzero h).dimension_le (metricFamily_nonzero H.nonzero u)
      H.nonzero hi)

variable [CharZero F] [IsAlgClosed F] (v : ι → GeoAlgebraicEnd P)

def metricFamilyAlgebraicModel (hv : ∃ i, (v i).toAddMonoidHom = AddMonoidHom.id A) :
    PolarizedModel (metricFamily P (fun i => (v i).toAddMonoidHom)) :=
  metricFamily_model _ H (metricFamily_algebraic H.toKummerPresentation v).choose_spec hv

end
end Bogomolov
