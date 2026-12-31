import Bogomolov.ArithToricIndex
import Bogomolov.ArithSplit

/-! Coefficient spaces for adelic line divisors with fixed support.
The arithmetic products are the ones computed by the local recursion. -/
namespace Bogomolov
open Filter Finset NumberField
noncomputable section

structure LineAtlas (K I J : Type*) [Field K] where
  point : I → Option K
  support : Finset (AbsoluteValue K ℝ)
  knot : support → J → ℝ

variable {I J K : Type*} [Field K] (A : LineAtlas K I J)

abbrev LineAtlas.Coefficients := (I → ℝ) × (A.support → ℝ) × (A.support → J → ℝ)

open scoped Classical in
def LineAtlas.metric (x : A.Coefficients) (v : AbsoluteValue K ℝ) : RadialMetric J :=
  if h : v ∈ A.support then
    ⟨x.2.1 ⟨v,h⟩,A.knot ⟨v,h⟩,x.2.2 ⟨v,h⟩⟩
  else RadialMetric.trivial J

variable [NumberField K]

def LineAtlas.divisor (x : A.Coefficients) : LineDivisor K I J where
  point := A.point
  coeff := x.1
  metric := A.metric x
  model := by
    intro _
    classical
    have h : ∀ᶠ v : FinitePlace K in cofinite, v.val ∉ A.support := by
      apply eventually_cofinite.mpr
      have hi : Function.Injective (fun v : FinitePlace K => v.val) :=
        fun _ _ he => Subtype.ext he
      exact (A.support.finite_toSet.preimage hi.injOn).subset
        (fun _ hv => Classical.byContradiction hv)
    exact h.mono fun _ hv => by funext; simp [metric,hv,RadialMetric.trivial,RadialMetric.potential]

variable [Fintype I] [Fintype J]
    (x y z : A.Coefficients) (v : AbsoluteValue K ℝ) (r : ℝ)

omit [Fintype I] in
theorem LineAtlas.potential_add (t : ℝ) :
    ((A.divisor (x+y)).metric v).potential t =
      ((A.divisor x).metric v).potential t + ((A.divisor y).metric v).potential t := by
  classical
  by_cases hv : v ∈ A.support
  · simp only [divisor,metric,dite_eq_left hv,RadialMetric.potential,Prod.snd_add,Prod.fst_add,
      Pi.add_apply,add_mul,sum_add_distrib]
    ring
  · simp [divisor,metric,hv,RadialMetric.trivial,RadialMetric.potential]

omit [Fintype I] in
theorem LineAtlas.potential_smul (t : ℝ) :
    ((A.divisor (r • x)).metric v).potential t = r * ((A.divisor x).metric v).potential t := by
  classical
  by_cases hv : v ∈ A.support
  · simp only [divisor,metric,dite_eq_left hv,RadialMetric.potential,Prod.smul_snd,Prod.smul_fst,
      Pi.smul_apply,smul_eq_mul,mul_assoc,mul_add,mul_sum]
  · simp [divisor,metric,hv,RadialMetric.trivial,RadialMetric.potential]

omit [Fintype J] in
theorem LineAtlas.degree_add :
    (A.divisor (x+y)).degree = (A.divisor x).degree + (A.divisor y).degree := by
  simp only [LineDivisor.degree,divisor,Prod.fst_add,Pi.add_apply,sum_add_distrib]

omit [Fintype J] in
theorem LineAtlas.degree_smul :
    (A.divisor (r • x)).degree = r * (A.divisor x).degree := by
  simp only [LineDivisor.degree,divisor,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem LineAtlas.height_add :
    (A.divisor (x+y)).height = (A.divisor x).height + (A.divisor y).height := by
  unfold LineDivisor.height
  simp_rw [A.potential_add x y]
  rw [placeMean_add (A.divisor x).potential_support (A.divisor y).potential_support]
  have he : (A.divisor (x+y)).horizontalHeight =
      (A.divisor x).horizontalHeight + (A.divisor y).horizontalHeight := by
    simp only [LineDivisor.horizontalHeight,divisor,Prod.fst_add,Pi.add_apply,add_mul,
      sum_add_distrib]
  rw [he]
  ring

theorem LineAtlas.height_smul :
    (A.divisor (r • x)).height = r * (A.divisor x).height := by
  unfold LineDivisor.height
  simp_rw [A.potential_smul x]
  rw [placeMean_mul,mul_add]
  simp only [LineDivisor.horizontalHeight,divisor,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
    mul_assoc,mul_sum]


omit [Fintype I] in
theorem LineAtlas.pair_add :
    ((A.divisor (x+y)).metric v).pair ((A.divisor z).metric v) =
      ((A.divisor x).metric v).pair ((A.divisor z).metric v) +
      ((A.divisor y).metric v).pair ((A.divisor z).metric v) := by
  unfold RadialMetric.pair
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [A.potential_add,A.potential_add];ring

omit [Fintype I] in
theorem LineAtlas.pair_smul :
    ((A.divisor (r • x)).metric v).pair ((A.divisor z).metric v) =
      r * ((A.divisor x).metric v).pair ((A.divisor z).metric v) := by
  unfold RadialMetric.pair
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [A.potential_smul,A.potential_smul];ring

theorem LineAtlas.inter_add :
    (A.divisor (x+y)).inter (A.divisor z) =
      (A.divisor x).inter (A.divisor z) + (A.divisor y).inter (A.divisor z) := by
  simp only [LineDivisor.inter_formula,A.degree_add,A.height_add,A.pair_add]
  rw [placeMean_add ((A.divisor x).pair_support (A.divisor z))
    ((A.divisor y).pair_support (A.divisor z))]
  ring

theorem LineAtlas.inter_smul :
    (A.divisor (r • x)).inter (A.divisor z) = r * (A.divisor x).inter (A.divisor z) := by
  simp only [LineDivisor.inter_formula,A.degree_smul,A.height_smul,A.pair_smul]
  rw [placeMean_mul]
  ring


def LineAtlas.sectionPairing : SectionPairing A.Coefficients where
  degree := {
    toFun := fun u => (A.divisor u).degree
    map_add' := A.degree_add
    map_smul' := fun t u => A.degree_smul u t }
  ar := LinearMap.mk₂ ℝ (fun u w => (A.divisor u).inter (A.divisor w))
    A.inter_add (fun t u w => A.inter_smul u w t)
    (fun u w p => by
      rw [LineDivisor.inter_symm,A.inter_add,
        LineDivisor.inter_symm (A.divisor w),LineDivisor.inter_symm (A.divisor p)])
    (fun t u w => by
      rw [LineDivisor.inter_symm,A.inter_smul,LineDivisor.inter_symm (A.divisor w)]
      rfl)
  sym := fun _ _ => LineDivisor.inter_symm _ _

theorem LineAtlas.section_index : A.sectionPairing.Index :=
  fun _ h => LineDivisor.index _ h

def LineAtlas.square : TripleForm (A.Coefficients × A.Coefficients) :=
  A.sectionPairing.square A.section_index

theorem LineAtlas.square_index {L : A.Coefficients × A.Coefficients}
    (hL : A.square.nef L) (hn : L ≠ 0) : A.square.IndexAt L :=
  A.sectionPairing.square_index A.section_index hL hn

theorem LineAtlas.square_diagonal :
    A.square.geo (x,x) (y,y) = 2 * (A.divisor x).degree * (A.divisor y).degree :=
  A.sectionPairing.square_degree A.section_index x y

theorem LineAtlas.square_product :
    A.square.ar (x,x) (y,y) (z,z) = 2 * (
      (A.divisor x).inter (A.divisor y) * (A.divisor z).degree +
      (A.divisor x).inter (A.divisor z) * (A.divisor y).degree +
      (A.divisor y).inter (A.divisor z) * (A.divisor x).degree) :=
  A.sectionPairing.square_product A.section_index x y z

end
end Bogomolov
