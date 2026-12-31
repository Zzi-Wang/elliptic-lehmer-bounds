import Bogomolov.ArithFiberRows
import Bogomolov.OrbitIndex

/-! The signed model before deleting duplicate coordinate functions.
Each row is a product of prescribed orbit coordinates of the two
points and of the image of their sum or difference. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {A I F : Type*} [Field F] [AddCommGroup A] {P : A → I → F}

def arithFullBase (P : A → I → F) (u : A →+ A) (σ : Bool) (k b l : ℕ) :=
  scaledDiagonal (lawSeries (orbitPair P k ∘ u) σ) (segreSquare (orbitPair P k)) b l

theorem arithFullBase_nonzero (hp : ∀ x, P x ≠ 0) (u : A →+ A) (σ : Bool) (k b l : ℕ) :
    ∀ x, arithFullBase P u σ k b l x ≠ 0 := by
  have ht : ∀ x, lawSeries (orbitPair P k ∘ u) σ x ≠ 0 := by
    cases σ <;> exact fun _ => orbitPair_nonzero hp k _
  exact scaledDiagonal_nonzero ht (geo_segre_nonzero (orbitPair_nonzero hp k)) b l

theorem arithFullBase_inverse (hp : ∀ x, P x ≠ 0) (u : A →+ A) (σ : Bool) (k b : ℕ)
    {l : ℕ} (hl : 0 < l) :
    ∃ d, RegularSeries (arithFullBase P u σ k b l) (segreSquare P) d := by
  let q := orbitPair P k
  have hq := orbitPair_nonzero hp k
  have ht : ∀ x, lawSeries (q ∘ u) σ x ≠ 0 := by
    cases σ <;> exact fun _ => hq _
  have h₀ := metricSeries_inverse hl (geo_segre_nonzero hq)
  have h₁ : RegularSeries q P 1 := (RegularSeries.refl _).pad (fun _ => hp _)
  exact ⟨_,(h₀.pad (Q := seriesPower (lawSeries (q ∘ u) σ) b)
    (fun x => veronese_ne b (ht x))).trans (h₁.square hq)⟩

variable [Fintype I] [IsAlgClosed F] (H : PolarizedModel P)

include H in
theorem arithFullBase_regular {u : A →+ A} {d : ℕ} (hu : RegularSeries P (P ∘ u) d)
    (σ : Bool) (k b l : ℕ) :
    ∃ e, RegularSeries (segreSquare P) (arithFullBase P u σ k b l) e := by
  have h₀ := hu.trans ((H.orbitPair_regular k).pull u)
  have h₁ := ((H.orbitPair_regular k).square H.nonzero).power l
  cases σ
  · exact ⟨_,((H.difference_pull h₀).power b).diagonal h₁⟩
  · exact ⟨_,((H.sum_pull h₀).power b).diagonal h₁⟩

variable [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem arith_law_rows (u : geoEndRing H) (σ : Bool) (k : ℕ) :
    sectionSet ((H.orbitEnd k u.val).signed σ).coords =
      sectionSet (lawSeries (orbitPair P k ∘ u.val) σ) := by
  have h₀ : sectionSet (H.orbitEnd k u.val).coords =
      sectionSet (orbitPair P k ∘ u.val) := by
    unfold PolarizedModel.orbitEnd PolarizedModel.orbitFamily
    rw [sectionFamily_pull,SectionFamily.sectionSet_coords]
    rfl
  have aux (g : A × A → A) :
      sectionSet ((H.orbitEnd k u.val).pull g).coords =
        sectionSet ((orbitPair P k ∘ u.val) ∘ g) := by
    rw [SectionFamily.pull_coords,sectionSet_comp,h₀]
    exact (sectionSet_comp _ _).symm
  cases σ
  · exact aux (fun x => x.1-x.2)
  · exact aux (fun x => x.1+x.2)

theorem arith_square_rows (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ) :
    sectionSet (squareBase H u W σ k) = sectionSet (arithFullBase P u.val σ k W.b W.l) := by
  unfold squareBase signedBase arithFullBase
  rw [sectionSet_scaled,sectionSet_scaled,arith_law_rows H u σ k]
  rfl

end
end Bogomolov
