import Bogomolov.DenseHeight
import Bogomolov.Obstruction

/-! Geometric obstruction index in projective coordinates. The polarization
is O(1)/m on the embedded variety. Neither degrees nor dimensions are data. -/
namespace Bogomolov
noncomputable section

private theorem min_by_dimension {T : Type*} [Nonempty T] (d a : T → ℕ) (r : T → ℝ)
    (g : ℕ) (hd : ∀ i, d i ≤ g)
    (hr : ∀ i j, d i = d j → a i ≤ a j → r i ≤ r j) :
    ∃ i, ∀ j, r i ≤ r j := by
  have fin : (Set.range d).Finite := (Set.finite_Iic g).subset (by
    rintro _ ⟨i,rfl⟩
    exact hd i)
  have : Finite (Set.range d) := fin.to_subtype
  have : Nonempty (Set.range d) :=
    ⟨⟨d (Classical.arbitrary T),Set.mem_range_self _⟩⟩
  let D (k : Set.range d) := {n : ℕ | ∃ i, d i = k.val ∧ a i = n}
  have he (k : Set.range d) : (D k).Nonempty := by
    obtain ⟨i,h⟩ := k.prop
    exact ⟨_,i,h,rfl⟩
  choose b hb hc using fun k => show ∃ i, d i = k.val ∧ a i = sInf (D k)
    from Nat.sInf_mem (he k)
  obtain ⟨k,hk⟩ := Finite.exists_min fun l => r (b l)
  refine ⟨b k,fun j => ?_⟩
  let l : Set.range d := ⟨d j,Set.mem_range_self _⟩
  refine (hk l).trans (hr _ _ (hb l) ?_)
  rw [hc]
  exact Nat.sInf_le (show a j ∈ D l from ⟨j,rfl,rfl⟩)

variable {I F A : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} {S : Set A}

/-- Coordinates of a closed integral projective commutative group, with a
quadratic addition-difference map. Injectivity is on projective points. -/
structure PolarizedModel (P : A → I → F) extends KummerPresentation P where
  separates : ∀ x y : A, ∀ c : F, c ≠ 0 → P x = c • P y → x = y
  integral : @IsIrreducible A (zariski P) Set.univ

structure IntegralProper (P : A → I → F) (S : Set A) : Prop where
  closed : @IsClosed A (zariski P) S
  integral : @IsIrreducible A (zariski P) S
  proper : S ≠ Set.univ

def candidates (P : A → I → F) (S : Set A) :=
  {Z : Set A // S ⊆ Z ∧ IntegralProper P Z}

def ambientDim (P : A → I → F) := dimension P Set.univ

def geomDegree (P : A → I → F) (m : ℕ) (Z : Set A) : ℝ :=
  (projectiveDegree P Z : ℝ) / (m : ℝ) ^ dimension P Z

def relativeDegree (P : A → I → F) (m : ℕ) (Z : Set A) :=
  ratio (geomDegree P m Set.univ) (geomDegree P m Z) (ambientDim P - dimension P Z)

def delta (P : A → I → F) (m : ℕ) (S : Set A) : ℝ :=
  ⨅ Z : candidates P S, relativeDegree P m Z.val

theorem PolarizedModel.dim_lt (E : PolarizedModel P) (hS : IntegralProper P S) :
    dimension P S < ambientDim P :=
  dimension_strict P E.nonzero hS.integral.1 hS.closed E.integral
    (Set.ssubset_univ_iff.mpr hS.proper)

theorem PolarizedModel.degree_pos (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    {Z : Set A} (hZ : Z.Nonempty) : 0 < geomDegree P m Z := by
  have h := projectiveDegree_pos P E.nonzero hZ
  unfold geomDegree
  positivity

theorem PolarizedModel.ratio_pos (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    {Z : Set A} (hZ : Z.Nonempty) : 0 < relativeDegree P m Z :=
  Bogomolov.ratio_pos _ (E.degree_pos hm E.integral.1) (E.degree_pos hm hZ)

theorem PolarizedModel.minimum (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    (hS : IntegralProper P S) :
    ∃ Z : candidates P S, ∀ W : candidates P S,
      relativeDegree P m Z.val ≤ relativeDegree P m W.val := by
  have : Nonempty (candidates P S) := ⟨⟨S,Set.Subset.rfl,hS⟩⟩
  refine min_by_dimension (T := candidates P S) (fun Z => dimension P Z.val)
    (fun Z => (projectiveDegree P Z.val).toNat) (fun Z => relativeDegree P m Z.val) (ambientDim P)
    (fun Z => Nat.le_of_lt (E.dim_lt (S := Z.val) Z.prop.2)) ?_
  intro Z W hd ha
  have hz := projectiveDegree_pos P E.nonzero Z.prop.2.integral.1
  have hw := projectiveDegree_pos P E.nonzero W.prop.2.integral.1
  have hv := E.degree_pos hm E.integral.1
  have hle : projectiveDegree P Z.val ≤ projectiveDegree P W.val := by
    have h' := Int.ofNat_le.mpr ha
    rwa [Int.toNat_of_nonneg hz.le,Int.toNat_of_nonneg hw.le] at h'
  have hdeg : geomDegree P m Z.val ≤ geomDegree P m W.val := by
    unfold geomDegree
    rw [hd]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  unfold relativeDegree ratio
  rw [hd]
  exact Real.rpow_le_rpow (div_pos (E.degree_pos hm Z.prop.2.integral.1) hv).le
    (div_le_div_of_nonneg_right hdeg hv.le) (by positivity)

theorem PolarizedModel.delta_le (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    (Z : candidates P S) : delta P m S ≤ relativeDegree P m Z.val := by
  apply ciInf_le _ Z
  refine ⟨0,?_⟩
  rintro _ ⟨W,rfl⟩
  exact (E.ratio_pos hm W.prop.2.integral.1).le

theorem PolarizedModel.delta_attained (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    (hS : IntegralProper P S) :
    ∃ Z : candidates P S, delta P m S = relativeDegree P m Z.val := by
  have : Nonempty (candidates P S) := ⟨⟨S,Set.Subset.rfl,hS⟩⟩
  obtain ⟨Z,hZ⟩ := E.minimum hm hS
  exact ⟨Z,le_antisymm (E.delta_le hm Z) (le_ciInf hZ)⟩

theorem PolarizedModel.delta_pos (E : PolarizedModel P) {m : ℕ} (hm : 0 < m)
    (hS : IntegralProper P S) : 0 < delta P m S := by
  obtain ⟨Z,he⟩ := E.delta_attained hm hS
  rw [he]
  exact E.ratio_pos hm Z.prop.2.integral.1

end
end Bogomolov
