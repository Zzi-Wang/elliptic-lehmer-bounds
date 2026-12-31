import Bogomolov.BaseChange
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Absolute projective height on tuples in an algebraic extension of ℚ.
The field chosen for a tuple is allowed to depend on the tuple. -/
namespace Bogomolov
open IntermediateField Module
noncomputable section

variable {I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

section
variable [Finite I] (x : I → F)

def fieldOfCoords : IntermediateField ℚ F := adjoin ℚ (Set.range x)

instance fieldOfCoords_nf : NumberField (fieldOfCoords x) := by
  have : Finite (Set.range x) := (Set.finite_range x).to_subtype
  have : FiniteDimensional ℚ (fieldOfCoords x) :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact {}

def coords (i : I) : fieldOfCoords x :=
  ⟨x i, subset_adjoin ℚ (Set.range x) (Set.mem_range_self i)⟩

def absHeight : ℝ := normalizedHeight (coords x)

theorem absHeight_nonneg : 0 ≤ absHeight x :=
  div_nonneg (Height.logHeight_nonneg _) (by positivity)

theorem absHeight_coe (K : IntermediateField ℚ F) [NumberField K] (y : I → K) :
    absHeight (fun i => (y i : F)) = normalizedHeight y := by
  let x' : I → F := fun i => y i
  have h : fieldOfCoords x' ≤ K := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (y i).property
  let _ : Algebra (fieldOfCoords x') K := (inclusion h).toAlgebra
  exact (normalizedHeight_baseChange K (coords x')).symm

theorem absHeight_pow (n : ℕ) : absHeight (x ^ n) = n * absHeight x := by
  have eq : x ^ n = fun i => (((coords x ^ n) i) : F) := by
    funext i
    simp [coords]
  rw [eq, absHeight_coe]
  unfold absHeight normalizedHeight
  rw [Height.logHeight_pow, mul_div_assoc]

theorem absHeight_tensor (hx : x ≠ 0) (n : ℕ) :
    absHeight (fun p : Fin n → I => ∏ a, x (p a)) = n * absHeight x := by
  have eq : (fun p : Fin n → I => ∏ a, x (p a)) =
      fun p : Fin n → I => ((∏ a, coords x (p a) : fieldOfCoords x) : F) := by
    ext p
    simp [coords]
  have hx' : coords x ≠ 0 := by
    intro h
    exact hx (congrArg (fun f : I → fieldOfCoords x => fun i => (f i : F)) h)
  rw [eq, absHeight_coe]
  unfold absHeight normalizedHeight
  rw [Height.logHeight_fun_prod_eq (x := fun _ : Fin n => coords x) (fun _ => hx')]
  simp [mul_div_assoc]

end

/-- A single common field can be used for any two finite families of coordinates. -/
theorem common_field [Finite I] [Finite J] (x : I → F) (y : J → F) :
    ∃ (K : IntermediateField ℚ F) (_ : NumberField K) (x' : I → K) (y' : J → K),
      x = (fun i => (x' i : F)) ∧ y = (fun j => (y' j : F)) := by
  let z := Sum.elim x y
  exact ⟨fieldOfCoords z, inferInstance, fun i => coords z (.inl i),
    fun j => coords z (.inr j), rfl, rfl⟩

theorem absHeight_segre [Finite I] [Finite J] {x : I → F} {y : J → F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    absHeight (fun p : I × J => x p.1 * y p.2) = absHeight x + absHeight y := by
  obtain ⟨K,_,a,b,rfl,rfl⟩ := common_field x y
  have ha : a ≠ 0 := by rintro rfl; exact hx rfl
  have hb : b ≠ 0 := by rintro rfl; exact hy rfl
  change absHeight (fun p : I × J => ((a p.1 * b p.2 : K) : F)) = _
  rw [absHeight_coe, absHeight_coe, absHeight_coe]
  unfold normalizedHeight
  rw [Height.logHeight_fun_mul_eq ha hb, add_div]

theorem absHeight_smul [Finite I] (x : I → F) {c : F} (hc : c ≠ 0) :
    absHeight (c • x) = absHeight x := by
  obtain ⟨K,_,a,b,rfl,hb⟩ := common_field x (fun _ : Unit => c)
  have h : c = (b () : F) := congrFun hb ()
  have hne : b () ≠ 0 := by
    intro he
    exact hc (h.trans (congrArg (fun t : K => (t : F)) he))
  rw [h]
  change absHeight (fun i => (((b () • a) i) : F)) = _
  rw [absHeight_coe, absHeight_coe]
  unfold normalizedHeight
  rw [Height.logHeight_smul_eq_logHeight _ hne]

theorem absHeight_linear [Fintype I] [Finite J] (A : J × I → F) (x : I → F) :
    absHeight (fun j => ∑ i, A (j,i) * x i) ≤
      Real.log (Nat.card I) + absHeight A + absHeight x := by
  obtain ⟨K,_,a,b,rfl,rfl⟩ := common_field A x
  have he : (fun j => ∑ i, (a (j,i) : F) * (b i : F)) =
      fun j => ((∑ i, a (j,i) * b i : K) : F) := by
    ext j
    simp
  rw [he, absHeight_coe, absHeight_coe, absHeight_coe]
  unfold normalizedHeight
  have h := Height.logHeight_linearMap_apply_le a b
  rw [NumberField.totalWeight_eq_finrank] at h
  have hk : 0 < finrank ℚ K := Module.finrank_pos
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (finrank ℚ K : ℝ))).trans
    (le_of_eq (by rw [add_div, add_div]; field_simp))
end
end Bogomolov
