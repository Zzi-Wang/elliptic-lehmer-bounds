import Bogomolov.MetricFSTensor

/-! The symmetric pair of translates by ±y is represented by a genuine
base-point-free quadratic system. Tensoring finitely many such systems
and retaining the original coordinates gives a closed graph embedding
whose Fubini--Study potential is the sum of the translated potentials
up to a constant. -/

open MvPolynomial
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {I A α : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

def shiftPairForms (y : A) (k : I × I) : MvPolynomial I ℂ :=
  aeval (fun t : I × I => C (P y t.2) * X t.1) (H.rigidAddition.forms k)

omit [DecidableEq I] [Fintype I] in
theorem shiftPairForms_degree (y : A) (k : I × I) :
    (shiftPairForms H y k).IsHomogeneous 2 :=
  (H.rigidAddition.homogeneous k).aeval _ fun _ => isHomogeneous_C_mul_X ..

omit [DecidableEq I] [Fintype I] in
theorem shiftPairForms_value (x y : A) :
    formsEval (shiftPairForms H y) (P x) = H.rigidAddition.act (segre P x y) := by
  let f := fun t : I × I => C (P y t.2) * X t.1
  have e : (fun t => eval (P x) (f t)) = segre P x y := by
    ext; simp [f,segre,mul_comm]
  funext k
  change eval (P x) (aeval f (H.rigidAddition.forms k)) = _
  rw [eval_substitute,e]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem shiftPairForms_ne (y x : A) : formsEval (shiftPairForms H y) (P x) ≠ 0 := by
  rw [shiftPairForms_value]
  obtain ⟨c,hc,he⟩ := H.rigidAddition.image (x,y)
  change H.rigidAddition.act (segre P x y) = c • segre P (x+y) (x-y) at he
  rw [he]
  exact smul_ne_zero hc (boxCoords_ne (H.nonzero (x+y)) (H.nonzero (x-y)))

def basePotential := fsDifference H Q X 1

def shiftAdjustment (y : polarizationSpace H) :=
  2 * (Q.green complexValue (P (geoExp H y)) - Q.green complexValue (P 0))

theorem basePotential_smooth (hQ : Q.represents P) : ContDiff ℝ ∞ (basePotential H Q) := by
  have h (x : A) : formsEval (X : I → MvPolynomial I ℂ) (P x) = P x := funext fun _ => eval_X _
  exact fsDifference_smooth H Q X (isHomogeneous_X _)
    (fun x => (h x).symm ▸ H.nonzero x) hQ

theorem shiftPair_potential (hQ : Q.represents P) (x y : polarizationSpace H) :
    fsDifference H Q (shiftPairForms H (geoExp H y)) 2 x =
      basePotential H Q (x+y) + basePotential H Q (x-y) + shiftAdjustment H Q y := by
  obtain ⟨c,hc,he,hg⟩ := H.green_addition Q hQ (geoExp H x) (geoExp H y)
  let a := geoExp H x + geoExp H y
  let b := geoExp H x - geoExp H y
  change _ = c • boxCoords (P a) (P b) at he
  have h := hg complexValue
  unfold basePotential shiftAdjustment
  rw [fsDifference_formula H Q hQ _ (shiftPairForms_degree H _) (shiftPairForms_ne H _),
    shiftPairForms_value,he,metric_euclidean_scale (boxCoords_ne (H.nonzero a) (H.nonzero b)) hc,
    metric_euclidean_box (H.nonzero a) (H.nonzero b),
    fsDifference_coordinate H Q hQ,fsDifference_coordinate H Q hQ,map_add,map_sub,Nat.cast_ofNat]
  change Real.log ‖c‖ + _ = _ at h
  unfold a b
  linarith

variable [Fintype α] (s : α → polarizationSpace H)

def shiftTensor := metricTensor (fun i => shiftPairForms H (geoExp H (s i)))

def shiftDegree (α : Type*) [Fintype α] := 1 + Fintype.card α * 2

def shiftSystem := metricGraphForms (shiftTensor H s)

theorem shiftTensor_degree (i : α → I × I) :
    (shiftTensor H s i).IsHomogeneous (Fintype.card α*2) :=
  metricTensor_degree _ (fun _ => shiftPairForms_degree H _) i

theorem shiftSystem_degree (j : I × (α → I × I)) :
    (shiftSystem H s j).IsHomogeneous (shiftDegree α) :=
  metricGraphForms_degree _ (shiftTensor_degree H s) j

theorem shiftTensor_ne (x : A) : formsEval (shiftTensor H s) (P x) ≠ 0 :=
  metricTensor_ne _ (fun _ => shiftPairForms_ne H _ _)

theorem shiftSystem_value (x : A) :
    formsEval (shiftSystem H s) (P x) = metricGraph P (shiftTensor H s) x :=
  metricGraphForms_eval _ _

theorem shiftSystem_ne (x : A) : formsEval (shiftSystem H s) (P x) ≠ 0 := by
  rw [shiftSystem_value]
  exact metricGraph_ne _ H.nonzero (shiftTensor_ne H s) x

theorem shiftSystem_geometric [Nonempty α] {S : Set A}
    (hs : @IsClosed _ (zariski P) S) (hne : S.Nonempty) :
    let R := metricGraph P (shiftTensor H s)
    projectivelyClosed R ∧ zariski R = zariski P ∧
    (∀ x, R x ≠ 0) ∧ (∀ x y c, c ≠ (0:ℂ) → R x = c • R y → x = y) ∧
    dimension R S = dimension P S ∧
      projectiveDegree R S = (shiftDegree α : ℤ)^dimension P S * projectiveDegree P S := by
  classical
  have hd := shiftTensor_degree H s
  have hn := shiftTensor_ne H s
  exact ⟨metricGraph_closed _ hd hn H.closed,metricGraph_topology _ hd hn,
    metricGraph_ne _ H.nonzero hn,metricGraph_separates _ H.separates H.nonzero hn,
    metricGraph_degree _ hd hn H.closed H.nonzero (by positivity) hs hne⟩

theorem shiftSystem_potential [DecidableEq α] (hQ : Q.represents P)
    (x : polarizationSpace H) :
    fsDifference H Q (shiftSystem H s) (shiftDegree α) x =
    basePotential H Q x + ∑ i, (basePotential H Q (x+s i) + basePotential H Q (x-s i) +
      shiftAdjustment H Q (s i)) := by
  rw [shiftSystem,shiftDegree,
    fsDifference_graph H Q hQ _ (shiftTensor_degree H s) (shiftTensor_ne H s),
    shiftTensor,fsDifference_tensor H Q hQ _ (fun _ => shiftPairForms_degree H _)
      (fun _ => shiftPairForms_ne H _)]
  simp_rw [shiftPair_potential H Q hQ]
  rfl

end
end Bogomolov
