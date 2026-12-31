import Bogomolov.AbsolutePolynomial
import Bogomolov.ProjectiveIdeal

/-! Segre closedness, an inverse-ideal certificate, and the Tate limit
over all algebraic points of a projectively presented group. -/
open MvPolynomial Filter Topology
namespace Bogomolov
noncomputable section
variable {F I J A B : Type*} [Field F]

theorem closed_segre {p : A → I → F} {q : B → J → F}
    (hp : projectivelyClosed p) (hq : projectivelyClosed q) :
    projectivelyClosed (fun x : A × B => fun k : I × J => p x.1 k.1 * q x.2 k.2) := by
  intro z hn hz
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hn
  change z (i,j) ≠ 0 at hij
  have col : (fun a => z (a,j)) ≠ 0 := Function.ne_iff.mpr ⟨i,hij⟩
  have row : (fun b => z (i,b)) ≠ 0 := Function.ne_iff.mpr ⟨j,hij⟩
  obtain ⟨x,c,hc,hx⟩ := hp _ col (by
    rintro f ⟨⟨d,hd⟩,hf⟩
    have h := hz (rename (fun a => (a,j)) f)
      ⟨⟨d,hd.rename_isHomogeneous⟩, by
        rintro ⟨x,y⟩
        rw [eval_rename]
        change eval (fun a => p x a * q y j) f = 0
        rw [show (fun a => p x a * q y j) = q y j • p x from funext fun _ => mul_comm _ _,
          hd.eval_smul, hf, mul_zero]⟩
    rw [eval_rename] at h
    exact h)
  obtain ⟨y,e,he,hy⟩ := hq _ row (by
    rintro f ⟨⟨d,hd⟩,hf⟩
    have h := hz (rename (fun b => (i,b)) f)
      ⟨⟨d,hd.rename_isHomogeneous⟩, by
        rintro ⟨x,y⟩
        rw [eval_rename]
        change eval (p x i • q y) f = 0
        rw [hd.eval_smul, hf, mul_zero]⟩
    rw [eval_rename] at h
    exact h)
  refine ⟨(x,y), c * e / z (i,j), div_ne_zero (mul_ne_zero hc he) hij, ?_⟩
  funext ⟨a,b⟩
  have hminor := hz (X (a,b) * X (i,j) - X (a,j) * X (i,b))
    ⟨⟨1+1, ((isHomogeneous_X F _).mul (isHomogeneous_X F _)).sub
      ((isHomogeneous_X F _).mul (isHomogeneous_X F _))⟩, by
      rintro ⟨x',y'⟩
      simp only [map_sub,map_mul,eval_X]
      ring⟩
  simp only [map_sub,map_mul,eval_X,sub_eq_zero] at hminor
  change z (a,b) = c * e / z (i,j) * (p x a * q y b)
  have hxa : z (a,j) = c * p x a := congrFun hx a
  have hyb : z (i,b) = e * q y b := congrFun hy b
  rw [hxa,hyb] at hminor
  field_simp
  linear_combination hminor

variable [AddCommGroup A] [Fintype I] {P : A → I → F}

/-- Projective equations for (x,y) ↦ (x+y,x-y) in Segre coordinates.
The defining fields involve no heights and no lower ideal certificate. -/
structure KummerPresentation (P : A → I → F) where
  nonzero : ∀ x, P x ≠ 0
  closed : projectivelyClosed P
  forms : (I × I) → MvPolynomial (I × I) F
  quadratic : ∀ i, (forms i).IsHomogeneous 2
  image : ∀ x y, ∃ c : F, c ≠ 0 ∧
    (fun i => (forms i).eval (segre P x y)) = c • segre P (x+y) (x-y)

variable [IsAlgClosed F]

def KummerPresentation.equationsOfAddition (E : KummerPresentation P) :
    AdditionEquations P := by
  have h := homogeneous_certificate (closed_segre E.closed E.closed) E.forms E.quadratic (by
    rintro ⟨x,y⟩
    obtain ⟨c,hc,hxy⟩ := E.image x y
    change (fun i => (E.forms i).eval (segre P x y)) ≠ 0
    rw [hxy]
    apply smul_ne_zero hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (E.nonzero (x+y))
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (E.nonzero (x-y))
    exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩)
  exact ⟨E.nonzero, E.forms, h.choose, h.choose_spec.choose, E.quadratic,
    h.choose_spec.choose_spec.1, E.image, fun x y => h.choose_spec.choose_spec.2 (x,y)⟩

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem KummerPresentation.approx (E : KummerPresentation P) :
    ∃ C, ApproxQuad (fun x => absHeight (P x)) C :=
  E.equationsOfAddition.absApprox

/-- The projective coordinates represent a positive integral multiple
of the rational symmetric polarization. -/
def canonical (P : A → I → F) (m : ℕ) (x : A) : ℝ :=
  tate (fun y => absHeight (P y)) x / m

theorem KummerPresentation.limit (E : KummerPresentation P) (m : ℕ) (x : A) :
    Tendsto (fun n : ℕ => (1/4:ℝ)^n * absHeight (P ((2^n : ℕ) • x)) / m)
      atTop (𝓝 (canonical P m x)) :=
  (tate_limit E.approx.choose_spec x).div_const _

theorem KummerPresentation.nonneg (E : KummerPresentation P) (m : ℕ) (x : A) :
    0 ≤ canonical P m x :=
  div_nonneg (tate_nonnegative E.approx.choose_spec (fun _ => absHeight_nonneg _) x)
    (by positivity)

theorem KummerPresentation.smul (E : KummerPresentation P) (m n : ℕ) (x : A) :
    canonical P m (n • x) = (n:ℝ)^2 * canonical P m x := by
  unfold canonical
  rw [tate_nsmul E.approx.choose_spec, mul_div_assoc]

theorem KummerPresentation.parallelogram (E : KummerPresentation P) (m : ℕ) (x y : A) :
    canonical P m (x+y) + canonical P m (x-y) =
      2 * (canonical P m x + canonical P m y) := by
  unfold canonical
  rw [← add_div, ← add_div, tate_parallelogram E.approx.choose_spec, mul_div_assoc]

end
end Bogomolov
