import Bogomolov.Plucker
import Bogomolov.DenseHeight
import Mathlib.LinearAlgebra.StdBasis

/-! Evaluation in each homogeneous degree, with small points chosen
after arbitrary iterates of doubling. -/
namespace Bogomolov
open MvPolynomial Module Set
noncomputable section
variable {A I J F : Type*} [Field F]

theorem eval_substitute (g : J → MvPolynomial I F) (x : I → F) (p : MvPolynomial J F) :
    eval x (aeval g p) = eval (fun j => eval x (g j)) p := by
  simp only [← aeval_eq_eval,comp_aeval_apply]

theorem regular_continuous {B : Type*} {P : A → I → F} {Q : B → J → F} {u : A → B}
    {m : ℕ} (p : J → MvPolynomial I F) (hm : ∀ j, (p j).IsHomogeneous m)
    (hu : ∀ x, ∃ c : F, c ≠ 0 ∧ (fun j => eval (P x) (p j)) = c • Q (u x)) :
    @Continuous A B (zariski P) (zariski Q) u := by
  rw [continuous_def]
  intro S hS x hx
  obtain ⟨d,f,hf,hx',h⟩ := hS (u x) hx
  have he (y : A) : eval (P y) (aeval p f) ≠ 0 ↔ eval (Q (u y)) f ≠ 0 := by
    obtain ⟨c,hc,hc'⟩ := hu y
    rw [eval_substitute,hc',hf.eval_smul,mul_ne_zero_iff]
    exact and_iff_right (pow_ne_zero _ hc)
  exact ⟨m*d,aeval p f,hf.aeval p hm,(he x).mpr hx',fun y hy => h _ ((he y).mp hy)⟩

def veronese (n : ℕ) (x : I → F) (u : Fin n → I) : F := ∏ i, x (u i)

theorem veronese_ne (n : ℕ) {x : I → F} (hx : x ≠ 0) : veronese n x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨fun _ => i, Finset.prod_ne_zero_iff.mpr fun _ _ => hi⟩

variable [Fintype I]

theorem dual_veronese (n : ℕ) (f : ((Fin n → I) → F) →ₗ[F] F) :
    ∃ p : MvPolynomial I F, p.IsHomogeneous n ∧ ∀ x, eval x p = f (veronese n x) := by
  classical
  let b := Pi.basisFun F (Fin n → I)
  let t (u : Fin n → I) : MvPolynomial I F := ∏ i, X (u i)
  refine ⟨∑ u, C (f (b u)) * t u, ?_,fun x => ?_⟩
  · apply IsHomogeneous.sum
    intro u _
    apply IsHomogeneous.C_mul
    have hh := IsHomogeneous.prod Finset.univ (fun i => X (u i)) (fun _ => 1)
      (fun i _ => isHomogeneous_X F (u i))
    simpa [t] using hh
  · have he := congrArg f (b.sum_repr (veronese n x))
    simp only [map_sum,map_smul,smul_eq_mul,b,Pi.basisFun_repr] at he
    simp only [map_sum,map_mul,eval_C,t,map_prod,eval_X]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans he

def evaluationSpace {Y : Type*} (P : Y → I → F) (n : ℕ) :=
  Submodule.span F (range (fun y => veronese n (P y)))

theorem span_dense_evaluations {Y : Type*} [TopologicalSpace Y] {P : A → I → F}
    {u : Y → A} (hu : @Continuous Y A _ (zariski P) u) (n : ℕ)
    {S : Set Y} (hd : Dense S) :
    evaluationSpace (fun x : S => P (u x)) n = evaluationSpace (P ∘ u) n := by
  let _ : TopologicalSpace A := zariski P
  unfold evaluationSpace
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    by_contra he
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem he
    obtain ⟨p,hp,heq⟩ := dual_veronese n f
    have hx : x ∈ u ⁻¹' {y | eval (P y) p ≠ 0} := by
      change eval (P (u x)) p ≠ 0
      rw [heq]
      exact hf
    obtain ⟨z,hz,hzs⟩ := dense_iff_inter_open.mp hd _ ((basic_open P hp).preimage hu) ⟨x,hx⟩
    change eval (P (u z)) p ≠ 0 at hz
    rw [heq] at hz
    exact hz (hker (Submodule.subset_span ⟨⟨z,hzs⟩,rfl⟩))

variable [AddCommGroup A] {P : A → I → F}

omit [Fintype I] in
theorem KummerPresentation.quartic (H : KummerPresentation P) :
    ∃ p : I → MvPolynomial I F, (∀ i, (p i).IsHomogeneous 4) ∧
      ∀ x, ∃ c : F, c ≠ 0 ∧ (fun i => eval (P x) (p i)) = c • P (2 • x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (H.nonzero 0)
  let g (k : I × I) : MvPolynomial I F := X k.1 * X k.2
  have hg (k : I × I) : (g k).IsHomogeneous 2 :=
    (isHomogeneous_X F _).mul (isHomogeneous_X F _)
  refine ⟨fun i => aeval g (H.forms (i,j)), fun i => (H.quadratic _).aeval g hg,fun x => ?_⟩
  obtain ⟨c,hc,h⟩ := H.image x x
  rw [sub_self] at h
  refine ⟨c * P 0 j,mul_ne_zero hc hj,?_⟩
  funext i
  rw [eval_substitute,show (fun k => eval (P x) (g k)) = segre P x x by ext; simp [g,segre],
    two_smul]
  have he := congrFun h (i,j)
  change eval _ _ = c * (P (x+x) i * P 0 j) at he
  rw [he]
  change _ = (c*P 0 j)*P (x+x) i
  ring

omit [Fintype I] in
theorem KummerPresentation.double_continuous (H : KummerPresentation P) (k : ℕ) :
    @Continuous A A (zariski P) (zariski P) (fun x => (2^k : ℕ) • x) := by
  let _ : TopologicalSpace A := zariski P
  obtain ⟨p,hp,he⟩ := H.quartic
  have hd := regular_continuous (P := P) (Q := P) (u := fun x => 2 • x) p hp he
  induction k with
  | zero => simp only [pow_zero,one_smul]; exact continuous_id
  | succ k ih =>
    simp_rw [pow_succ',mul_smul]
    exact hd.comp ih

end
end Bogomolov
