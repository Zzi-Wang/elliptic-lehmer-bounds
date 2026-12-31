import Bogomolov.MetricRigidLift
import Bogomolov.AdditionGeometry

/-! Segre products of projective group presentations and their cones.
A pair of homogeneous tuples of the same degree induces a tuple of that
degree on the product, by matching the factors in ordered monomials. -/

open MvPolynomial Set
namespace Bogomolov
noncomputable section

variable {I J K A B U V : Type*} [Field K] {d : ℕ}
    {P : A → I → K} {R : B → J → K}

def boxCoords (x : I → K) (y : J → K) (i : I × J) := x i.1 * y i.2

def segreProduct (P : A → I → K) (R : B → J → K) (a : A × B) :=
  boxCoords (P a.1) (R a.2)

theorem boxCoords_ne {x : I → K} {y : J → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    boxCoords x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

theorem boxCoords_scale (c e : K) (x : I → K) (y : J → K) :
    boxCoords (c • x) (e • y) = (c*e) • boxCoords x y := by
  ext
  simp only [boxCoords,Pi.smul_apply,smul_eq_mul]
  ring

theorem metricCone_box {x : I → K} {y : J → K}
    (hx : x ∈ metricCone P) (hy : y ∈ metricCone R) :
    boxCoords x y ∈ metricCone (segreProduct P R) := by
  refine ⟨boxCoords_ne hx.1 hy.1,fun f hf => ?_⟩
  obtain ⟨n,hn⟩ := hf.1
  let q (u : I × J) : MvPolynomial I K := C (y u.2) * X u.1
  have hq (z : I → K) : (fun k => eval z (q k)) = boxCoords z y := by
    ext; simp [q,boxCoords,mul_comm]
  rw [← hq,← eval_substitute]
  refine hx.2 _ ⟨⟨_,hn.aeval q (fun _ => isHomogeneous_C_mul_X ..)⟩,fun a => ?_⟩
  let p (u : I × J) : MvPolynomial J K := C (P a u.1) * X u.2
  have hp (z : J → K) : (fun k => eval z (p k)) = boxCoords (P a) z := by
    ext; simp [p,boxCoords]
  rw [eval_substitute,hq,← hp,← eval_substitute]
  refine hy.2 _ ⟨⟨_,hn.aeval p (fun _ => isHomogeneous_C_mul_X ..)⟩,fun b => ?_⟩
  rw [eval_substitute,hp]
  exact hf.2 (a,b)

theorem segreProduct_irreducible (hP : @IsIrreducible A (zariski P) univ)
    (hR : @IsIrreducible B (zariski R) univ) :
    @IsIrreducible (A × B) (zariski (segreProduct P R)) univ := by
  let _ := zariski P
  let _ := zariski R
  let _ := zariski (segreProduct P R)
  have he : (univ : Set (A × B)) = image2 Prod.mk univ univ :=
    Set.ext fun z => ⟨fun _ => ⟨z.1,trivial,z.2,trivial,rfl⟩,fun _ => trivial⟩
  rw [he]
  refine irreducible_image₂ _ (fun a => ?_) (fun b => ?_) hP hR
  · apply regular_continuous (fun k => C (P a k.1) * X k.2)
      (fun _ => isHomogeneous_C_mul_X ..)
    exact fun b => ⟨1,one_ne_zero,by ext; simp [segreProduct,boxCoords]⟩
  · apply regular_continuous (fun k => C (R b k.2) * X k.1)
      (fun _ => isHomogeneous_C_mul_X ..)
    exact fun a => ⟨1,one_ne_zero,by ext; simp [segreProduct,boxCoords,mul_comm]⟩

variable [Fintype I] [Fintype J]

theorem segre_forms (p : U → MvPolynomial I K) (q : V → MvPolynomial J K)
    (hp : ∀ i, (p i).IsHomogeneous d) (hq : ∀ j, (q j).IsHomogeneous d) :
    ∃ b : U × V → MvPolynomial (I × J) K, (∀ k, (b k).IsHomogeneous d) ∧
      ∀ (x : I → K) (y : J → K), (fun k => eval (boxCoords x y) (b k)) =
        boxCoords (fun i => eval x (p i)) (fun j => eval y (q j)) := by
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  obtain ⟨b,hb⟩ := homogeneousEval_of_poly q hq
  let f (k : U × V) := ∑ u : Fin d → I, ∑ w : Fin d → J,
    C (a (k.1,u) * b (k.2,w)) * ∏ l, X (u l,w l)
  refine ⟨f,fun k => ?_,fun x y => ?_⟩
  · apply IsHomogeneous.sum
    intro u _
    apply IsHomogeneous.sum
    intro w _
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ
      (fun l => X (u l,w l) : Fin d → MvPolynomial (I × J) K)
      (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)
  · funext k
    change eval (boxCoords x y) (f k) = eval x (p k.1) * eval y (q k.2)
    rw [← ha,← hb]
    simp only [f,homogeneousEval,map_sum,map_mul,eval_C,map_prod,eval_X,boxCoords,
      Finset.prod_mul_distrib,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

def metricSwap (k : (I × I) × (J × J)) : (I × J) × (I × J) :=
  ((k.1.1,k.2.1),(k.1.2,k.2.2))

def metricUnswap (k : (I × J) × (I × J)) : (I × I) × (J × J) :=
  ((k.1.1,k.2.1),(k.1.2,k.2.2))

omit [Fintype I] [Fintype J] in
theorem segreProduct_swap (P : A → I → K) (R : B → J → K) (x y : A × B) :
    segre (segreProduct P R) x y ∘ metricSwap =
      boxCoords (segre P x.1 y.1) (segre R x.2 y.2) := by
  ext
  simp only [segreProduct,boxCoords,Function.comp_apply,segre,metricSwap]
  ring

variable [AddCommGroup A] [AddCommGroup B]

def KummerPresentation.productModel (H : KummerPresentation P) (G : KummerPresentation R) :
    KummerPresentation (segreProduct P R) := by
  let h := segre_forms H.forms G.forms H.quadratic G.quadratic
  let p := h.choose
  refine ⟨fun x => boxCoords_ne (H.nonzero x.1) (G.nonzero x.2),closed_segre H.closed G.closed,
    fun k => rename metricSwap (p (metricUnswap k)),
    fun _ => (h.choose_spec.1 _).rename_isHomogeneous,fun x y => ?_⟩
  obtain ⟨a,ha,he⟩ := H.image x.1 y.1
  obtain ⟨b,hb,hf⟩ := G.image x.2 y.2
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  have hc := h.choose_spec.2 (segre P x.1 y.1) (segre R x.2 y.2)
  rw [he,hf,boxCoords_scale] at hc
  funext k
  rw [eval_rename,segreProduct_swap]
  exact (congrFun hc (metricUnswap k)).trans
    (congrArg (fun z : (I × I) × (J × J) → K => ((a*b) • z) (metricUnswap k))
      (segreProduct_swap P R (x+y) (x-y)).symm)

def PolarizedModel.productModel (H : PolarizedModel P) (G : PolarizedModel R) :
    PolarizedModel (segreProduct P R) := by
  refine ⟨H.toKummerPresentation.productModel G.toKummerPresentation,
    fun x y c _ he => ?_,segreProduct_irreducible H.integral G.integral⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (H.nonzero x.1)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (G.nonzero x.2)
  have hh (k : I) (l : J) : P x.1 k * R x.2 l = c * (P y.1 k * R y.2 l) :=
    congrFun he (k,l)
  have hn : c * (P y.1 i * R y.2 j) ≠ 0 := (hh i j) ▸ mul_ne_zero hi hj
  obtain ⟨hc,hy,hz⟩ := (mul_ne_zero_iff.mp hn).imp_right mul_ne_zero_iff.mp
  apply Prod.ext
  · refine H.separates _ _ (c * R y.2 j / R x.2 j) (div_ne_zero (mul_ne_zero hc hz) hj)
      (funext fun k => ?_)
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj,hh]
    ring
  · refine G.separates _ _ (c * P y.1 i / P x.1 i) (div_ne_zero (mul_ne_zero hc hy) hi)
      (funext fun l => ?_)
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,hh]
    ring

def PolarizedModel.squareModel (H : PolarizedModel P) : PolarizedModel (segreSquare P) :=
  H.productModel H

end
end Bogomolov
