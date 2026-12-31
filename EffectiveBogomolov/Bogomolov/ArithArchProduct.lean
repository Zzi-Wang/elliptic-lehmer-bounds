import Bogomolov.ArithArchBound

/-! Two homogeneous sections with opposite smooth weights multiply
to an untwisted section on the Segre cone. Neither the scale of a
lift nor an auxiliary parameter space is fixed. -/
namespace Bogomolov
open Set MvPolynomial Real
noncomputable section

variable {X Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F} {s r : X → F} {τ : F →+* ℂ}
    {n : ℕ} {p : MvPolynomial I ℂ} {q : MvPolynomial J ℂ}

theorem arch_product_polynomial (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n) :
    ∃ f : MvPolynomial (I × J) ℂ, f.IsHomogeneous n ∧
      ∀ x y, eval (outerVector x y) f = eval x p * eval y q := by
  obtain ⟨a,ha⟩ := homogeneous_tensor hp
  obtain ⟨b,hb⟩ := homogeneous_tensor hq
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => J)
  let A := fun u : Unit × (Fin n → I × J) => a (e u.2).1 * b (e u.2).2
  refine ⟨tensorPolynomial A (),tensorPolynomial_homogeneous _ _,fun x y => ?_⟩
  rw [tensorPolynomial_eval,ha,hb,Finset.sum_mul_sum]
  let g (z : (Fin n → I) × (Fin n → J)) :=
    a z.1 * (∏ i, x (z.1 i)) * (b z.2 * ∏ i, y (z.2 i))
  have h₀ := e.sum_comp g
  rw [Fintype.sum_prod_type] at h₀
  apply Eq.trans _ h₀
  refine Finset.sum_congr rfl fun u _ => ?_
  change a _ * b _ * (∏ i, x (u i).1 * y (u i).2) =
    a _ * (∏ i, x (u i).1) * (b _ * ∏ i, y (u i).2)
  rw [Finset.prod_mul_distrib]
  ring

theorem arith_arch_norm_outer (x : I → ℂ) (y : J → ℂ) :
    coordNorm complexValue (outerVector x y) =
      coordNorm complexValue x * coordNorm complexValue y :=
  Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg complexValue x y

omit [Fintype I] [Fintype J] in
theorem arith_outer_scale (x : I → F) (y : J → F) (a b : F) :
    outerVector (a • x) (b • y) = (a*b) • outerVector x y := by
  funext i
  simp only [outerVector,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] [Fintype J] in
theorem arith_outer_map (τ : F →+* ℂ) (x : I → F) (y : J → F) :
    τ ∘ outerVector x y = outerVector (τ ∘ x) (τ ∘ y) := by
  funext i
  exact map_mul _ _ _

theorem archBound_product {P' : Y → I → ℂ} {Q' : Y → J → ℂ}
    {f : Y → ℝ} {a b C₁ C₂ t : ℝ} (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (hx : ∀ x, ∃ (y : Y) (c d : ℂ), τ ∘ P x = c • P' y ∧ τ ∘ Q x = d • Q' y ∧
      τ (s x) = c^n * eval (P' y) p ∧ τ (r x) = d^n * eval (Q' y) q)
    (hc : ∀ z ∈ metricCone (fun x => τ ∘ diagonalSeries P Q x),
      ∃ (y : Y) (c : ℂ), z = c • diagonalSeries P' Q' y)
    (hs : ∀ y, ‖eval (P' y) p‖ ≤
      exp (-a+n*C₁+n*t*f y) * coordNorm complexValue (P' y)^n)
    (hr : ∀ y, ‖eval (Q' y) q‖ ≤
      exp (-b+n*C₂-n*t*f y) * coordNorm complexValue (Q' y)^n) :
    ArchBound τ (diagonalSeries P Q) n (s*r) (a+b-n*(C₁+C₂)) := by
  obtain ⟨g,hg,he⟩ := arch_product_polynomial hp hq
  refine ⟨g,hg,fun x => ?_,fun z hz => ?_⟩
  · obtain ⟨y,c,d,h₁,h₂,h₃,h₄⟩ := hx x
    rw [Pi.mul_apply,map_mul,h₃,h₄,diagonalSeries,arith_outer_map,h₁,h₂,arith_outer_scale,
      hg.eval_smul,mul_pow,he]
    ring
  · obtain ⟨y,c,rfl⟩ := hc z hz
    rw [hg.eval_smul,diagonalSeries,he,norm_mul,norm_pow,norm_mul,coordNorm_scale,
      arith_arch_norm_outer,mul_pow,mul_pow]
    have h₀ := mul_le_mul (hs y) (hr y) (norm_nonneg _)
      (mul_nonneg (exp_pos _).le (pow_nonneg (coordNorm_nonneg _ _) _))
    apply (mul_le_mul_of_nonneg_left h₀ (pow_nonneg (norm_nonneg c) n)).trans_eq
    rw [mul_mul_mul_comm (exp _) _ (exp _) _,← exp_add,
      show -a+n*C₁+n*t*f y+(-b+n*C₂-n*t*f y) = -(a+b-n*(C₁+C₂)) by ring]
    change _ = _ * (‖c‖^n * _)
    ring

end
end Bogomolov
