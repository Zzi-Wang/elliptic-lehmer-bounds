import Bogomolov.MetricTorusWeight

/-! The matrix used for the vertical slot is the ambient second derivative
of the actual pulled-back logarithmic norm, evaluated in the two moving
frames. This computes every block, including the terms which drop out
of the intersection with a diagonal class. -/

open Matrix Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : AddSubgroup E} {f g : E → ℝ}

theorem metric_direction_sum (s : Finset ι) (u : ι → E → ℝ)
    (hu : ∀ i, Trig Γ (u i)) (v : E) :
    direction v (fun y => ∑ i ∈ s, u i y) = fun y => ∑ i ∈ s, direction v (u i) y := by
  funext y
  let ev : (E →L[ℝ] ℝ) →+ ℝ := ⟨⟨fun t => t v,rfl⟩,fun _ _ => rfl⟩
  unfold direction
  rw [fderiv_fun_sum (fun i _ => (hu i).diff y)]
  exact map_sum ev (fun i => fderiv ℝ (u i) y) s

theorem metric_direction_zero (f : E → ℝ) : direction 0 f = fun _ => 0 := by
  ext; exact map_zero _

theorem productWeight_diff (hf : Trig Γ f) (hg : Trig Γ g) (x : E × E) :
    DifferentiableAt ℝ (metricProductWeight f g) x :=
  ((hf.diff _).comp x differentiableAt_fst).mul ((hg.diff _).comp x differentiableAt_snd)

theorem productWeight_deriv (hf : Trig Γ f) (hg : Trig Γ g) (u : E × E) (x : E × E) :
    fderiv ℝ (metricProductWeight f g) x u =
      metricProductWeight f (direction u.2 g) x + metricProductWeight (direction u.1 f) g x := by
  change fderiv ℝ ((f ∘ Prod.fst) * (g ∘ Prod.snd)) x u = _
  rw [fderiv_mul ((hf.diff _).comp x differentiableAt_fst)
    ((hg.diff _).comp x differentiableAt_snd),fderiv_comp x (hg.diff _) differentiableAt_snd,
    fderiv_comp x (hf.diff _) differentiableAt_fst,fderiv_fst,fderiv_snd]
  change f x.1 * direction u.2 g x.2 + g x.2 * direction u.1 f x.1 = _
  rw [mul_comm (g x.2)]
  rfl

def productHessian (φ : E × E → ℝ) (x u v : E × E) :=
  fderiv ℝ (fun y => fderiv ℝ φ y u) x v

theorem productWeight_hessian (hf : Trig Γ f) (hg : Trig Γ g) (x u v : E × E) :
    productHessian (metricProductWeight f g) x u v =
      f x.1 * direction v.2 (direction u.2 g) x.2 +
      direction v.1 f x.1 * direction u.2 g x.2 +
      (direction u.1 f x.1 * direction v.2 g x.2 +
      direction v.1 (direction u.1 f) x.1 * g x.2) := by
  unfold productHessian
  simp_rw [productWeight_deriv hf hg u]
  rw [fderiv_fun_add (productWeight_diff hf (hg.direction u.2) x)
    (productWeight_diff (hf.direction u.1) hg x)]
  change fderiv ℝ (metricProductWeight f (direction u.2 g)) x v +
    fderiv ℝ (metricProductWeight (direction u.1 f) g) x v = _
  rw [productWeight_deriv hf (hg.direction _),productWeight_deriv (hf.direction _) hg]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ)

theorem TorusSample.tangentHessian_apply (hf : Trig M.periods f) (x : X) (k l : κ) :
    M.tangentHessian f x k l = direction (M.T x l) (direction (M.T x k) f) (M.p x) := by
  let u (i : ι) (y : E) := ⟪M.b i,M.T x k⟫ * direction (M.b i) f y
  have hu (i) : Trig M.periods (u i) := (hf.direction _).scale _
  rw [show direction (M.T x k) f = (fun y => ∑ i, u i y) from
    funext fun y => expand_direction M.b _ _ y,metric_direction_sum Finset.univ u hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold u
  rw [direction_scale (hf.direction _)]
  dsimp only
  rw [expand_direction M.b,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold hess; ring

def TorusSample.squareFrame (x y : X) : κ ⊕ κ → E × E :=
  Sum.elim (fun k => (M.T x k,0)) (fun l => (0,M.T y l))

theorem TorusSample.verticalHessian_apply (hf : Trig M.periods f) (hg : Trig M.periods g)
    (x y : X) (k l : κ ⊕ κ) :
    M.verticalHessian f g x y k l = 1/π *
      productHessian (metricProductWeight f g) (M.p x,M.p y) (M.squareFrame x y k)
        (M.squareFrame x y l) := by
  rw [productWeight_hessian hf hg]
  cases k <;> cases l <;>
    simp [verticalHessian,squareFrame,tangentCross,M.tangentHessian_apply hf,
      M.tangentHessian_apply hg,metric_direction_zero,direction]
  ring

end
end Bogomolov
