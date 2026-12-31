import Bogomolov.MixedSlot

/-! Integration by parts on a torus sample. The first variation for the
periodic vector field f times a column of the gradient of g gives the
Green formula for the trace of the pulled-back Hessian. -/

open MeasureTheory Matrix
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) {f g : E → ℝ}

def TorusSample.tangentHessian (g : E → ℝ) (x : X) : Matrix κ κ ℝ :=
  Matrix.of fun k l => ∑ i, ∑ j, (⟪M.b i,M.T x k⟫ * ⟪M.b j,M.T x l⟫) *
    hess M.b g i j (M.p x)

def TorusSample.tangentLaplacian (g : E → ℝ) (x : X) :=
  (M.tangentHessian g x).trace

def TorusSample.tangentPair (f g : E → ℝ) (x : X) :=
  ∑ k, direction (M.T x k) g (M.p x) * direction (M.T x k) f (M.p x)

theorem TorusSample.tangentPair_self (f : E → ℝ) :
    M.tangentPair f f = tangentSq M.T M.p f := by
  ext; simp [tangentPair,tangentSq,sq]

theorem TorusSample.tangentPair_symm (f g : E → ℝ) :
    M.tangentPair f g = M.tangentPair g f := by
  ext; simp [tangentPair,mul_comm]

theorem TorusSample.laplacian_expansion (g : E → ℝ) (x : X) :
    M.tangentLaplacian g x = ∑ i, ∑ j, M.entry i j x * hess M.b g i j (M.p x) := by
  simp only [tangentLaplacian,tangentHessian,Matrix.trace,diag_apply,Matrix.of_apply,
    entry,projection,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem TorusSample.pair_expansion (f g : E → ℝ) (x : X) :
    M.tangentPair f g x = ∑ i, ∑ j, M.entry i j x *
      (direction (M.b i) g (M.p x) * direction (M.b j) f (M.p x)) := by
  unfold tangentPair
  have h (k : κ) : direction (M.T x k) g (M.p x) * direction (M.T x k) f (M.p x) =
      ∑ i, ∑ j, (⟪M.b i,M.T x k⟫ * ⟪M.b j,M.T x k⟫) *
        (direction (M.b i) g (M.p x) * direction (M.b j) f (M.p x)) := by
    rw [expand_direction M.b _ g,expand_direction M.b _ f,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [h,entry,projection,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem TorusSample.pair_integrable (hf : Trig M.periods f) (hg : Trig M.periods g) :
    Integrable (M.tangentPair f g) M.ρ := by
  have h := funext (M.pair_expansion f g)
  rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    projection_pair_integrable M.b M.hp M.hT M.ortho
      ((hg.direction _).mul (hf.direction _)) i j

theorem TorusSample.vertical_square_integrable (hf : Trig M.periods f) :
    Integrable (tangentSq M.T M.p f) M.ρ := by
  rw [← M.tangentPair_self]
  exact M.pair_integrable hf hf

theorem TorusSample.laplacian_integrable (hf : Trig M.periods f) (hg : Trig M.periods g) :
    Integrable (fun x => f (M.p x) * M.tangentLaplacian g x) M.ρ := by
  simp_rw [M.laplacian_expansion,Finset.mul_sum,mul_left_comm (f _)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    projection_pair_integrable M.b M.hp M.hT M.ortho (hf.mul (hg.hess M.b i j)) i j

theorem TorusSample.stationary_derivative (hf : Trig M.periods f) (i : ι) :
    (∫ x, ∑ j, M.entry i j x * direction (M.b j) f (M.p x) ∂M.ρ) = 0 := by
  have hd : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have ht := M.stat (fun y => f y • M.b i) (hd.smul contDiff_const)
    (fun _ hy z => by rw [hf.periodic hy z])
  have he (x : X) (k : κ) :
      ⟪M.T x k, fderiv ℝ (fun y => f y • M.b i) (M.p x) (M.T x k)⟫ =
        ∑ j, (⟪M.b i,M.T x k⟫ * ⟪M.b j,M.T x k⟫) * direction (M.b j) f (M.p x) := by
    rw [fderiv_smul_const (hf.diff (M.p x)),ContinuousLinearMap.smulRight_apply,
      real_inner_smul_right,real_inner_comm (M.T x k) (M.b i)]
    change direction (M.T x k) f (M.p x) * _ = _
    rw [expand_direction M.b,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [entry,projection,Finset.sum_mul]
  exact Finset.sum_comm

theorem TorusSample.integration_by_parts (hf : Trig M.periods f) (hg : Trig M.periods g) :
    (∫ x, f (M.p x) * M.tangentLaplacian g x ∂M.ρ) =
      -∫ x, M.tangentPair f g x ∂M.ρ := by
  let V (i : ι) (y : E) := f y * direction (M.b i) g y
  have hV (i : ι) : Trig M.periods (V i) := hf.mul (hg.direction _)
  have he (x : X) : f (M.p x) * M.tangentLaplacian g x + M.tangentPair f g x =
      ∑ i, ∑ j, M.entry i j x * direction (M.b j) (V i) (M.p x) := by
    rw [M.laplacian_expansion,M.pair_expansion]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h (y : E) : direction (M.b j) (V i) y =
        f y * hess M.b g i j y + direction (M.b i) g y * direction (M.b j) f y := by
      unfold direction V
      rw [fderiv_fun_mul (hf.diff y) ((hg.direction (M.b i)).diff y)]
      rfl
    rw [h]
    ring
  rw [eq_neg_iff_add_eq_zero,← integral_add (M.laplacian_integrable hf hg)
    (M.pair_integrable hf hg)]
  simp_rw [he]
  unfold TorusSample.entry
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    projection_pair_integrable M.b M.hp M.hT M.ortho ((hV i).direction (M.b j)) i j)]
  exact Finset.sum_eq_zero fun i _ => M.stationary_derivative (hV i) i

theorem TorusSample.laplacian_energy (hf : Trig M.periods f) :
    (∫ x, f (M.p x) * M.tangentLaplacian f x ∂M.ρ) =
      -∫ x, tangentSq M.T M.p f x ∂M.ρ := by
  rw [M.integration_by_parts hf hf,M.tangentPair_self]

end
end Bogomolov
