import Bogomolov.GeoTanStable
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
/-! Holomorphic local inverse for the polynomial map with identity
Jacobian. Its derivative is computed by the same dual-number
differential as the algebraic Zariski tangent space. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
open scoped Topology
noncomputable section
variable {I : Type*} [Fintype I]

theorem geo_analytic_eval (f : MvPolynomial I ℂ) (p : I → ℂ) :
    AnalyticAt ℂ (fun z => eval z f) p := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X]
    have hi := (analyticAt_pi_iff (𝕜 := ℂ) (e := p)
      (f := fun i (x : I → ℂ) => x i)).mp analyticAt_id i
    exact hf.mul hi

theorem geo_analytic_poly (G : I → MvPolynomial I ℂ) (p : I → ℂ) :
    AnalyticAt ℂ (geoPoly G) p :=
  (analyticAt_pi_iff (f := fun i z => eval z (G i))).mpr (fun i => geo_analytic_eval (G i) _)

omit [Fintype I] in
theorem geo_curve_eval {z : ℂ → I → ℂ} {a : ℂ} {v : I → ℂ} (hz : HasDerivAt z v a)
    (f : MvPolynomial I ℂ) :
    HasDerivAt (fun t => eval (z t) f) (geoDeriv (z a) f v) a := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,geoDeriv_C]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add,geoDeriv_add,LinearMap.add_apply]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X,geoDeriv_mul,geoDeriv_X]
    rw [add_comm]
    exact hf.mul ((hasDerivAt_pi.mp hz) i)

omit [Fintype I] in
theorem geo_curve_poly {z : ℂ → I → ℂ} {a : ℂ} {v : I → ℂ} (hz : HasDerivAt z v a)
    (G : I → MvPolynomial I ℂ) :
    HasDerivAt (geoPoly G ∘ z) (geoDPoly G (z a) v) a :=
  hasDerivAt_pi.mpr fun _ => geo_curve_eval hz _

theorem geo_curve_line (p v : I → ℂ) (a : ℂ) :
    HasDerivAt (fun t : ℂ => p + t • v) v a := by
  simpa only [one_smul] using ((hasDerivAt_id' a).smul_const v).const_add p

theorem geo_poly_fderiv (G : I → MvPolynomial I ℂ) (p v : I → ℂ) :
    fderiv ℂ (geoPoly G) p v = geoDPoly G p v := by
  have h := (geo_analytic_poly G p).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℂ) (geo_curve_line p v 0) (by simp)
  have he := h.unique (geo_curve_poly (geo_curve_line p v 0) G)
  simpa using he

variable {U : Ideal (MvPolynomial I ℂ)} {p : I → ℂ} {i : I} (N : GeoNormal U p i)

theorem GeoNormal.strict :
    HasStrictFDerivAt (geoPoly N.G)
      (ContinuousLinearEquiv.refl ℂ (I → ℂ) : (I → ℂ) →L[ℂ] (I → ℂ)) p := by
  have he : fderiv ℂ (geoPoly N.G) p =
      (ContinuousLinearEquiv.refl ℂ (I → ℂ) : (I → ℂ) →L[ℂ] (I → ℂ)) := by
    ext v j
    rw [geo_poly_fderiv,N.initial]
    rfl
  rw [← he]
  exact (geo_analytic_poly N.G p).hasStrictFDerivAt

def GeoNormal.inverse : (I → ℂ) → I → ℂ :=
  N.strict.localInverse (geoPoly N.G) (ContinuousLinearEquiv.refl ℂ (I → ℂ)) p

theorem GeoNormal.inverse_left : ∀ᶠ z in 𝓝 p, N.inverse (geoPoly N.G z) = z :=
  N.strict.eventually_left_inverse

theorem GeoNormal.inverse_right :
    ∀ᶠ z in 𝓝 (geoPoly N.G p), geoPoly N.G (N.inverse z) = z :=
  N.strict.eventually_right_inverse

theorem GeoNormal.inverse_center : N.inverse (geoPoly N.G p) = p :=
  N.inverse_left.self_of_nhds

theorem GeoNormal.inverse_strict :
    HasStrictFDerivAt N.inverse (ContinuousLinearMap.id ℂ (I → ℂ)) (geoPoly N.G p) :=
  N.strict.to_localInverse

theorem GeoNormal.inverse_analytic : AnalyticAt ℂ N.inverse (geoPoly N.G p) := by
  let e := N.strict.toOpenPartialHomeomorph (geoPoly N.G)
  have hc : e.symm (geoPoly N.G p) = p := N.inverse_center
  refine e.analyticAt_symm (i := ContinuousLinearEquiv.refl ℂ (I → ℂ))
    N.strict.image_mem_toOpenPartialHomeomorph_target ?_ ?_
  · exact geo_analytic_poly N.G _
  · rw [hc]
    exact N.strict.hasFDerivAt.fderiv

end
end Bogomolov
