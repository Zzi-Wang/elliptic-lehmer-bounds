import Bogomolov.MixedDegree

/-! Upper bounds for the constant and quadratic coefficients on the
self-product. The geometric and arithmetic mixed factors are distinguished. -/
namespace Bogomolov
noncomputable section

theorem product_height_bound {D Di Dj g u v μ C h0i h0j hii hij β : ℝ}
    (hg : 1 ≤ g) (hC : g ≤ C) (hD : 0 < D) (hm : 0 ≤ μ)
    (hu : 0 < u) (huv : u ≤ v)
    (hdi : 0 ≤ Di) (hdj : 0 ≤ Dj) (bi : Di ≤ g*u*D) (bj : Dj ≤ g*v*D)
    (h₁ : h0i ≤ g*D*μ) (h₂ : h0j ≤ g*D*μ)
    (h₃ : hii ≤ C*u*D*μ) (h₄ : hij ≤ C*v*D*μ)
    (hb : 0 ≤ β) (hbu : β ≤ u) :
    2*(hii*Dj+hij*Di+hij*Di) + 2*β*(2*(h0i*Dj+h0j*Di+hij*D)) ≤
      18*C*g*u*v*D^2*μ := by
  have hgp : 0 < g := by linarith
  have hCp := hgp.trans_le hC
  have hv := hu.trans_le huv
  let B := C*g*v*D^2*μ
  have h1 : hii*Dj ≤ u*B := by
    apply (mul_le_mul h₃ bj hdj (by positivity)).trans
    unfold B
    exact le_of_eq (by ring)
  have h2 : hij*Di ≤ u*B := by
    apply (mul_le_mul h₄ bi hdi (by positivity)).trans
    unfold B
    exact le_of_eq (by ring)
  have h3 : h0i*Dj ≤ B := by
    calc
      _ ≤ (C*D*μ)*(g*v*D) :=
        mul_le_mul (h₁.trans (by gcongr)) bj hdj (by positivity)
      _ = _ := by unfold B; ring
  have h4 : h0j*Di ≤ B := by
    calc
      _ ≤ (C*D*μ)*(g*v*D) :=
        mul_le_mul (h₂.trans (by gcongr)) (bi.trans (by gcongr)) hdi (by positivity)
      _ = _ := by unfold B; ring
  have h5 : hij*D ≤ B := by
    calc
      _ ≤ (C*v*D*μ)*D := mul_le_mul_of_nonneg_right h₄ hD.le
      _ ≤ g*((C*v*D*μ)*D) := le_mul_of_one_le_left (by positivity) hg
      _ = _ := by unfold B; ring
  have h6 : 2*β*(2*(h0i*Dj+h0j*Di+hij*D)) ≤ 12*u*B := by
    have hn : 0 ≤ B := by unfold B; positivity
    calc
      _ ≤ 2*u*(6*B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ 2*β)
        |>.trans (mul_le_mul_of_nonneg_right (by linarith : 2*β ≤ 2*u) (by positivity))
      _ = _ := by ring
  rw [show 18*C*g*u*v*D^2*μ = 18*u*B by unfold B; ring]
  linarith

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem constant_height_bound (H : TripleForm M) (S Si Sj U V : M)
    {D Di Dj g u v μ h0i h0j hii hij β : ℝ}
    (hg : 1 ≤ g) (hD : 0 < D) (hm : 0 ≤ μ) (hu : 0 < u) (huv : u ≤ v)
    (hdi : 0 ≤ Di) (hdj : 0 ≤ Dj) (bi : Di ≤ g*u*D) (bj : Dj ≤ g*v*D)
    (h₁ : h0i ≤ g*D*μ) (h₂ : h0j ≤ g*D*μ)
    (h₃ : hii ≤ (24*g^3)*u*D*μ) (h₄ : hij ≤ (24*g^3)*v*D*μ)
    (hb : 0 ≤ β) (hbu : β ≤ u)
    (hS : H.nef S) (hj : H.nef Sj)
    (hi₁ : H.nef (Si+U)) (hi₂ : H.nef (Si-U))
    (hj₁ : H.nef (Sj+V)) (hj₂ : H.nef (Sj-V))
    (eq₁ : H.ar Si Si Sj = 2*(hii*Dj+hij*Di+hij*Di))
    (eq₂ : H.ar S Si Sj = 2*(h0i*Dj+h0j*Di+hij*D)) :
    -constantTerm H S Sj U V β ≤ 18*(24*g^3)*g*u*v*D^2*μ := by
  have hc : g ≤ 24*g^3 := by
    have h : g^1 ≤ g^3 := pow_le_pow_right₀ hg (by decide)
    rw [pow_one] at h
    linarith
  apply (constant_nef_bound H S Si Sj U V β hS hj hi₁ hi₂ hj₁ hj₂ hb).trans
  rw [eq₁,eq₂]
  exact product_height_bound hg hc hD hm hu huv hdi hdj bi bj h₁ h₂ h₃ h₄ hb hbu

theorem square_test_cov {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    {a b e D r g u v μ A G : ℝ} (he : 0 ≤ e) (hD : 0 < D) (hr : 0 < r)
    (index : ∀ t : ℝ, a + 2*t*b - t^2*e ≤ 0)
    (ha : -a ≤ 18*(24*g^3)*g*u*v*D^2*μ)
    (hb : (2*D^2/r^2)*(∑ i, w i * x i ^ 2) ≤ -b)
    (hen : e ≤ 2*g*v*D^2*A^2*G^2) :
    (∑ i, w i * x i)^4 ≤ 9*g^2*r^4*(24*g^3)*u*v^2*μ*A^2*G^2 := by
  have han : 0 ≤ -a := by have h := index 0; linarith
  have hdisc := (quadratic index he).trans (mul_le_mul ha hen he (han.trans ha))
  have hp : 0 ≤ ∑ i, w i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,neg_sq] at hsq
  have hav := pow_le_pow_left₀ (sq_nonneg _) (mean_sq Finset.univ w x (fun i _ => hw i) mass) 2
  rw [← pow_mul] at hav
  apply hav.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*D^2/r^2)^2)
  exact (hsq.trans hdisc).trans (le_of_eq (by field_simp; ring))

end
end Bogomolov
