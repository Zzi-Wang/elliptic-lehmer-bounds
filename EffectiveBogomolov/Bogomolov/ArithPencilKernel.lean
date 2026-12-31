import Bogomolov.ArithScalarSpan

/-! Kernel of restriction to the generic member of a regular pencil.
We first work over polynomial coefficients and then clear denominators
in the simple transcendental coefficient extension. -/
namespace Bogomolov
open Finset Module Polynomial
noncomputable section
variable {K F L D : Type*} [Field K] [Field F] [Algebra K F]
    [Field L] [Algebra K L] [Algebra F L] [CommRing D]
    [Algebra K D] [Algebra F D] [IsScalarTower K F D]
    {U V : Submodule K L} {x y : L} {N n m : ℕ}

def pencilEquation (u : F) (f : L →ₐ[K] D) (x y : L) := u • f x - f y

variable (f : L →ₐ[K] D) (e : D →ₐ[F] L) {u : F}

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilEquation_zero (he : ∀ z, e (f z) = z) (ht : u • x = y) :
    e (pencilEquation u f x y) = 0 := by
  rw [pencilEquation,map_sub,map_smul,he,he,ht,sub_self]

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencilEquation_eval (he : ∀ z, e (f z) = z) (u : F) (w : ℕ → L) (k : ℕ) :
    e (∑ i ∈ range k, u^i • f (w i)) =
      ∑ i ∈ range k, w i * (algebraMap F L u)^i := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,he,Algebra.smul_def,map_pow,mul_comm]

omit [IsScalarTower K F D] [Algebra K F] [Algebra F L] in
theorem pencilEquation_step (u : F) (x y r : L) (w : ℕ → L) (k : ℕ)
    (hr : w (k+1) = r*x) :
    (∑ i ∈ range (k+1+1), u^i • f (w i)) =
      (∑ i ∈ range (k+1), u^i • f (if i = k then w k+r*y else w i)) +
        (u^k • f r) * pencilEquation u f x y := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  have h : (∑ i ∈ range k, u^i • f (if i = k then w k+r*y else w i)) =
      ∑ i ∈ range k, u^i • f (w i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (mem_range.mp hi).ne]
  rw [h,ite_eq_left rfl,hr,pencilEquation,map_mul,map_add,map_mul,pow_succ]
  simp only [Algebra.smul_def,map_mul]
  ring

omit [IsScalarTower K F D] [Algebra K F] in
theorem pencil_kernel_finite (he : ∀ z, e (f z) = z) (ht : u • x = y)
    (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V)
    (hn : N ≤ n) (k : ℕ) (w : ℕ → L) (hw : ∀ i, w i ∈ biSpace U V (m,n+1))
    (hz : e (∑ i ∈ range (k+1), u^i • f (w i)) = 0) :
    ∃ z ∈ scalarSpan F f (biSpace U V (m,n)),
      ∑ i ∈ range (k+1), u^i • f (w i) = z * pencilEquation u f x y := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_add,sum_range_one,pow_zero,one_smul,he] at hz
    exact ⟨0,Submodule.zero_mem _,by simp [hz]⟩
  | succ k ih =>
    have h₁ := hz
    rw [pencilEquation_eval f e he] at h₁
    obtain ⟨r,hr,hr'⟩ := h.lead_eval hx hy (show (algebraMap F L u)*x=y by rwa [← Algebra.smul_def])
      hn w (k+1) (fun i _ => hw i) h₁
    let w' (i : ℕ) := if i = k then w k+r*y else w i
    have hw' (i : ℕ) : w' i ∈ biSpace U V (m,n+1) := by
      unfold w'
      split
      · exact Submodule.add_mem _ (hw k) (biSpace_mul_right hr hy)
      · exact hw i
    have ze := pencilEquation_step f u x y r w k hr'
    rw [ze,map_add,map_mul,pencilEquation_zero f e he ht,mul_zero,add_zero] at hz
    obtain ⟨z,hz',he'⟩ := ih w' hw' hz
    exact ⟨z+u^k • f r,Submodule.add_mem _ hz'
      (Submodule.smul_mem _ _ (scalarSpan_mem _ _ hr)),by rw [ze,add_mul,← he']⟩


theorem pencil_kernel (he : ∀ z, e (f z) = z) (ht : u • x = y) (hu : PencilFractions K u)
    (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V)
    (m : ℕ) (hn : N ≤ n) :
    scalarSpan F f (biSpace U V (m,n+1)) ⊓ LinearMap.ker e.toLinearMap =
      (scalarSpan F f (biSpace U V (m,n))).map
        (LinearMap.mulRight F (pencilEquation u f x y)) := by
  apply le_antisymm
  · intro z hz
    have h₀ : e z = 0 := LinearMap.mem_ker.mp hz.2
    obtain ⟨q,hq,k,w,hw,hw'⟩ := pencil_clear hu
      (f := f.toLinearMap) (V := biSpace U V (m,n+1)) hz.1
    change ∑ i ∈ range k, u^i • f (w i) = aeval u q • z at hw'
    cases k with
    | zero =>
      rw [sum_range_zero,eq_comm,smul_eq_zero,or_iff_right hq] at hw'
      rw [hw']
      exact Submodule.zero_mem _
    | succ k =>
      have he' : e (∑ i ∈ range (k+1), u^i • f (w i)) = 0 := by
        rw [hw',map_smul,h₀,smul_zero]
      obtain ⟨r,hr,hr'⟩ := pencil_kernel_finite f e he ht h hx hy hn k w hw he'
      refine ⟨(aeval u q)⁻¹ • r,Submodule.smul_mem _ _ hr,?_⟩
      rw [LinearMap.mulRight_apply,smul_mul_assoc,← hr',hw',inv_smul_smul₀ hq]
  · rintro _ ⟨r,hr,rfl⟩
    rw [LinearMap.mulRight_apply]
    constructor
    · rw [scalarSpan_biSpace] at hr ⊢
      apply biSpace_mul_right hr
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (scalarSpan_mem _ _ hx))
        (scalarSpan_mem _ _ hy)
    · change e (r*pencilEquation u f x y) = 0
      rw [map_mul,pencilEquation_zero f e he ht,
        mul_zero]

end
end Bogomolov
