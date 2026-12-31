import Bogomolov.SeriesColon

/-! Divisibility in the negative-twist spaces along a regular
pencil. The key is to divide the leading coefficient by the same
linear form for all multipliers. -/
namespace Bogomolov
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V B : Submodule K L} {x y t : L} {N m s n : ℕ}

theorem PencilRegular.colon_lead (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V)
    (hx' : x ≠ 0) (ht : t*x = y) (hs : N ≤ s) (w : ℕ → L) (k : ℕ)
    (hw : ∀ i, w i ∈ seriesColon (biSpace U V (m,s+1)) B)
    (he : ∑ i ∈ range (k+1), w i * t^i = 0) :
    ∃ r ∈ seriesColon (biSpace U V (m,s+1)) (B*V), w k = r*x := by
  refine ⟨w k/x,seriesColon_curry.mpr ?_,(div_mul_cancel₀ _ hx').symm⟩
  intro z hz b hb
  have he' : ∑ i ∈ range (k+1), (w i*b)*t^i = 0 := by
    rw [← zero_mul b,← he,sum_mul]
    exact sum_congr rfl fun i _ => mul_right_comm _ _ _
  obtain ⟨r,hr,hr'⟩ := h.lead_eval hx hy ht hs (fun i => w i*b) k
    (fun i _ => seriesColon_mul (hw i) hb) he'
  rw [mul_right_comm,div_mul_eq_mul_div,hr',mul_div_cancel_right₀ _ hx']
  exact biSpace_mul_right hr hz

variable {F D : Type*} [Field F] [Algebra F L] [CommRing D]
    [Algebra K D] [Algebra F D] (f : L →ₐ[K] D) (e : D →ₐ[F] L) {u : F}

theorem colon_kernel_finite (he : ∀ z, e (f z) = z) (ht : u • x = y)
    (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (hn : N ≤ n) (k : ℕ) (w : ℕ → L) (hw : ∀ i, w i ∈ seriesColon (biSpace U V (m,n+1)) B)
    (hz : e (∑ i ∈ range (k+1), u^i • f (w i)) = 0) :
    ∃ z ∈ scalarSpan F f (seriesColon (biSpace U V (m,n+1)) (B*V)),
      ∑ i ∈ range (k+1), u^i • f (w i) = z * pencilEquation u f x y := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_add,sum_range_one,pow_zero,one_smul,he] at hz
    exact ⟨0,Submodule.zero_mem _,by simp [hz]⟩
  | succ k ih =>
    have h₁ := hz
    rw [pencilEquation_eval f e he] at h₁
    obtain ⟨r,hr,hr'⟩ := h.colon_lead hx hy hx' (show (algebraMap F L u)*x=y by rwa [← Algebra.smul_def])
      hn w (k+1) hw h₁
    let w' (i : ℕ) := if i = k then w k+r*y else w i
    have hw' (i : ℕ) : w' i ∈ seriesColon (biSpace U V (m,n+1)) B := by
      unfold w'
      split
      · exact Submodule.add_mem _ (hw k) (seriesColon_curry.mp hr y hy)
      · exact hw i
    have ze := pencilEquation_step f u x y r w k hr'
    rw [ze,map_add,map_mul,pencilEquation_zero f e he ht,mul_zero,add_zero] at hz
    obtain ⟨z,hz',he'⟩ := ih w' hw' hz
    exact ⟨z+u^k • f r,Submodule.add_mem _ hz'
      (Submodule.smul_mem _ _ (scalarSpan_mem _ _ hr)),by rw [ze,add_mul,← he']⟩


variable [Algebra K F] [IsScalarTower K F D]

theorem colon_kernel (he : ∀ z, e (f z) = z) (ht : u • x = y) (hu : PencilFractions K u)
    (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (m : ℕ) (B : Submodule K L) (hn : N ≤ n) :
    scalarSpan F f (seriesColon (biSpace U V (m,n+1)) B) ⊓ LinearMap.ker e.toLinearMap ≤
      (scalarSpan F f (seriesColon (biSpace U V (m,n+1)) (B*V))).map
        (LinearMap.mulRight F (pencilEquation u f x y)) := by
  · intro z hz
    have h₀ : e z = 0 := LinearMap.mem_ker.mp hz.2
    obtain ⟨q,hq,k,w,hw,hw'⟩ := pencil_clear hu
      (f := f.toLinearMap) (V := seriesColon (biSpace U V (m,n+1)) B) hz.1
    change ∑ i ∈ range k, u^i • f (w i) = Polynomial.aeval u q • z at hw'
    cases k with
    | zero =>
      rw [sum_range_zero,eq_comm,smul_eq_zero,or_iff_right hq] at hw'
      rw [hw']
      exact Submodule.zero_mem _
    | succ k =>
      have he' : e (∑ i ∈ range (k+1), u^i • f (w i)) = 0 := by
        rw [hw',map_smul,h₀,smul_zero]
      obtain ⟨r,hr,hr'⟩ := colon_kernel_finite f e he ht h hx hy hx' hn k w hw he'
      refine ⟨(Polynomial.aeval u q)⁻¹ • r,Submodule.smul_mem _ _ hr,?_⟩
      rw [LinearMap.mulRight_apply,smul_mul_assoc,← hr',hw',inv_smul_smul₀ hq]

end
end Bogomolov

