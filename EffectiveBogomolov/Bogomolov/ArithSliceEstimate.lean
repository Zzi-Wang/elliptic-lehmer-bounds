import Bogomolov.ArithFiltration
import Bogomolov.ArithResidualSum

/-! The surface restriction estimate in a domain. A fixed ample
auxiliary power on each side avoids losses at the boundary bidegrees. -/
namespace Bogomolov
open Module Filter Set Finset
noncomputable section
variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    {U V : Submodule K R} {e : R →ₐ[K] L} {g : R}
    {b c d : ℤ} {s m n : ℕ}

theorem arith_biSpace_map (e : R →ₐ[K] L) (U V : Submodule K R) (k : Grid) :
    (biSpace U V k).map e.toLinearMap =
      biSpace (U.map e.toLinearMap) (V.map e.toLinearMap) k := by
  rw [biSpace,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  rfl

theorem arith_biSpace_shift (U V : Submodule K R) (m n k : ℕ) :
    biSpace U V (m,n) * V^k = biSpace U V (m,n+k) := by
  simp only [biSpace,pow_add,mul_assoc]

theorem arith_section_aux (U V : Submodule K R) (m n s : ℕ) :
    biSpace U V (m,s) * biSpace U V (s,n) = biSpace U V (m+s,s) * V^n := by
  rw [arith_biSpace_shift,← biSpace_add]
  rfl

theorem arith_slice_nonzero (hu : U.FG) (hv : V.FG) (hc : 0 < c)
    (h : ∀ i ≥ s, ∀ j ≥ s, biSpaceRank (U.map e.toLinearMap) (V.map e.toLinearMap) (i,j) =
      b*i + c*j + d) (m : ℕ) :
    ∃ n ≥ s, finrank K (biSpace U V (m+s,s)) < finrank K (biSpace U V (s,n)) ∧
      ∃ z ∈ biSpace U V (s,n), e z ≠ 0 := by
  let M := finrank K (biSpace U V (m+s,s))
  let n := s+M+(-b*s-d).toNat+1
  have hn : s ≤ n := by unfold n;omega
  have he := h s le_rfl n hn
  have hn' : (M:ℤ) < b*s + c*n + d := by
    have h₀ := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ c by omega) (Int.natCast_nonneg n)
    have h₁ : (M:ℤ) < b*s + n + d := by
      have he : -b*s-d ≤ (((-b*s-d:ℤ).toNat):ℤ) := Int.self_le_toNat _
      unfold n
      push_cast
      linarith [Int.natCast_nonneg s]
    linarith
  let Z := biSpace U V (s,n)
  have := biSpace_finite hu hv (s,n)
  have hl : M < finrank K (Z.map e.toLinearMap) := by
    unfold Z
    rw [arith_biSpace_map]
    exact Int.ofNat_lt.mp (hn'.trans_eq he.symm)
  refine ⟨n,hn,hl.trans_le (Submodule.finrank_map_le _ _),?_⟩
  by_contra! h'
  have hz : Z.map e.toLinearMap = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact h' x hx
  rw [hz,finrank_bot] at hl
  omega

variable [IsDomain R]

theorem arith_slice_surface (hu : U.FG) (hv : V.FG)
    (hg : g ≠ 0) (hg' : g ∈ V) (he : e g = 0)
    (hne : V.map e.toLinearMap ≠ ⊥)
    (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ i ≥ s, ∀ j ≥ s, biSpaceRank (U.map e.toLinearMap) (V.map e.toLinearMap) (i,j) =
      b*i + c*j + d)
    (hk : ∀ i ≥ s, ∀ j ≥ s, biSpace U V (i,j+1) ⊓ LinearMap.ker e.toLinearMap =
      (biSpace U V (i,j)).map (LinearMap.mulRight K g))
    (m : ℕ) :
    2*c*biSpaceRank U V (m,s) ≤ (b*m + c*(s+2:ℤ))^2 := by
  obtain ⟨n,hn,hl,z,hz,hz'⟩ := arith_slice_nonzero hu hv hc h m
  have := biSpace_finite hu hv (m,s)
  have := biSpace_finite hu hv (m+s,s)
  have hm : s ≤ m+s := Nat.le_add_left _ _
  have hV : (V.map e.toLinearMap).FG := hv.map _
  have hU : (U.map e.toLinearMap).FG := hu.map _
  have hgrowth (i : ℕ) (hi : s ≤ i) : LinearGrowth
      ((U.map e.toLinearMap)^i) (V.map e.toLinearMap) c.toNat := by
    refine ⟨b*i+d,?_⟩
    filter_upwards [eventually_ge_atTop s] with j hj
    change biSpaceRank (U.map e.toLinearMap) (V.map e.toLinearMap) (i,j) = _
    rw [Int.toNat_of_nonneg hc.le,h i hi j hj]
    ring
  have hW (k : ℕ) : (biSpace U V (m+s,s) * V^k : Submodule K R).map e.toLinearMap =
      biSpace (U.map e.toLinearMap) (V.map e.toLinearMap) (m+s,s+k) := by
    rw [arith_biSpace_shift,arith_biSpace_map]
  have heq (k : ℕ) :
      (biSpace U V (m+s,s) * V^(k+1) : Submodule K R) ⊓ LinearMap.ker e.toLinearMap =
      (biSpace U V (m+s,s) * V^k : Submodule K R).map (LinearMap.mulRight K g) := by
    rw [arith_biSpace_shift,arith_biSpace_shift,← Nat.add_assoc]
    exact hk _ hm _ (Nat.le_add_right _ _)
  have hle := pencil_filtration_bound hg hg' he hz hz' hU hV hne hgrowth
    (by omega : 0 < c.toNat) hm (arith_biSpace_map _ _ _ _) hW heq
    (arith_section_aux U V m n s).le hl
  apply arith_residual_bound (m := m) (n := n) (s := s) (d := d) hb hc.le
  refine hle.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  rw [h _ hm _ (Nat.le_add_right _ _),h _ le_rfl _ hn,Int.toNat_of_nonneg hc.le]
  push_cast
  rfl

end
end Bogomolov
