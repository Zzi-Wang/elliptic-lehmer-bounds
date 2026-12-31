import Bogomolov.GeoTanDomainCover

/-! Solving the two affine incidence equations. For two points
separated in the j-th coordinate, correcting one slope and then
the constant term suffices. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι B R : Type*} [Fintype ι] [CommRing B] [CommRing R]

def geoSlopeSection (t : ι → B) (p : Option ι → B) : Option ι → B
  | none => p none - ∑ i, t i * p (some i)
  | some i => t i

theorem geoSlopeSection_first (t : ι → B) (p : Option ι → B) :
    geoHyperPoint (geoSlopeSection t p) (p ∘ some) = p := by
  funext i
  cases i <;> simp [geoSlopeSection,geoHyperPoint,geoAffineLine]

theorem geoSlopeSection_map (r : B →+* R) {a : Option ι → R} {x : ι → R}
    {p : Option ι → B} (hp : r ∘ p = geoHyperPoint a x)
    {t : ι → B} (ht : r ∘ t = a ∘ some) : r ∘ geoSlopeSection t p = a := by
  have he (i) : r (t i) = a (some i) := congrFun ht i
  have h (i) : r (p (some i)) = x i := congrFun hp (some i)
  have h₀ : r (p none) = a none + ∑ i, a (some i) * x i := congrFun hp none
  funext i
  cases i <;> simp [geoSlopeSection,he,h,h₀]

theorem geoSlopeSection_second (t : ι → B) (p q : Option ι → B)
    (h : ∑ i, t i * (p (some i) - q (some i)) = p none - q none) :
    geoHyperPoint (geoSlopeSection t p) (q ∘ some) = q := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    simp only [geoHyperPoint,geoSlopeSection,geoAffineLine,Function.comp_apply]
    simp only [mul_sub,Finset.sum_sub_distrib] at h
    linear_combination -h

theorem geo_incidence_correct (r : B →+* R) (hr : ∀ v, IsUnit (r v) → IsUnit v)
    {a : Option ι → R} {x y : ι → R} {p q : Option ι → B}
    (hp : r ∘ p = geoHyperPoint a x) (hq : r ∘ q = geoHyperPoint a y)
    {t : ι → B} (ht : r ∘ t = a ∘ some) {j : ι} (hj : IsUnit (x j-y j)) :
    ∃ c : Option ι → B, r ∘ c = a ∧ geoHyperPoint c (p ∘ some) = p ∧
      geoHyperPoint c (q ∘ some) = q := by
  classical
  let u := fun i => p (some i) - q (some i)
  have h (i) : r (p (some i)) = x i := congrFun hp (some i)
  have h' (i) : r (q (some i)) = y i := congrFun hq (some i)
  have hu : IsUnit (u j) := hr _ (by rw [show u j = _ from rfl,map_sub,h,h']; exact hj)
  let w := p none - q none - ∑ i, t i * u i
  obtain ⟨v,hv⟩ := (show u j ∣ w from hu.dvd)
  have hv' : r v = 0 := by
    have he (i) : r (t i) = a (some i) := congrFun ht i
    have h₁ : r (p none) = a none + ∑ i, a (some i) * x i := congrFun hp none
    have h₂ : r (q none) = a none + ∑ i, a (some i) * y i := congrFun hq none
    apply (hu.map r).mul_left_cancel
    rw [← map_mul,← hv,mul_zero]
    simp only [w,u,map_sub,map_sum,map_mul,h,h',he,h₁,h₂,mul_sub,Finset.sum_sub_distrib]
    ring
  let s := fun i => t i + if i = j then v else 0
  have hs : r ∘ s = a ∘ some := by
    rw [← ht]
    funext i
    by_cases he : i = j <;> simp [s,he,hv']
  refine ⟨_,geoSlopeSection_map r hp hs,geoSlopeSection_first s p,geoSlopeSection_second s p q ?_⟩
  change ∑ i, s i * u i = _
  simp only [s,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [mul_comm v,← hv]
  unfold w
  ring

end
end Bogomolov