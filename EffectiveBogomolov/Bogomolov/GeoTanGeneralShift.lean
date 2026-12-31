import Bogomolov.GeoTanPrimeDirections

/-! Varying a selected block of coefficients after a generic
projection. The final coefficients still lie in their prescribed
infinite sets, and any fixed nonvanishing condition can be kept. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι J F : Type*} [Field F] [Fintype J] [DecidableEq ι]
    (a : ι → F) (j : J → ι)

def geoAdjust (b : J → F) (i : ι) := a i - ∑ t, if j t = i then b t else 0

theorem geoAdjust_selected (hj : Function.Injective j) (b : J → F) (k : J) :
    geoAdjust a j b (j k) = a (j k) - b k := by
  classical
  simp [geoAdjust,hj.eq_iff]

theorem geoAdjust_outside (b : J → F) {i : ι} (hi : i ∉ range j) :
    geoAdjust a j b i = a i := by
  have h (k) : j k ≠ i := fun he => hi ⟨k,he⟩
  simp [geoAdjust,h]

theorem geoAdjust_general {p : MvPolynomial ι F} (hp : eval a p ≠ 0) :
    GeoGeneral (fun b : J → F => eval (geoAdjust a j b) p ≠ 0) := by
  let Q (i : ι) : MvPolynomial J F := C (a i) - ∑ t, if j t = i then X t else 0
  have he (x : J → F) : eval x (aeval Q p) = eval (geoAdjust a j x) p := by
    rw [eval_substitute]
    congr 2
    funext i
    simp [Q,geoAdjust,apply_ite (eval x)]
  refine ⟨aeval Q p,?_,fun b hb => fun h => hb ((he b).trans h)⟩
  intro hn
  apply hp
  rw [← show geoAdjust a j 0 = a from funext fun _ => by simp [geoAdjust],← he,hn,map_zero]

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype ι]

theorem geoAdjust_combination (v : ι → V) (b : J → F) :
    geoCombination v (geoAdjust a j b) =
      geoCombination v a - geoCombination (v ∘ j) b := by
  simp only [geoAdjust,geoCombination,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem geoAdjust_exists {S : ι → Set F} (hs : ∀ i, (S i).Infinite) (ha : ∀ i, a i ∈ S i)
    (hj : Function.Injective j) {p : MvPolynomial ι F} (hp : eval a p ≠ 0)
    (v : ι → V) {R : V → Prop}
    (hr : GeoGeneral (fun b : J → F => R (geoCombination v a - geoCombination (v ∘ j) b))) :
    ∃ c : ι → F, (∀ i, c i ∈ S i) ∧ eval c p ≠ 0 ∧ R (geoCombination v c) := by
  let T := fun k => (fun y => a (j k)-y) '' S (j k)
  have ht (k) : (T k).Infinite := (hs _).image sub_right_injective.injOn
  obtain ⟨b,hb,he,hr'⟩ := ((geoAdjust_general a j hp).and hr).exists T ht
  refine ⟨geoAdjust a j b,fun i => ?_,he,by rw [geoAdjust_combination]; exact hr'⟩
  by_cases hi : i ∈ range j
  · obtain ⟨k,rfl⟩ := hi
    obtain ⟨y,hy,hy'⟩ := hb k
    rw [geoAdjust_selected _ _ hj,← hy',sub_sub_cancel]
    exact hy
  · rw [geoAdjust_outside _ _ _ hi]
    exact ha i

end
end Bogomolov