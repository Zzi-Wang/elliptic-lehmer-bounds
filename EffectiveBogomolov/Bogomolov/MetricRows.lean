import Bogomolov.MetricFamilyIsometry

/-! Recognition of a closed embedding from regular coordinates and
linear recovery of the underlying projective tuple on covering rows. -/

open Set Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J Y F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F} {d : ℕ}

def MetricRows (P : Y → I → F) (Q : Y → J → F) : Prop :=
  ∀ w : J, ∃ (ρ : I → J) (a : Y → F), w ∈ range ρ ∧ ∀ x, Q x ∘ ρ = a x • P x

theorem MetricRows.regular (h : MetricRows P Q) (hq : ∀ x, Q x ≠ 0) : RegularSeries Q P 1 := by
  intro x
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (hq x)
  obtain ⟨ρ,a,⟨i,rfl⟩,he⟩ := h w
  have ha : a x ≠ 0 := by
    intro ha
    apply hw
    change (Q x ∘ ρ) i = 0
    rw [he,ha,zero_smul]
    rfl
  refine ⟨a,ha,fun k => ?_⟩
  rw [pow_one]
  convert coordinate_section Q (ρ k) using 1
  exact funext fun y => (congrFun (he y) k).symm

theorem MetricRows.separates (h : MetricRows P Q) (hq : ∀ x, Q x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)
    (x y : Y) (c : F) (hc : c ≠ 0) (he : Q x = c • Q y) : x = y := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (hq x)
  obtain ⟨ρ,a,⟨i,rfl⟩,hu⟩ := h w
  have hv : a x • P x = c • a y • P y := by
    rw [← hu x,← hu y,he]; rfl
  have hn : a x • P x ≠ 0 := by rw [← hu x]; exact Function.ne_iff.mpr ⟨i,hw⟩
  have ha : a x ≠ 0 := fun hh => hn (by rw [hh,zero_smul])
  have hb : a y ≠ 0 := fun hh => hn (by rw [hv,hh,zero_smul,smul_zero])
  exact hs x y _ (mul_ne_zero (inv_ne_zero ha) (mul_ne_zero hc hb))
    (by rw [mul_smul,mul_smul,← hv,inv_smul_smul₀ ha])

variable [Fintype I]

theorem MetricRows.closed (h : MetricRows P Q) (hq : ∀ x, Q x ≠ 0)
    (hR : RegularSeries P Q d) (hc : projectivelyClosed P) :
    projectivelyClosed Q := by
  intro z hz he
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hz
  obtain ⟨ρ,a,⟨i,rfl⟩,hρ⟩ := h w
  let v := z ∘ ρ
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨i,hw⟩
  obtain ⟨x,b,hb,hx⟩ := hc v hv (by
    rintro f ⟨⟨n,hd⟩,hf⟩
    have h' := he (rename ρ f) ⟨⟨n,hd.rename_isHomogeneous⟩,fun y => by
      rw [eval_rename,hρ,hd.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h'
    exact h')
  obtain ⟨p,c,hp,hc',hpc⟩ := metricSeries_chart hR x
  have heq (k l : J) : z k * Q x l = z l * Q x k := by
    let f := X k * rename ρ (p l) - X l * rename ρ (p k)
    have hd : f.IsHomogeneous (1+d) := ((isHomogeneous_X F _).mul
      (hp l).rename_isHomogeneous).sub ((isHomogeneous_X F _).mul (hp k).rename_isHomogeneous)
    have h' := he f ⟨⟨_,hd⟩,fun y => by
      simp only [f,map_sub,map_mul,eval_X,eval_rename,hρ,(hp k).eval_smul,(hp l).eval_smul,hpc]
      ring⟩
    simp only [f,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero] at h'
    change z k * eval v (p l) = z l * eval v (p k) at h'
    have hq (m) : eval v (p m) = (b^d*c x) * Q x m := by
      rw [hx,(hp m).eval_smul,hpc,mul_assoc]
    rw [hq,hq,mul_left_comm,mul_left_comm (z l)] at h'
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hb) hc') h'
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (hq x)
  have hw' : Q x (ρ i) ≠ 0 := right_ne_zero_of_mul ((heq k (ρ i)).trans_ne (mul_ne_zero hw hk))
  refine ⟨x,z (ρ i) / Q x (ρ i),div_ne_zero hw hw',funext fun l => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hw']
  exact heq l (ρ i)

variable [Fintype J]

theorem MetricRows.topology (h : MetricRows P Q) (hq : ∀ x, Q x ≠ 0)
    (hR : RegularSeries P Q d) : zariski Q = zariski P :=
  TopologicalSpace.ext (funext fun S => propext
    ⟨continuous_def.mp hR.continuous S,continuous_def.mp (h.regular hq).continuous S⟩)

theorem MetricRows.dimension_eq (h : MetricRows P Q) (hp : ∀ x, P x ≠ 0)
    (hq : ∀ x, Q x ≠ 0) (hR : RegularSeries P Q d) {S : Set Y}
    (hi : @IsIrreducible Y (zariski P) S) : dimension Q S = dimension P S := by
  let p : S → Y := Subtype.val
  have H₁ := hR.pull p
  have H₂ := (h.regular hq).pull p
  have h₁ : @IsIrreducible S (zariski (P ∘ p)) univ := geo_restrict_irreducible hi
  have h₂ := H₁.irreducible h₁
  rw [← slice_dimension,← slice_dimension P]
  exact le_antisymm (H₁.dimension_le (fun _ => hp _) (fun _ => hq _) h₁)
    (H₂.dimension_le (fun _ => hq _) (fun _ => hp _) h₂)

end
end Bogomolov
