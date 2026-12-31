import Bogomolov.ArithWeightedSiegel
import Bogomolov.ArithPowerSmall

/-! Finite-place integrality in a fixed family of generators. The
coefficient arrays allow one fixed field basis at every degree. -/
namespace Bogomolov
open Set Module
noncomputable section

variable {X I J L T U K F : Type*} [Field F] [Field K]
    {P : X → I → F} {Q : X → J → F} {R : X → L → F}
    {s t : X → F} {w : T → F} {u : U → F} {p : I → J → L}

def integralSections (P : X → I → F) (w : T → F) :=
  Submodule.span ℤ (range (fun z : T × I => w z.1 • (fun x => P x z.2)))

theorem integralSections_mul (h : SectionProduct P Q R p)
    (hs : s ∈ integralSections P w) (ht : t ∈ integralSections Q u) :
    s*t ∈ integralSections R (outerVector w u) := by
  induction hs, ht using Submodule.span_induction₂ with
  | mem_mem s t hs ht =>
    obtain ⟨⟨a,i⟩,rfl⟩ := hs
    obtain ⟨⟨b,j⟩,rfl⟩ := ht
    apply Submodule.subset_span
    refine ⟨((a,b),p i j),?_⟩
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,outerVector,← h x i j]
    ring
  | zero_left _ _ => rw [zero_mul];exact Submodule.zero_mem _
  | zero_right _ _ => rw [mul_zero];exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul];exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
  | smul_left a _ _ _ _ ih => rw [smul_mul_assoc];exact Submodule.smul_mem _ a ih
  | smul_right a _ _ _ _ ih => rw [mul_smul_comm];exact Submodule.smul_mem _ a ih

theorem integralSections_reindex (P : X → I → F) {e : T → U} (he : ∀ i, w i = u (e i)) :
    integralSections P w ≤ integralSections P u := by
  apply Submodule.span_mono
  rintro _ ⟨⟨j,i⟩,rfl⟩
  exact ⟨(e j,i),by simp only [he]⟩

theorem integralSections_power {n : ℕ} (hs : s ∈ integralSections (seriesPower P n) w)
    (m : ℕ) : s^m ∈ integralSections (seriesPower P (m*n)) (veronese m w) := by
  induction m with
  | zero =>
    rw [pow_zero,zero_mul]
    apply Submodule.subset_span
    refine ⟨(Fin.elim0,Fin.elim0),?_⟩
    funext x
    simp [seriesPower,veronese]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    apply integralSections_reindex _ (e := fun z : (Fin m → T) × T =>
      Fin.append z.1 (fun _ : Fin 1 => z.2)) _ (integralSections_mul (seriesPower_prod P _ _) ih hs)
    intro i
    simp [outerVector,veronese,Fin.prod_univ_add]

theorem integralSections_linear (hs : s ∈ integralSections P w) : s ∈ linearSeries P := by
  have h : integralSections P w ≤ (linearSeries P).restrictScalars ℤ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    exact Submodule.smul_mem (linearSeries P) _ (coordinate_section P i)
  exact h hs

variable [Fintype I] {σ : K →+* F} (C : SeriesChart P σ)

omit [Fintype I] in
theorem SeriesChart.section_zsmul (z : ℤ) (x : Fin (arithRank P) → K) :
    C.section (z • x) = z • C.section x := by
  rw [← Int.cast_smul_eq_zsmul K,section_smul,map_intCast,Int.cast_smul_eq_zsmul]

omit [Fintype I] in
theorem SeriesChart.section_integralColumn (w : T → K) (a : T × I) :
    C.section (integralColumns C.table w a) =
      σ (w a.1) • (fun x => P x a.2) := by
  rw [integralColumns,C.section_smul,C.expand]
  rfl

omit [Fintype I] in
theorem SeriesChart.section_integral {w : T → K} {x : Fin (arithRank P) → K}
    (hx : x ∈ columnLattice C.table w) :
    C.section x ∈ integralSections P (σ ∘ w) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p,rfl⟩ := hv
    rw [C.section_integralColumn]
    exact Submodule.subset_span (Set.mem_range_self p)
  | zero => rw [C.section_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [C.section_add];exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [C.section_zsmul];exact Submodule.smul_mem _ a h

omit [Fintype I] in
theorem SeriesChart.integral_lift {w : T → K} (hs : s ∈ integralSections P (σ ∘ w)) :
    ∃ x ∈ columnLattice C.table w, C.section x = s := by
  induction hs using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p,rfl⟩ := hv
    exact ⟨_,Submodule.subset_span (Set.mem_range_self p),C.section_integralColumn _ _⟩
  | zero => exact ⟨0,Submodule.zero_mem _,C.section_zero⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨x,hx,rfl⟩ := h₁
    obtain ⟨y,hy,rfl⟩ := h₂
    exact ⟨_,Submodule.add_mem _ hx hy,C.section_add x y⟩
  | smul a _ _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ a hx,C.section_zsmul a x⟩

end
end Bogomolov
