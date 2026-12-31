import Bogomolov.GeoTanBertini

/-! Simultaneous generic choices of coefficients. Any nonempty
principal open can be met using a different infinite subset of the
ground field for each individual coefficient. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι κ V F : Type*} [Field F] {P Q : (ι → F) → Prop}

def GeoGeneral (P : (ι → F) → Prop) : Prop :=
  ∃ f : MvPolynomial ι F, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 → P a

theorem GeoGeneral.mono (h : GeoGeneral P) (h' : ∀ a, P a → Q a) : GeoGeneral Q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun a ha => h' a (he a ha)⟩

theorem GeoGeneral.and (hp : GeoGeneral P) (hq : GeoGeneral Q) :
    GeoGeneral (fun a => P a ∧ Q a) := by
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨g,hg,hg'⟩ := hq
  refine ⟨f*g,mul_ne_zero hf hg,fun a h => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨he _ h.1,hg' _ h.2⟩

theorem geo_general_finite [Finite κ] {R : κ → (ι → F) → Prop} (h : ∀ k, GeoGeneral (R k)) :
    GeoGeneral (fun a => ∀ k, R k a) := by
  let _ := Fintype.ofFinite κ
  choose f hf he using h
  refine ⟨∏ k, f k,Finset.prod_ne_zero_iff.mpr (fun i _ => hf i),fun a ha i => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at ha
  exact he _ _ (ha i (Finset.mem_univ _))

theorem GeoGeneral.exists (h : GeoGeneral P) (S : ι → Set F)
    (hs : ∀ i, (S i).Infinite) : ∃ a, (∀ i, a i ∈ S i) ∧ P a := by
  obtain ⟨f,hf,he⟩ := h
  by_contra! hn
  apply hf
  apply MvPolynomial.funext_set S hs
  intro x hx
  rw [map_zero]
  exact Classical.byContradiction fun h => hn x (fun i => hx i (mem_univ _)) (he x h)

theorem geo_general_basic {p : MvPolynomial ι F} (hp : p ≠ 0) :
    GeoGeneral (fun x => eval x p ≠ 0) := ⟨p,hp,fun _ h => h⟩

theorem geo_general_all (h : ∀ a, P a) : GeoGeneral P :=
  ⟨1,one_ne_zero,fun a _ => h a⟩

variable [Fintype ι] [AddCommGroup V] [Module F V]

def geoCombination (v : ι → V) (a : ι → F) := ∑ i, a i • v i

theorem geo_general_avoid (v : ι → V) (U : Submodule F V)
    {j : ι} (hj : v j ∉ U) : GeoGeneral (fun a : ι → F => geoCombination v a ∉ U) := by
  classical
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hj
  let p : MvPolynomial ι F := ∑ i, X i * C (φ (v i))
  have he (x : ι → F) : eval x p = φ (geoCombination v x) := by
    simp [p,geoCombination]
  have hne : p ≠ 0 := by
    intro h
    apply hφ
    have h' := he (Pi.single j 1)
    simpa [h,geoCombination,Pi.single_apply,ite_smul] using h'.symm
  exact ⟨p,hne,fun x hx h => hx ((he x).trans (LinearMap.mem_ker.mp (hker h)))⟩

end
end Bogomolov