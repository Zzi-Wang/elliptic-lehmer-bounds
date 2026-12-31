import Bogomolov.ArithPencilDivision
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The ratio of a regular pencil is transcendental as soon as the
corresponding homogeneous rank increases beyond the regularity threshold. -/
namespace Bogomolov
open Finset Module Polynomial IntermediateField
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V : Submodule K L} {N m n : ℕ} {x y : L}

theorem PencilRegular.transcendental (h : PencilRegular U V x y N)
    (hu : U.FG) (hv : V.FG) (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (hn : N ≤ n) (hr : biSpaceRank U V (m,n) < biSpaceRank U V (m,n+1)) :
    Transcendental K (y/x) := by
  have := biSpace_finite hu hv (m,n)
  let W := (biSpace U V (m,n)).map (LinearMap.mulRight K x)
  have hw : finrank K W ≤ finrank K (biSpace U V (m,n)) :=
    Submodule.finrank_map_le _ _
  have : Module.Finite K W := inferInstanceAs
    (Module.Finite K ((biSpace U V (m,n)).map (LinearMap.mulRight K x)))
  have he : ¬biSpace U V (m,n+1) ≤ W := by
    intro h'
    have hl := (Submodule.finrank_mono h').trans hw
    exact hr.not_ge (Int.ofNat_le.mpr hl)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp he
  apply transcendental_iff.mpr
  intro p hp
  by_contra hne
  let f (i : ℕ) := p.coeff i • z
  have hf (i) (_ : i ≤ p.natDegree) : f i ∈ biSpace U V (m,n+1) :=
    Submodule.smul_mem _ _ hz
  have hp' : ∑ i ∈ range (p.natDegree+1), f i * (y/x)^i = 0 := by
    rw [aeval_eq_sum_range] at hp
    rw [← mul_zero z,← hp,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm,← smul_mul_assoc]
  obtain ⟨r,hr',he'⟩ := h.lead_eval hx hy (div_mul_cancel₀ y hx') hn f p.natDegree hf hp'
  have hh : p.leadingCoeff • z ∈ W := by
    change p.coeff p.natDegree • z ∈ W
    exact ⟨r,hr',he'.symm⟩
  exact hz' ((W.smul_mem_iff (leadingCoeff_ne_zero.mpr hne)).mp hh)

def pencilGen (K : Type*) [Field K] [Algebra K L] (t : L) : K⟮t⟯ :=
  ⟨t,IntermediateField.mem_adjoin_simple_self K t⟩

theorem pencilGen_eval (t : L) (p : K[X]) :
    ((aeval (pencilGen K t) p : K⟮t⟯) : L) = aeval t p := by
  exact aeval_algHom_apply (K⟮t⟯.val) (pencilGen K t) p |>.symm

theorem pencilGen_fraction (t : L) (r : K⟮t⟯) :
    ∃ p q : K[X], aeval (pencilGen K t) q ≠ 0 ∧
      r * aeval (pencilGen K t) q = aeval (pencilGen K t) p := by
  by_cases hr : r = 0
  · exact ⟨0,1,by simp,by simp [hr]⟩
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff K (r:L)).mp r.prop
  have hq : aeval t q ≠ 0 := by
    intro h
    rw [h,div_zero] at he
    exact hr (Subtype.ext he)
  refine ⟨p,q,fun h => hq ?_,Subtype.ext ?_⟩
  · rw [← pencilGen_eval,h]
    rfl
  · change (r:L) * ((aeval (pencilGen K t) q : K⟮t⟯):L) = _
    rw [pencilGen_eval,pencilGen_eval]
    exact (eq_div_iff hq).mp he


theorem pencilGen_transcendental {t : L} (ht : Transcendental K t) :
    Transcendental K (pencilGen K t) := by
  apply transcendental_iff.mpr
  intro p hp
  apply (transcendental_iff.mp ht p)
  rw [← pencilGen_eval,hp]
  rfl

end
end Bogomolov
