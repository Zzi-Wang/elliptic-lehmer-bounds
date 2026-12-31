import Bogomolov.MetricCone

/-! Field extension of the projective cone. All homogeneous equations
with coefficients in the larger field follow from those over the
smaller field. A single finite family works simultaneously in every
extension. -/

open MvPolynomial Module
namespace Bogomolov
noncomputable section

variable {I K L A : Type*} [Field K] [Field L] {P : A → I → K}

theorem equation_extension (σ : K →+* L) {f : MvPolynomial I K}
    (hf : f ∈ equations P) :
    MvPolynomial.map σ f ∈ equations (fun a => σ ∘ P a) := by
  obtain ⟨n,hn⟩ := hf.1
  exact ⟨⟨n,hn.map σ⟩,fun a => by rw [← MvPolynomial.map_eval,hf.2,map_zero]⟩

variable [Fintype I]

theorem metricCone_extension (σ : K →+* L) (x : I → L) :
    x ∈ metricCone (fun a => σ ∘ P a) ↔
    x ≠ 0 ∧ ∀ f ∈ equations P, eval x (MvPolynomial.map σ f) = 0 := by
  classical
  refine ⟨fun h => ⟨h.1,fun f hf => h.2 _ (equation_extension σ hf)⟩,?_⟩
  rintro ⟨hx,he⟩
  refine ⟨hx,?_⟩
  rintro g ⟨⟨d,hd⟩,hg⟩
  let _ := σ.toAlgebra
  let b := Module.Free.chooseBasis K L
  obtain ⟨a,ha⟩ := homogeneous_tensor hd
  let s := Finset.univ.biUnion fun u => (b.repr (a u)).support
  have hrepr (u : Fin d → I) :
      a u = ∑ i ∈ s, σ (b.coord i (a u)) * b i := by
    have h := b.linearCombination_repr (a u)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _
      (show (b.repr (a u)).support ⊆ s from Finset.subset_biUnion_of_mem
        (fun t => (b.repr (a t)).support) (Finset.mem_univ u))
      (fun i r => r • b i) (fun _ _ => zero_smul ..)] at h
    exact h.symm
  let p (i : Free.ChooseBasisIndex K L) (_ : Unit) (u : Fin d → I) := b.coord i (a u)
  let q i := tensorPolynomial (Function.uncurry (p i)) ()
  have hq (i : Free.ChooseBasisIndex K L) : q i ∈ equations P := by
    refine ⟨⟨d,tensorPolynomial_homogeneous _ _⟩,fun y => ?_⟩
    have h : eval (P y) (q i) = b.coord i (eval (σ ∘ P y) g) := by
      rw [ha,map_sum]
      unfold q
      rw [tensorPolynomial_eval]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [p,Function.uncurry_apply_pair,Function.comp_apply,← map_prod]
      rw [mul_comm (a u)]
      change _ = b.coord i ((∏ k, P y (u k)) • a u)
      rw [map_smul,smul_eq_mul,mul_comm]
    rw [h,hg,map_zero]
  have hzero (i : Free.ChooseBasisIndex K L) :
      (∑ u, σ (b.coord i (a u)) * ∏ k, x (u k)) = 0 := by
    have h := he (q i) (hq i)
    unfold q at h
    rw [tensorPolynomial_map,tensorPolynomial_eval] at h
    exact h
  rw [ha]
  calc
    _ = ∑ u, ∑ i ∈ s, b i * (σ (b.coord i (a u)) * ∏ k, x (u k)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      conv_lhs => rw [hrepr,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum,hzero,mul_zero]

def finiteConeEquations (P : A → I → K) (s : Finset (MvPolynomial I K)) : Prop :=
  (s : Set (MvPolynomial I K)) ⊆ equations P ∧
    Ideal.span (equations P) = Ideal.span (s : Set (MvPolynomial I K))

theorem finiteConeEquations_exists (P : A → I → K) :
    ∃ s, finiteConeEquations P s :=
  (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Ideal.fg_of_isNoetherianRing (Ideal.span (equations P)))

theorem finiteConeEquations.extension {s : Finset (MvPolynomial I K)}
    (hs : finiteConeEquations P s) (σ : K →+* L) (x : I → L) :
    x ∈ metricCone (fun a => σ ∘ P a) ↔
    x ≠ 0 ∧ ∀ f ∈ s, eval x (MvPolynomial.map σ f) = 0 := by
  rw [metricCone_extension]
  refine and_congr_right fun _ => ⟨fun h f hf => h f (hs.1 hf),fun h f hf => ?_⟩
  have hle : Ideal.span (equations P) ≤ RingHom.ker ((eval x).comp (MvPolynomial.map σ)) := by
    rw [hs.2]
    exact Ideal.span_le.mpr fun g hg => h g hg
  exact hle (Ideal.subset_span hf)

theorem metricCone_map_iff (σ : K →+* L) (x : I → K) :
    σ ∘ x ∈ metricCone (fun a => σ ∘ P a) ↔ x ∈ metricCone P := by
  rw [metricCone_extension]
  have h : σ ∘ x ≠ 0 ↔ x ≠ 0 := by simp [Function.ne_iff]
  simp only [metricCone,Set.mem_ofPred,h,← MvPolynomial.map_eval,map_eq_zero]

end
end Bogomolov
