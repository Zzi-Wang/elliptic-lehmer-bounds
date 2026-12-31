import Bogomolov.ArithPlaceSquare
import Bogomolov.ArithFlagDegree
import Bogomolov.MetricEndSeries

/-! Secondary projective systems on one fixed geometric fibre. -/
namespace Bogomolov
open Set NumberField
noncomputable section
variable {X Y I J F : Type*} [Field F] {P : X → I → F} {Q : X → J → F}
    {P' : Y → I → ℂ} {Q' : Y → J → ℂ} {τ : F →+* ℂ} {f : X → Y} {S : Set X}

theorem arithFiber_mono (P' : Y → I → ℂ) (f : X → Y)
    (h : @Continuous Y Y (zariski P') (zariski Q') id) (S : Set X) :
    arithFiber P' f S ⊆ arithFiber Q' f S := by
  exact @Continuous.closure_preimage_subset Y Y (zariski P') (zariski Q') id h (f '' S)

theorem arithFiber_secondary
    (h : @Continuous Y Y (zariski P') (zariski Q') id)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x)) (S : Set X)
    (hq' : ∀ x, Q' x ≠ 0) :
    MetricFiberImage (arith_slice Q S) τ Q' (arithFiber P' f S) := by
  let _ := zariski P'
  refine ⟨fun x => ?_,fun y hy => (arithFiber_image hq S hq').cone y
    (arithFiber_mono _ _ h _ hy)⟩
  obtain ⟨c,hc,he⟩ := hq x
  exact ⟨f x,subset_closure (mem_image_of_mem _ x.prop),c⁻¹,inv_ne_zero hc,
    by rw [he,inv_smul_smul₀ hc];rfl⟩

theorem arithFiber_secondary_hilbert [Fintype J]
    (h : @Continuous Y Y (zariski P') (zariski Q') id)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x)) (S : Set X) :
    hilbert (locusIdeal Q' (arithFiber P' f S)) = hilbert (locusIdeal Q S) := by
  let _ := zariski P'
  have he : locusIdeal Q' (arithFiber P' f S) = locusIdeal Q' (arithFiber Q' f S) := by
    apply le_antisymm _ (locus_antitone _ (arithFiber_mono _ _ h S))
    unfold arithFiber
    rw [geo_locus_closure Q']
    exact locus_antitone _ subset_closure
  rw [he,arithFiber_hilbert hq]

theorem arithFiber_scale_power
    (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ P' (f x) = c • (τ ∘ P x)) (a : ℕ) (x : X) :
    ∃ c : ℂ, c ≠ 0 ∧ seriesPower P' a (f x) = c • (τ ∘ seriesPower P a x) := by
  obtain ⟨c,hc,he⟩ := h x
  refine ⟨c^a,pow_ne_zero _ hc,funext fun i => ?_⟩
  simp [seriesPower,veronese,he,Finset.prod_mul_distrib]

theorem arithFiber_scale_diagonal
    (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ P' (f x) = c • (τ ∘ P x))
    (h' : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (f x) = c • (τ ∘ Q x)) (x : X) :
    ∃ c : ℂ, c ≠ 0 ∧ diagonalSeries P' Q' (f x) = c • (τ ∘ diagonalSeries P Q x) := by
  obtain ⟨a,ha,h₁⟩ := h x
  obtain ⟨b,hb,h₂⟩ := h' x
  refine ⟨a*b,mul_ne_zero ha hb,funext fun i => ?_⟩
  simp [diagonalSeries,outerVector,h₁,h₂]
  ring

end
end Bogomolov
