import SchemeBridge.SliceMeasurable
import Bogomolov.PointsDegree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set Filter MvPolynomial Bogomolov MeasureTheory
noncomputable section
namespace SchemeBridge
variable {I A : Type*} [Fintype I] (P : A → I → ℂ) (S : Set A)

theorem exact_card_by_embeddings (T : Set A) (k : ℕ) :
    (T.Finite ∧ T.ncard = k) ↔ Nonempty (Fin k ↪ T) ∧ ¬Nonempty (Fin (k+1) ↪ T) := by
  classical
  by_cases hf : T.Finite
  · let _ := hf.fintype
    simp only [Function.Embedding.nonempty_iff_card_le,Fintype.card_fin,
      Set.fintypeCard_eq_ncard,hf,true_and]
    omega
  · obtain ⟨U,hU,hu,hk⟩ := Set.Infinite.exists_subset_ncard_eq hf (k+1)
    let _ := hu.fintype
    obtain ⟨e⟩ : Nonempty (Fin (k+1) ↪ U) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,fintypeCard_eq_ncard,hk])
    have h : Nonempty (Fin (k+1) ↪ T) := ⟨e.trans (Set.embeddingOfSubset U T hU)⟩
    simp [hf,h]

variable (hc : projectivelyClosed P) (hz : @IsClosed A (zariski P) S)
    (hn : ∀ x, P x ≠ 0) (hs : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)

include hc hz hn hs in
theorem measurable_multiSlice_count (m k : ℕ) :
    MeasurableSet {t : Fin m → I → ℂ | (multiSlice P S t).Finite ∧
      (multiSlice P S t).ncard = k} := by
  simp_rw [exact_card_by_embeddings]
  exact (measurable_multiSlice_embeddings P S hc hz hn hs m k).inter
    (measurable_multiSlice_embeddings P S hc hz hn hs m (k+1)).compl

theorem multiSlice_succ {m : ℕ} (t : Fin (m+1) → I → ℂ) :
    multiSlice P S t = multiSlice P (slice P S (t 0)) (fun j : Fin m => t j.succ) := by
  ext x
  simp only [multiSlice,slice,mem_ofPred_eq,Fin.forall_fin_succ,and_assoc]

theorem ae_cons {m : ℕ} {p : (Fin (m+1) → I → ℂ) → Prop}
    (hm : MeasurableSet {t | p t})
    (h : ∀ᵐ x : I → ℂ, ∀ᵐ t : Fin m → I → ℂ, p (Fin.cons x t)) :
    ∀ᵐ t, p t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => I → ℂ) 0
  have hp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove _ _
  have he : MeasurableSet {v | p (e.symm v)} :=
    hm.preimage e.symm.measurable
  have ha : ∀ᵐ v ∂volume, p (e.symm v) := by
    apply (Measure.ae_prod_iff_ae_ae he).mpr
    simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq] using h
  simpa only [MeasurableEquiv.symm_apply_apply] using hp.quasiMeasurePreserving.ae ha


include hn hs in
theorem finite_has_dim_zero (h : S.Finite) : dimension P S = 0 := by
  have he := hilbert_finite hn hs S h
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le (s := {n : ℕ | Dies (hilbert (locusIdeal P S)) (n+1)})
  change ∀ᶠ n in atTop, diff 1 (hilbert (locusIdeal P S)) n = 0
  filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he] with n h₁ h₂
  rw [diff_succ,diff_zero,h₁,h₂,sub_self]

include hc hz hn hs in
/-- For Lebesgue-almost every tuple of as many linear forms as the
dimension, the number of distinct geometric points of the common
section is the factorial-normalized Hilbert degree. -/
theorem ae_slice_count {m : ℕ} (hd : dimension P S = m) :
    ∀ᵐ t : Fin m → I → ℂ, (multiSlice P S t).Finite ∧
      (multiSlice P S t).ncard = (projectiveDegree P S).toNat := by
  induction m generalizing S with
  | zero =>
    apply ae_of_all
    intro t
    have he : multiSlice P S t = S := by ext; simp [multiSlice]
    obtain ⟨hf,hD⟩ := zeroDim_card hn hs S hd
    rw [he,hD,Int.toNat_natCast]
    exact ⟨hf,rfl⟩
  | succ m ih =>
    have hne : S.Nonempty := by
      by_contra h
      have hf : S.Finite := Set.not_nonempty_iff_eq_empty.mp h ▸ Set.finite_empty
      have := finite_has_dim_zero P S hn hs hf
      omega
    apply ae_cons (measurable_multiSlice_count P S hc hz hn hs _ _)
    filter_upwards [ae_slice_degree P S hc hn hz hne hd] with x hx
    filter_upwards [ih (slice P S x) (slice_closed P S x hz) hx.1] with t ht
    simp only [multiSlice_succ,Fin.cons_zero,Fin.cons_succ]
    rwa [hx.2] at ht

end SchemeBridge
end
