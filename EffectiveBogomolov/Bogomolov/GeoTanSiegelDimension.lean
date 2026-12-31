import Bogomolov.GeoTanSiegelRank
import Bogomolov.GeoTanBaseDegree
import Bogomolov.LeadingTerm

/-! Hilbert dimension of the Zariski closure of a compact image.
The estimate applies without assuming projectivity of the image. -/
namespace Bogomolov
open Set Filter Module Topology Metric
noncomputable section

theorem geo_polynomial_dies (C d : ℕ) :
    Dies (fun n => (C:ℤ) * ((n+1:ℕ):ℤ)^d) (d+1) := by
  let f := fun n : ℕ => (C:ℤ) * (n:ℤ)^d
  have he : ∀ᶠ n in atTop, diff d f n = (C:ℤ) * d.factorial := by
    have h := diff_rational (h := f)
      (P := (C:ℚ) • (fun x : ℚ => x^d)) (Eventually.of_forall (fun n => by
        simp [f])) d
    rw [fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial] at h
    refine h.mono fun n hn => ?_
    have he : (diff d f n : ℚ) = (C:ℚ) * (d.factorial:ℚ) := hn
    exact_mod_cast he
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  change ∀ᶠ n in atTop, diff (d+1) (fun i => f (i+1)) n = 0
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [diff_shift,diff_succ,hN _ (by omega),hN _ (by omega),sub_self]

variable {I A E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {P : A → I → ℂ} {f : E → A}

theorem geo_siegel_dimension (hf : ∀ x, GeoHolomorphic P f x) (hn : ∀ x, P x ≠ 0)
    {K : Set E} (hk : IsCompact K) (hcov : ∀ x, ∃ y ∈ K, f y = f x) :
    dimension P (@closure _ (zariski P) (range f)) ≤ finrank ℂ E := by
  let R := range f
  let F : E → R := fun x => ⟨f x,mem_range_self x⟩
  let Q := fun x : R => P x.val
  have hF (x) : GeoHolomorphic Q F x := hf x
  have hr (x : R) : ∃ y ∈ K, F y = x := by
    obtain ⟨z,hz⟩ := x.prop
    obtain ⟨y,hy,he⟩ := hcov z
    exact ⟨_,hy,Subtype.ext (he.trans hz)⟩
  obtain ⟨C,hC⟩ := geo_siegel_rank hF (fun x => hn x.val) hk hr
  let g := fun n : ℕ => (C:ℤ) * ((n+1:ℕ):ℤ)^finrank ℂ E
  have hg : Dies g (finrank ℂ E + 1) := geo_polynomial_dies _ _
  have hle (n) : hilbert (locusIdeal P R) n ≤ g n := by
    rw [hilbert_rank]
    unfold g
    exact_mod_cast hC n
  have hm := (hilbert_numerical (locus_homogeneous P R)).dim_mono
    (show Numerical g from ⟨_,hg⟩) (locus_hilbert_pos P hn (range_nonempty _)) hle
  rw [dimension,geo_locus_closure]
  exact hm.trans (Nat.sInf_le (s := {k | Dies g (k+1)}) hg)

end
end Bogomolov