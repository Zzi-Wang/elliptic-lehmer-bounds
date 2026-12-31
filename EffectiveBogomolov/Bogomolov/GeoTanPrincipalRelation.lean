import Bogomolov.GeoTanBirational
import Bogomolov.GeoTanIndependence

/-! A transcendence basis and one extra coordinate have a single
irreducible relation. Two strict prime quotients would otherwise
lift too many independent functions to the polynomial ring. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {F A ι : Type*} [Field F] [CommRing A] [IsDomain A] [Algebra F A]

theorem geo_irreducible_relation {v : ι → A} (h : ¬ AlgebraicIndependent F v) :
    ∃ p : MvPolynomial ι F, Irreducible p ∧ aeval v p = 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,hp,hne⟩ := h
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit z hz => exact ((hz.map (aeval v)).ne_zero hp).elim
  | mul a i ha hi ih =>
    rw [map_mul,mul_eq_zero] at hp
    exact hp.elim (fun h => ⟨i,hi,h⟩) (fun h => ih h ha)

theorem geo_hypersurface_equation {d : ℕ} {x : Fin d → A} (hx : IsTranscendenceBasis F x)
    (z : A) :
    ∃ p : GeoHyperRing (Fin d) F, Irreducible p ∧
      ∀ q, aeval (geoTuple z x) q = 0 ↔ p ∣ q := by
  let v := geoTuple z x
  let f := aeval (R := F) v
  have h : ¬ AlgebraicIndependent F v :=
    fun hv => (hx.1.option_iff_transcendental z).mp hv (hx.isAlgebraic.1 z)
  obtain ⟨p,hp,hf⟩ := geo_irreducible_relation h
  have h₁ (q) (hq : p ∣ q) : aeval v q = 0 := by
    obtain ⟨b,rfl⟩ := hq
    rw [map_mul,hf,zero_mul]
  refine ⟨p,hp,fun q => ⟨fun hq => ?_,h₁ q⟩⟩
  let U := Ideal.span {p}
  let π := Ideal.Quotient.mkₐ F U
  let g : (MvPolynomial (Option (Fin d)) F ⧸ U) →ₐ[F] f.range :=
    Ideal.Quotient.liftₐ U f.rangeRestrict (fun r hr => Subtype.ext
      (h₁ r (Ideal.mem_span_singleton.mp hr)))
  have hg (r) : g (π r) = f.rangeRestrict r := rfl
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨r,rfl⟩ := f.rangeRestrict_surjective y
    exact ⟨π r,hg r⟩
  have hm (i) : x i ∈ f.range :=
    ⟨X (some i),aeval_X v _⟩
  let w : Fin d → f.range := fun i => ⟨x i,hm i⟩
  have hw : AlgebraicIndependent F w := AlgebraicIndependent.of_comp f.range.val hx.1
  have _ : IsDomain (MvPolynomial (Option (Fin d)) F ⧸ U) := geoRoot_domain hp
  by_contra hn
  have hq' : π q ≠ 0 := fun h' => hn (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h'))
  have hq'' : g (π q) = 0 := Subtype.ext hq
  obtain ⟨u,hu⟩ := geo_independent_lift g hgs _ hq' hq'' hw
  obtain ⟨t,ht⟩ := geo_independent_lift π (Ideal.Quotient.mkₐ_surjective F U) p hp.ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _))) hu
  have hle := ht.lift_cardinalMk_le_trdeg.trans_eq
    (IsTranscendenceBasis.mvPolynomial (Option (Fin d)) F).lift_cardinalMk_eq_trdeg.symm
  simp at hle

end
end Bogomolov