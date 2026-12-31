import Bogomolov.MetricMixedJet
import Bogomolov.GeoTanRealEnd

/-! The Hilbert functions of scaled graph embeddings survive extension
of scalars. In particular the first variation is intrinsic over the
original field and is shared by all its embeddings. -/

open Set Filter Module
namespace Bogomolov
noncomputable section

variable {I A F L Y : Type*} [Field F] [Field L] [Fintype I] [AddCommGroup A]
    {P : A → I → F} {σ : F →+* L} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (H : PolarizedModel P) (u : GeoAlgebraicEnd P)
    [IsAlgClosed L] (a b : ℕ)

theorem GeoExtension.metricEndPower_embed (x : A) :
    ∃ c : L, c ≠ 0 ∧
      metricEndPower (B.endomorphism H.toKummerPresentation u) a b
        (B.embed H.toKummerPresentation x) = c • (σ ∘ metricEndPower u a b x) := by
  let D := H.toKummerPresentation
  obtain ⟨p,hp,he⟩ := B.coords_embed D (u.toAddMonoidHom x)
  obtain ⟨q,hq,hf⟩ := B.coords_embed D x
  refine ⟨p^a*q^b,mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq),?_⟩
  change boxCoords (veronese a (B.coords D (B.extendEnd D u (B.embed D x))))
      (veronese b (B.coords D (B.embed D x))) =
    _ • (σ ∘ boxCoords (veronese a (P (u.toAddMonoidHom x))) (veronese b (P x)))
  rw [B.extendEnd_embed,he,hf,veronese_scalar,veronese_scalar,boxCoords_scale,boxCoords_map]
  have hu (n : ℕ) (v : I → F) : veronese n (σ ∘ v) = σ ∘ veronese n v := by
    funext i
    simp only [veronese,Function.comp_apply,map_prod]
  rw [hu,hu]

variable [CharZero L] {b} (hb : 0 < b)

include hb in
theorem GeoExtension.metricEndPower_hilbert (S : Set A) :
    hilbert (locusIdeal (metricEndPower (B.endomorphism H.toKummerPresentation u) a b)
      (B.subvar H.toKummerPresentation S)) =
      hilbert (locusIdeal (metricEndPower u a b) S) := by
  have hz := (metricEndPower_closed (B.polarized H) (B.endomorphism H.toKummerPresentation u) a hb).2
  rw [GeoExtension.subvar,← hz,geo_locus_closure,geo_reparam_locus
    (B.metricEndPower_embed H u a b),geo_scalar_hilbert]

include hb in
theorem GeoExtension.metricEndPower_degree (S : Set A) :
    projectiveDegree (metricEndPower (B.endomorphism H.toKummerPresentation u) a b)
      (B.subvar H.toKummerPresentation S) = projectiveDegree (metricEndPower u a b) S :=
  congrArg degreeOf (B.metricEndPower_hilbert H u a hb S)

variable [IsAlgClosed F] [CharZero F] {S : Set A}
    (hi : @IsIrreducible A (zariski P) S)

include hi in
theorem GeoExtension.metricEndPower_mixed (n : ℕ) (hn : 0 < n) :
    metricEndPolynomial (B.endomorphism H.toKummerPresentation u)
      (B.subvar H.toKummerPresentation S) (1/n) = metricEndPolynomial u S (1/n) := by
  have he := metricEnd_polynomial (B.polarized H) (B.endomorphism H.toKummerPresentation u)
    (B.integral H.toKummerPresentation hi) Nat.one_pos hn
  rw [B.metricEndPower_degree H u _ hn,metricEnd_polynomial H u hi Nat.one_pos hn,
    B.dimension_eq,Nat.cast_one] at he
  exact (mul_left_cancel₀ (by positivity : (n:ℝ)^dimension P S ≠ 0) he).symm

include hi in
theorem GeoExtension.metricEndPower_first :
    let R := B.coords H.toKummerPresentation
    let v := B.endomorphism H.toKummerPresentation u
    let T := B.subvar H.toKummerPresentation S
    (dimension R T:ℝ) * firstDegree (R ∘ v.toAddMonoidHom) R T =
      (dimension P S:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  intro R v T
  have h₁ : HasDerivAt (metricEndPolynomial v T)
      ((dimension R T:ℝ) * firstDegree (R ∘ v.toAddMonoidHom) R T) 0 :=
    metric_mixed_derivative _ _
  have h₂ : HasDerivAt (metricEndPolynomial u S)
      ((dimension P S:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P S) 0 :=
    metric_mixed_derivative _ _
  exact metric_sparse_derivative h₁ h₂ (B.metricEndPower_mixed H u hi)

end
end Bogomolov
