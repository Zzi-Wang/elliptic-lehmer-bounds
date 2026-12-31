import Bogomolov.ArithArchSlope
import Bogomolov.ArithArchProduct
import Bogomolov.ArithPowerStaircase

/-! A product of two weighted systems on the same curve, allowing
an exponential error in the complex sup comparison. -/
namespace Bogomolov
open Set Module Real Filter Topology
noncomputable section

variable {X I J K F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Fintype I] [Fintype J] [Field K] [NumberField K]
    {P : X → I → F} {Q : X → J → F} {n : ℕ} {σ : K →+* F}
    {C : SeriesChart (seriesPower P n) σ} {D : SeriesChart (seriesPower Q n) σ}
    {G : ConjugateGauge K (Fin (powerRank P n))} {H : ConjugateGauge K (Fin (powerRank Q n))}
    {δ : ℝ}

def gaugeWeights (σ : K →+* F) : Option (Fin (finrank ℚ K) × Fin (finrank ℚ K)) → F :=
  fun o => Option.elim o 1 (outerVector (σ ∘ finBasis ℚ K) (σ ∘ finBasis ℚ K))

def GaugeProduct (C : SeriesChart (seriesPower P n) σ) (D : SeriesChart (seriesPower Q n) σ)
    (G : ConjugateGauge K (Fin (powerRank P n))) (H : ConjugateGauge K (Fin (powerRank Q n)))
    (δ : ℝ) : Prop :=
  ∀ (τ : F →+* ℂ) (x : Fin (powerRank P n) → K) (y : Fin (powerRank Q n) → K)
    (a b : ℝ), (G.gauge (τ.comp σ)).size ((τ.comp σ) ∘ x) ≤ exp (-a) →
      (H.gauge (τ.comp σ)).size ((τ.comp σ) ∘ y) ≤ exp (-b) →
      ArchBound τ (diagonalSeries P Q) n (C.section x * D.section y) (a+b-n*δ)

theorem GaugeProduct.small (h : GaugeProduct C D G H δ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    {x : Fin (powerRank P n) → K} {y : Fin (powerRank Q n) → K}
    {a b : ℝ} (hx : x ∈ columnLattice C.table (finBasis ℚ K))
    (hy : y ∈ columnLattice D.table (finBasis ℚ K))
    (hx' : ∀ v, (G.gauge v).size (v ∘ x) ≤ exp (-a))
    (hy' : ∀ v, (H.gauge v).size (v ∘ y) ≤ exp (-b)) :
    PowerSmall (diagonalSeries P Q) n (Submodule.span F {C.section x * D.section y})
      (a+b-(n*δ+absHeight (gaugeWeights σ))) := by
  have ht := integralSections_mul (seriesPower_diagonal P Q n) (C.section_integral hx)
    (D.section_integral hy)
  have ht' : C.section x * D.section y ∈
      integralSections (seriesPower (diagonalSeries P Q) n) (gaugeWeights σ) :=
    integralSections_reindex _ (e := some) (fun _ => rfl) ht
  rw [← sub_sub]
  exact archBound_powerSmall ⟨none,rfl⟩ (diagonal_nonzero hp hq) ht'
    (fun τ => h τ x y _ _ (hx' _) (hy' _))

def SeriesChart.weightedMean {P : X → I → F} (C : SeriesChart P σ)
    (G : ConjugateGauge K (Fin (arithRank P))) := C.weightedDegree G / arithRank P

omit [IsAlgClosed F] in
theorem gauge_mean_estimate {p : ℕ} (hp : 0 < p) {A W : ℝ} {α : Fin p → ℝ}
    (h : A ≤ (∑ i, α i) + p*(2*log p+W)) :
    A/p - (2*log p+W) ≤ (∑ i, α i)/p := by
  rw [sub_le_iff_le_add,div_le_iff₀ (Nat.cast_pos.mpr hp),add_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  linarith

theorem GaugeProduct.mean_bound (h : GaugeProduct C D G H δ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension (diagonalSeries P Q) univ = 1)
    {B : ℝ} (hB : ∀ n, seriesMaximum (seriesPower (diagonalSeries P Q) n) 0 ≤ n*B)
    (hn : 0 < n) :
    ((powerRank P n:ℝ)+powerRank Q n-1) *
      (C.weightedMean G + D.weightedMean H - n*δ -
        (2*log (powerRank P n)+2*log (powerRank Q n)+2*weightedSiegelConstant K F +
          absHeight (gaugeWeights σ))) ≤
      n*B + (n:ℝ)^2*(projectiveVolume (diagonalSeries P Q)/2) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h₁ := powerRank_pos hp n
  have h₂ := powerRank_pos hq n
  obtain ⟨α,x,ha,hx,hx',hl⟩ := C.weighted_siegel G h₁
  obtain ⟨β,y,hb,hy,hy',hr⟩ := D.weighted_siegel H h₂
  have hv := powerSmall_curve hp hq hi hd hB h₁ h₂ hn ha hb hx hy
    (fun _ => C.section_mem _) (fun _ => D.section_mem _)
    (fun i j => h.small hp hq (hx' i).1 (hy' j).1 (hx' i).2 (hy' j).2)
  have h₃ : 0 ≤ (powerRank P n:ℝ)+powerRank Q n-1 := by
    have h' : (1:ℝ) ≤ powerRank P n := by exact_mod_cast h₁
    linarith [Nat.cast_nonneg (α := ℝ) (powerRank Q n)]
  apply le_trans _ hv
  apply mul_le_mul_of_nonneg_left _ h₃
  change _ ≤ (∑ i, α i) / (powerRank P n:ℝ) + (∑ i, β i) / (powerRank Q n:ℝ) - _
  have h₄ := gauge_mean_estimate h₁ hl
  have h₅ := gauge_mean_estimate h₂ hr
  unfold SeriesChart.weightedMean
  unfold powerRank at *
  linarith

end
end Bogomolov
