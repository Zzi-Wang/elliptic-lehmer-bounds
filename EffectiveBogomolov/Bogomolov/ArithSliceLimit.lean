import Bogomolov.ArithWeightedIndex

/-! Taking the graph limit at fixed integral weights. The choices
of cuts, their multiplicities and the local number fields are free
to vary throughout the sequence. -/
namespace Bogomolov
open Set NumberField Filter Topology
open scoped Pointwise
noncomputable section

variable {A I F : Type*} [Field F] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    {P : A → I → F} {K : IntermediateField ℚ F} {d : ℕ}
    {S : Set A} (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (v : InfinitePlace K)
    (u w : geoEndRing H) (W : SquareWeights) {r : ℕ} {x y t L a : ℝ}

theorem ProjectiveMetricModel.square_slice_limit (hd : dimension P S = 1+r)
    (ht : t ∈ thresholds P 1 S) (hx : 0 < x) (hy : 0 < y)
    (hu : ∀ z, canonical P 1 (u.val z) ≤ x * canonical P 1 z)
    (hw : ∀ z, canonical P 1 (w.val z) ≤ y * canonical P 1 z)
    {σ : Bool} {T : ℕ → Set A} {U : ℕ → Set (A × A)} {m m' N : ℕ → ℕ}
    {c c' δ target : ℕ → ℝ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0))
    (hδ : Tendsto (fun k => N k * δ k / graphScale k) atTop (𝓝 0))
    (hf : ∀ᶠ k in atTop, SparseFlag (orbitPair P k) S (T k) r (m k) (c k))
    (hl : ∀ᶠ k in atTop, SparseFlag (squareBase H w W σ k)
      (T k ×ˢ T k) (U k) 1 (m' k) (c' k))
    (hg : ∀ᶠ k in atTop, D.surfaceDegrees H hs v u w W σ k (T k))
    (hn : ∀ᶠ k in atTop, 0 < N k) (hδ' : ∀ᶠ k in atTop, 0 ≤ δ k)
    (htest : ∀ᶠ k in atTop, (squareLeft H u W σ k).LineTests
      (squareRight H u W k) (U k) (N k) (target k) (δ k) (arithTwistScale W k x*a))
    (hL : Tendsto (fun k => target k / arithIndexScale W (1+r) k (m k) (m' k) x y)
      atTop (𝓝 L)) :
    L ≤ D.weightedIndexLeading H hs v u w W (dimension P S) x y t a := by
  obtain ⟨B,C,_,_,h⟩ := D.square_weighted_bound H hs v u w W hd ht hx hy hu hw
  rw [hd]
  apply le_of_tendsto_of_tendsto hL
    (D.weightedIndex_limit H hs v u w W (1+r) x y t a B C hc hc' hδ)
  filter_upwards [hf,hl,hg,hn,hδ',htest] with k h₁ h₂ h₃ h₄ h₅ h₆
  exact h σ k h₁ h₂ h₃ h₄ h₅ h₆

theorem arith_graph_error_small {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ᶠ k in atTop, 0 ≤ f k ∧ f k ≤ B) :
    Tendsto (fun k => f k / graphScale k) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds (x := B) |>.div_atTop graphScale_tendsto)
  · exact hf.mono fun k h => div_nonneg h.1 (graphScale_pos k).le
  · exact hf.mono fun k h => div_le_div_of_nonneg_right h.2 (graphScale_pos k).le

theorem arith_index_leading_limit {D a L : ℝ} {h ε δ : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 L))
    (he : Tendsto ε atTop (𝓝 0)) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (1+2*ε n)*h n + 4*D^2*δ n*a) atTop (𝓝 L) := by
  have ht := (((he.const_mul 2).const_add 1).mul hh).add ((hd.const_mul (4*D^2)).mul_const a)
  rwa [mul_zero,add_zero,one_mul,mul_zero,zero_mul,add_zero] at ht

end
end Bogomolov
