import Bogomolov.Archimedean

/-! Spectral trace factors on a self-product. Real eigenspace dimensions
are used throughout, so the mixed degree has the factor 1/(2r). -/
namespace Bogomolov
open MeasureTheory Module Real
noncomputable section
variable {ι : Type*} [Fintype ι] (q : ι → ℝ) (D r : ℝ)

def band (i : ι) := Finset.univ.filter fun j => q j = q i

theorem band_self (i : ι) : i ∈ band q i := by simp [band]

theorem band_eq {i k : ι} (hk : k ∈ band q i) : q k = q i :=
  (Finset.mem_filter.mp hk).2

theorem band_card {g : ℝ} (hn : (Fintype.card ι : ℝ) = 2*g) (i : ι) :
    ((band q i).card : ℝ) ≤ 2*g := by
  rw [← hn]
  exact_mod_cast Finset.card_le_univ (band q i)

def bandDegree (i : ι) := ((band q i).card:ℝ)*q i*D/(2*r)

def shift (q : ι → ℝ) (r : ℝ) (i j : ι) := if q i = q j then q i / r else 0

omit [Fintype ι] in
theorem shift_range (hq : ∀ i, 0 < q i) (hr : 1 ≤ r) (i j : ι) :
    0 ≤ shift q r i j ∧ shift q r i j ≤ q i := by
  have h := hq i
  have hr' : 0 < r := by linarith
  unfold shift
  split
  · exact ⟨by positivity,div_le_self h.le hr⟩
  · exact ⟨le_rfl,h.le⟩

theorem bandDegree_pos (hq : ∀ i, 0 < q i) (hr : 0 < r) (hD : 0 < D) (i : ι) :
    0 < bandDegree q D r i := by
  have hi := hq i
  have hc := Finset.card_pos.mpr (show (band q i).Nonempty from ⟨i,band_self q i⟩)
  unfold bandDegree
  positivity

theorem bandDegree_le {g : ℝ} (hn : (Fintype.card ι : ℝ) = 2*g) (hq : ∀ i, 0 < q i)
    (hr : 1 ≤ r) (hD : 0 < D) (i : ι) : bandDegree q D r i ≤ g*q i*D := by
  have hi := hq i
  have hc := band_card q hn i
  have hg : 0 ≤ g := by linarith [Nat.cast_nonneg (α := ℝ) (band q i).card]
  have hr' : 0 < r := by linarith
  rw [bandDegree,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*g*q i*D := by gcongr
    _ = g*q i*D*2 := by ring
    _ ≤ _ := by gcongr; linarith

variable {E X κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype κ] [Fintype V] [DecidableEq ι]

theorem band_block_mean (M : TorusSample E X ι κ) (hQ : MeanDiagonal M.b M.ρ M.T q)
    (i j : ι) :
    blockIntegral M (band q i) (band q j) (fun _ => 1) =
      if q i = q j then ((band q j).card:ℝ) * (q i)^2 else 0 := by
  classical
  rw [blockIntegral_eq M _ _ (Trig.const M.periods 1)]
  unfold MeanDiagonal at hQ
  simp only [pairing,mul_one,hQ,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_ite_eq]
  by_cases he : q i = q j
  · rw [ite_eq_left he]
    have he' : band q i = band q j := by simp only [band,he]
    rw [he',he]
    calc
      _ = ∑ _k ∈ band q j, (q j)^2 := by
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk,band_eq q hk]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right fun h => he ((band_eq q hk).symm.trans (band_eq q h))

theorem band_primitive (M : V → TorusSample E X ι κ) (w : V → ℝ)
    (hws : ∑ l, w l = 1) (hQ : ∀ l, MeanDiagonal (M l).b (M l).ρ (M l).T q)
    (hr : 0 < r) (i j : ι) :
    -(D^2/r^2) * (∑ l, w l * blockIntegral (M l) (band q i) (band q j) (fun _ => 1)) +
      shift q r i j * (2*D*bandDegree q D r j) = 0 := by
  simp_rw [fun l => band_block_mean q (M l) (hQ l) i j]
  rw [← Finset.sum_mul,hws,one_mul,shift,bandDegree]
  split
  · rename_i he
    rw [he]
    field_simp
    ring
  · ring

end
end Bogomolov
