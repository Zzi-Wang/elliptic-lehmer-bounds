import Mathlib.Analysis.Analytic.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators

/-! Count the vectors needed to determine analytic jets on a finite
dimensional source. Multilinear Taylor coefficients need not be
symmetric. Grouping words with the same multiplicities suffices. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {ι E F 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

abbrev GeoWord (ι : Type*) (n : ℕ) := Σ m : Fin n, Fin m.val → ι

def geoExponents (w : GeoWord ι n) (i : ι) : Fin n :=
  ⟨(Finset.univ.filter fun j => w.2 j = i).card,by
    apply lt_of_le_of_lt (Finset.card_filter_le _ _)
    simp⟩

theorem geo_word_weight (w : GeoWord ι n) (c : ι → 𝕜) :
    (∏ i, c i ^ (geoExponents w i).val) = ∏ j, c (w.2 j) := by
  rw [← Finset.prod_fiberwise Finset.univ w.2 (fun j => c (w.2 j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∏ j : Fin w.1.val with w.2 j = i, c (w.2 j) =
      ∏ j : Fin w.1.val with w.2 j = i, c i :=
    Finset.prod_congr rfl fun j hj => congrArg c (Finset.mem_filter.mp hj).2
  rw [h,Finset.prod_const]
  rfl

variable (b : Basis ι 𝕜 E) (p : FormalMultilinearSeries 𝕜 E F)

def geoWordValue (w : GeoWord ι n) := p w.1.val (fun i => b (w.2 i))

def geoJetBlock (n : ℕ) (a : ι → Fin n) :=
  ∑ w : GeoWord ι n with geoExponents w = a, geoWordValue b p w

omit [DecidableEq ι] in
theorem geo_word_expansion (x : E) (m : ℕ) :
    p m (fun _ => x) = ∑ u : Fin m → ι,
      (∏ j, b.repr x (u j)) • p m (fun j => b (u j)) := by
  have he := (p m).map_sum (α := fun _ => ι) (fun _ i => b.repr x i • b i)
  simp only [b.sum_repr] at he
  exact he.trans (Finset.sum_congr rfl fun u _ =>
    (p m).map_smul_univ (fun j => b.repr x (u j)) (fun j => b (u j)))

theorem geo_jet_expansion (x : E) (n : ℕ) :
    p.partialSum n x = ∑ a : ι → Fin n, (∏ i, (b.repr x i)^(a i).val) •
      geoJetBlock b p n a := by
  let f := fun w : GeoWord ι n =>
    (∏ j, b.repr x (w.2 j)) • geoWordValue b p w
  have h : p.partialSum n x = ∑ w, f w := by
    rw [FormalMultilinearSeries.partialSum,
      ← Fin.sum_univ_eq_sum_range (fun m => p m (fun _ => x)),Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun m _ => geo_word_expansion b p x m
  rw [h,← Finset.sum_fiberwise Finset.univ geoExponents f]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [geoJetBlock,Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.mp hw).2,geo_word_weight]

theorem geo_jet_mem (x : E) (n : ℕ) :
    p.partialSum n x ∈ Submodule.span 𝕜 (range (geoJetBlock b p n)) := by
  rw [geo_jet_expansion b]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self a))

end
end Bogomolov