import Bogomolov.ArithGridTransform
import Bogomolov.ArithDegreeReduction

/-! Perturbation of the first projective series by the second one.
The perturbed mixed coefficients satisfy the same logarithmic
concavity inequality. -/
namespace Bogomolov
open Module Finset
noncomputable section

def gridMixed (H : Grid → ℤ) (r i : ℕ) := mixedLead H i (r-i)

def mixedPerturb (d : ℕ → ℤ) (a i : ℕ) :=
  ∑ k ∈ range (i+1), (i.choose k:ℤ) * (a:ℤ)^k * d k

theorem GridOrder.perturb {H : Grid → ℤ} {r : ℕ} (h : GridOrder H (r+1))
    {a : ℕ} (ha : 0 < a) {i : ℕ} (hi : i ≤ r) :
    gridMixed (H ∘ gridTransform (a,1)) r i = mixedPerturb (gridMixed H r) a i := by
  have h' : GridOrder H (i+(r-i)+1) := by rwa [Nat.add_sub_of_le hi]
  rw [gridMixed,h'.transform_lead (d := (a,1)) ha,mixedPerturb]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [gridMixed,show i-k+(r-i) = r-k by omega]
  simp only [Nat.cast_one,one_pow,mul_one]

theorem adjacentDegree.gridMixed {H : Grid → ℤ} {r i : ℕ} (hi : i+2 ≤ r)
    (h : adjacentDegree H i (r-(i+2))) :
    gridMixed H r i * gridMixed H r (i+2) ≤ (gridMixed H r (i+1))^2 := by
  unfold adjacentDegree at h
  rw [show r-(i+2)+2 = r-i by omega,show r-(i+2)+1 = r-(i+1) by omega,mul_comm] at h
  exact h

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {U V : Submodule K L}

theorem biSpaceRank_transform (U V : Submodule K L) (a : ℕ) :
    biSpaceRank (U^a*V) V = biSpaceRank U V ∘ gridTransform (a,1) := by
  funext k
  unfold biSpaceRank
  rw [Function.comp_apply]
  apply congrArg (fun W : Submodule K L => (finrank K W:ℤ))
  simp only [biSpace,gridTransform,mul_pow,← pow_mul,one_mul,pow_add,mul_assoc]

theorem mixedPerturb_logConcave [Infinite K] (hu : U.FG) (hv : V.FG)
    {r : ℕ} (hr : GridOrder (biSpaceRank U V) (r+1)) {a : ℕ} (ha : 0 < a)
    {i : ℕ} (hi : i+2 ≤ r) :
    let d := mixedPerturb (gridMixed (biSpaceRank U V) r) a
    d i * d (i+2) ≤ (d (i+1))^2 := by
  dsimp only
  rw [← hr.perturb ha (show i ≤ r by omega),← hr.perturb ha hi,
    ← hr.perturb ha (show i+1 ≤ r by omega),← biSpaceRank_transform]
  have h' := hr.transform (d := (a,1)) ha
  rw [← biSpaceRank_transform,show r+1 = i+(r-(i+2))+3 by omega] at h'
  exact adjacentDegree.gridMixed hi (biSpace_index ((hu.pow _).mul hv) hv i _ h')

end
end Bogomolov
