import Bogomolov.MetricJointRegular
import Bogomolov.ProductLevi

/-! The differential of a signed tensor family, computed in the
product coordinates of the unperturbed polarization. -/

open Set Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Z" => WithLp 2 (E × E)

def metricPairLin (b : Bool) : Z →ₗ[ℝ] E :=
  (if b then LinearMap.fst ℝ E E else LinearMap.snd ℝ E E).comp
    (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap

def metricSignLin (σ : Bool) : Z →ₗ[ℝ] E :=
  if σ then metricPairLin true + metricPairLin false
  else metricPairLin true - metricPairLin false

def metricSlotLin (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ) :
    MetricSlotIndex a d r → Z →ₗ[ℝ] E :=
  Sum.elim (fun _ => U.comp (metricSignLin σ))
    (Sum.elim (fun i => U.comp (metricPairLin i.2)) (fun j => metricPairLin j.2))

def metricJointLin (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ)
    (i : MetricJointIndex a d r) : Z →ₗ[ℝ] E :=
  if i.2 then (2^k:ℕ) • metricSlotLin U σ a d r i.1 else metricSlotLin U σ a d r i.1

def metricNodeLin (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (N i : ℕ) :=
  metricJointLin k U σ (metricNodeA W i) (metricNodeD W N i) (metricNodeR W N i)

theorem metricSlotLin_apply (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ)
    (i : MetricSlotIndex a d r) (z : Z) :
    metricSlotLin U σ a d r i z =
      metricSlotMap U.toAddMonoidHom σ a d r i z.ofLp := by
  rcases i with i | ⟨i,b⟩ | ⟨i,b⟩
  · cases σ <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl

theorem metricNodeLin_apply (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (N i : ℕ) (j : MetricNodeIndex W N i) (z : Z) :
    metricNodeLin k U σ W N i j z =
      metricNodeMap k U.toAddMonoidHom σ W N i j z.ofLp := by
  rcases j with ⟨j,_|_⟩
  · exact metricSlotLin_apply U σ _ _ _ j z
  · exact congrArg ((2^k:ℕ) • ·) (metricSlotLin_apply U σ _ _ _ j z)

theorem metricNodeLin_uniform {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {u : A →+ A} {U : Module.End ℝ E}
    (hU : ∀ z, geoUniform H e (U z) = u (geoUniform H e z))
    (k : ℕ) (σ : Bool) (W : SquareWeights) (N i : ℕ) (j : MetricNodeIndex W N i) (z : Z) :
    geoUniform H e (metricNodeLin k U σ W N i j z) =
      metricNodeMap k u σ W N i j (geoUniform H.squareModel (squareAxes H e) z) := by
  rw [metricNodeLin_apply,squareUniform]
  exact (metricNodeMap_natural (geoUniform H e) (u := U.toAddMonoidHom)
    (v := u) (fun x => (hU x).symm) σ W N i k j z.ofLp).symm

def metricSignEnergy (U : Module.End ℝ E) (σ : Bool) (z : Z) := ‖U (metricSignLin σ z)‖^2

def metricSplitEnergy (U : Module.End ℝ E) (z : Z) := ‖U z.ofLp.1‖^2 + ‖U z.ofLp.2‖^2

def metricNodeEnergy (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (N i : ℕ) (z : Z) :=
  metricNodeA W i * metricSignEnergy U σ z + metricNodeD W N i * metricSplitEnergy U z +
    metricNodeR W N i * ‖z‖^2

def metricLineEnergy (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (z : Z) :=
  W.a * (metricSignEnergy U σ z - metricSplitEnergy U z) + ((W.p:ℝ) - W.q) * ‖z‖^2

theorem metricJointLin_orbit (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ)
    (i : MetricSlotIndex a d r) (z : Z) :
    (∑ b : Bool, ‖metricJointLin k U σ a d r (i,b) z‖^2) =
      graphScale k * ‖metricSlotLin U σ a d r i z‖^2 := by
  rw [Fintype.sum_bool]
  change ‖(2^k:ℕ) • metricSlotLin U σ a d r i z‖^2 + ‖metricSlotLin U σ a d r i z‖^2 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast,mul_pow,graphScale]
  push_cast
  rw [← pow_mul,mul_comm k, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem metricProduct_norm (z : Z) :
    ‖z.ofLp.1‖^2 + ‖z.ofLp.2‖^2 = ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]

theorem metricSlotLin_energy (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ) (z : Z) :
    (∑ i, ‖metricSlotLin U σ a d r i z‖^2) =
      a * metricSignEnergy U σ z + d * metricSplitEnergy U z + r * ‖z‖^2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [metricSlotLin,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fintype.sum_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← metricProduct_norm z,add_assoc]
  rfl

theorem metricNodeLin_energy (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (N i : ℕ) (z : Z) :
    (∑ j, ‖metricNodeLin k U σ W N i j z‖^2) = graphScale k * metricNodeEnergy U σ W N i z := by
  unfold metricNodeLin
  rw [Fintype.sum_prod_type]
  simp_rw [metricJointLin_orbit]
  rw [← Finset.mul_sum,metricSlotLin_energy]
  rfl


theorem metricNodeEnergy_lower (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (N i : ℕ) (z : Z) :
    2 * (N:ℝ) * ‖z‖^2 ≤ metricNodeEnergy U σ W N i z := by
  have h : 2 * (N:ℝ) ≤ metricNodeR W N i := by exact_mod_cast metricNodeR_lower W N i
  unfold metricNodeEnergy metricSignEnergy metricSplitEnergy
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

theorem metricNodeEnergy_step (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    {N i : ℕ} (hi : i + 2 ≤ 2*N) (z : Z) :
    metricNodeEnergy U σ W N (i+2) z - metricNodeEnergy U σ W N i z =
      2 * metricLineEnergy U σ W z := by
  unfold metricNodeEnergy metricLineEnergy metricNodeA metricNodeD metricNodeR
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  push_cast [Nat.cast_sub hi,Nat.cast_sub (by omega : i ≤ 2*N)]
  ring

end
end Bogomolov
