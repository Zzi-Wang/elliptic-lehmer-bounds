import Bogomolov.ArithSparsePower
import Mathlib.Analysis.SpecificLimits.Basic

/-! At a fixed nonnegative array of coordinate lengths, one diagonal
term eventually dominates every other term. The witness depends only
on the lengths and works uniformly in all phases. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

theorem arith_power_eventual {u v B : ℝ} (hu : 0 ≤ u) (hv : u < v) (hB : 0 < B) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * u^(n^2+1) ≤ B * v^(n^2+1) := by
  have hv' : 0 < v := hu.trans_lt hv
  have ht : Tendsto (fun n : ℕ => n^2+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ n^2+1 by nlinarith) tendsto_id
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hu hv'.le) (div_lt_one hv' |>.mpr hv)).comp ht).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hB)] with n hn
  change A * (u/v)^(n^2+1) < B at hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hv' _)] at hn
  exact hn.le

variable {I : Type*} [Fintype I]

def arithPowerTerm (w : I → ℝ) (n : ℕ) (t : ArithPowerIndex I) :=
  (arithPowerWeight I t:ℝ) * (w (geoPolarIndex I t).1 * w (geoPolarIndex I t).2^(n^2))

def ArithPowerGood (w : I → ℝ) (n : ℕ) : Prop :=
  ∃ t : ArithPowerIndex I, (geoPolarIndex I t).1 = (geoPolarIndex I t).2 ∧
    (∀ i, w i ≤ w (geoPolarIndex I t).2) ∧
    ∀ u, u ≠ t → arithPowerTerm w n u ≤
      (arithPowerBase I:ℝ)^t.val * w (geoPolarIndex I t).2^(n^2+1)

theorem arithPowerBase_one_le (I : Type*) [Fintype I] : 1 ≤ (arithPowerBase I:ℝ) :=
  Nat.one_le_cast.mpr (Nat.succ_pos _)

theorem arithPowerTerm_le {w : I → ℝ} {M : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ M)
    (n : ℕ) (t : ArithPowerIndex I) : arithPowerTerm w n t ≤
      (arithPowerWeight I t:ℝ) * M^(n^2+1) := by
  rw [arithPowerTerm,pow_succ' M (n^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hm _)
    (pow_le_pow_left₀ (hw _) (hm _) _) (pow_nonneg (hw _) _) ((hw (geoPolarIndex I t).1).trans (hm _)))
    (Nat.cast_nonneg _)

theorem arithPowerTerm_diag {t : ArithPowerIndex I}
    (hd : (geoPolarIndex I t).1 = (geoPolarIndex I t).2) (w : I → ℝ) (n : ℕ) :
    arithPowerTerm w n t =
      (arithPowerBase I:ℝ)^(t.val+1) * w (geoPolarIndex I t).2^(n^2+1) := by
  rw [arithPowerTerm,pow_succ' _ (n^2),hd,arithPowerWeight,ite_eq_left hd,Nat.cast_pow]

theorem arithPower_select [Nonempty I] (w : I → ℝ) :
    ∃ t : ArithPowerIndex I, (geoPolarIndex I t).1 = (geoPolarIndex I t).2 ∧
      (∀ i, w i ≤ w (geoPolarIndex I t).2) ∧
      ∀ u : ArithPowerIndex I, (geoPolarIndex I u).1 = (geoPolarIndex I u).2 →
        w (geoPolarIndex I u).2 = w (geoPolarIndex I t).2 → u ≤ t := by
  obtain ⟨i,hi⟩ := Finite.exists_max w
  let T := {t : ArithPowerIndex I | (geoPolarIndex I t).1 = (geoPolarIndex I t).2 ∧
    w (geoPolarIndex I t).2 = w i}
  have _ : Nonempty T := ⟨(geoPolarIndex I).symm (i,i),by simp [T]⟩
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t : T => t.val)
  exact ⟨t.val,t.prop.1,fun j => (hi j).trans_eq t.prop.2.symm,fun u h h' =>
    ht ⟨u,h,h'.trans t.prop.2⟩⟩

theorem arithPower_eventually_good [Nonempty I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ᶠ n in atTop, ArithPowerGood w n := by
  obtain ⟨t,hd,hm,hmax⟩ := arithPower_select w
  have hB := arithPowerBase_one_le I
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ u, u ≠ t → arithPowerTerm w n u ≤
      (arithPowerBase I:ℝ)^t.val * w (geoPolarIndex I t).2^(n^2+1) from
    h.mono fun _ hn => ⟨t,hd,hm,hn⟩
  apply eventually_all.mpr
  intro u
  by_cases h : u = t
  · exact Eventually.of_forall fun _ he => (he h).elim
  by_cases he : (geoPolarIndex I u).1 = (geoPolarIndex I u).2
  · rcases (hm (geoPolarIndex I u).2).eq_or_lt with hu|hu
    · have ht : u.val + 1 ≤ t.val := lt_of_le_of_ne (hmax u he hu) h
      exact Eventually.of_forall fun n _ => by
        rw [arithPowerTerm_diag he,hu]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB ht) (pow_nonneg (hw _) _)
    · have h₀ := pow_pos (zero_lt_one.trans_le hB) t.val
      filter_upwards [arith_power_eventual (hw _) hu h₀ ((arithPowerBase I:ℝ)^(u.val+1))]
        with n hn _
      rwa [arithPowerTerm_diag he]
  · exact Eventually.of_forall fun n _ => (arithPowerTerm_le hw hm n u).trans
      (mul_le_mul_of_nonneg_right (by
        rw [arithPowerWeight,ite_eq_right he,Nat.cast_one]
        exact one_le_pow₀ hB) (pow_nonneg (hw _) _))

end
end Bogomolov
