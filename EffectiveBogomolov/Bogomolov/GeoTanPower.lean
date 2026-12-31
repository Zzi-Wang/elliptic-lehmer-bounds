import Bogomolov.GeoTanRegular

/-! Dominance of multiplication by an integer in characteristic zero.
A proper image would have smaller tangent dimension at a regular point,
whereas its differential is multiplication by that integer. -/
namespace Bogomolov
open Filter Set Module MvPolynomial
noncomputable section
variable {I A F Y : Type*} [Field F] [AddCommGroup A] {P : A → I → F}

omit [AddCommGroup A] in
theorem geoMap_continuous {f : A → A}
    (hl : ∀ x : A, ∃ m : GeoMap P f, m.Live x) :
    @Continuous _ _ (zariski P) (zariski P) f := by
  apply continuous_def.mpr
  intro U hU x hx
  obtain ⟨d,g,hg,hx',he⟩ := hU (f x) hx
  obtain ⟨m,c,hc,hm⟩ := hl x
  refine ⟨_,aeval m.pol g,hg.aeval m.pol m.hom,?_,fun y hy => he (f y) ?_⟩
  · rw [eval_substitute,hm,hg.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hx'
  · obtain ⟨a,ha⟩ := m.represents y
    rw [eval_substitute,ha,hg.eval_smul] at hy
    exact right_ne_zero_of_mul hy

include P in
theorem geo_power_continuous (H : KummerPresentation P) (n : ℕ) :
    @Continuous _ _ (zariski P) (zariski P) (fun x => n • x) := by
  apply geoMap_continuous
  intro x
  induction n with
  | zero =>
    rw [show (fun y : A => (0 : ℕ) • y) = fun _ => 0 from funext fun _ => zero_smul _ _]
    exact ⟨_,GeoMap.const_live _ 0 x⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    rw [show (fun y : A => (n+1) • y) = fun y => n • y + y from funext fun _ => succ_nsmul _ _]
    exact ⟨_,hm.add H (GeoMap.ident_live P x) (H.entry_ne (n • x - x))⟩

theorem JetSection.speed_power [Finite I] {l : Filter Y}
    (s : JetSection l F) (H : KummerPresentation P) (n : ℕ) (p : Y → A) :
    ∀ᶠ y in l, s.speed H (fun z => n • p z) y = n • s.speed H p y := by
  induction n with
  | zero => simp only [zero_smul]; exact s.speed_const H 0
  | succ n ih =>
    filter_upwards [ih,s.speed_add H (fun z => n • p z) p] with y hy he
    simp only [succ_nsmul]
    exact he.trans (congrArg (· + s.speed H p y) hy)

theorem geo_dense_open {B : Type*} [TopologicalSpace B] (hi : IsIrreducible (univ : Set B))
    {U : Set B} (ho : IsOpen U) (hu : U.Nonempty) : Dense U := by
  rw [dense_iff_inter_open]
  intro V hv hv'
  have h := hi.2 V U hv ho (by simpa using hv') (by simpa using hu)
  simpa using h

variable [Fintype I] [CharZero F] [IsAlgClosed F] (D : PolarizedModel P)

include D in
theorem geo_power_dense {n : ℕ} (hn : 0 < n) :
    @Dense _ (zariski P) (range (fun x : A => n • x)) := by
  let _ := zariski P
  let H := D.toKummerPresentation
  let f := fun x : A => n • x
  let Z := closure (range f)
  have hc : Continuous f := geo_power_continuous H n
  have hi : IsIrreducible Z := by
    have h := D.integral.image f hc.continuousOn
    rw [image_univ] at h
    exact h.closure
  by_contra hd
  have hz : IntegralProper P Z := ⟨isClosed_closure,hi,mt dense_iff_closure_eq.mpr hd⟩
  let U := (closure (Z \ geoRegular P Z))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  let T := f ⁻¹' U
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hi.1
    have hcl := geoRegularOpen_dense D.closed D.nonzero hi hz.closed hx
    obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hcl univ isOpen_univ (mem_univ _)
    obtain ⟨_,hu,z,rfl⟩ := mem_closure_iff.mp hy.1 U hU hy.2
    exact ⟨z,hu⟩
  have hden : Dense (range (Subtype.val : T → A)) := by
    rw [Subtype.range_coe]
    exact geo_dense_open D.integral (hU.preimage hc) hT
  have hreg (x : T) : f x ∈ geoRegular P Z :=
    geoRegularOpen_subset _ _ ⟨subset_closure (mem_range_self _),x.prop⟩
  have hbad (x : T) : ∃ v, ConeJet P univ 0 v ∧
      normJet (H.entry 0) v ∉ geoTangent H Z (f x) := by
    by_contra! hh
    have hle : geoLie H ≤ geoTangent H Z (f x) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := (geoLie_iff H).mp hu
      exact hh v hv
    have hl := Submodule.finrank_mono hle
    rw [geoTangent_regular H (hreg x),geoLie_rank D] at hl
    exact (D.dim_lt hz).not_ge hl
  choose v hv hnot using hbad
  obtain ⟨l,s,hs⟩ := geo_velocity_lift H D.integral hden hv
  let p := fun y : T × F => y.1.val
  obtain ⟨y,hy,hsp,hj⟩ := (hs.and ((s.speed_power H n p).and
    (s.jet P (S := Z) (fun y => n • p y) (fun _ => subset_closure (mem_range_self _))))).exists
  apply hnot y.1
  rw [← hy]
  have hm : n • s.speed H p y ∈ geoTangent H Z (f y.1) := by
    rw [← hsp]
    exact (geoTangent_iff H (hreg y.1).1).mpr ⟨_,hj,rfl⟩
  rw [← Nat.cast_smul_eq_nsmul F] at hm
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn.ne')).mp hm

end
end Bogomolov
