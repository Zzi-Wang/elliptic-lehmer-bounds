import Bogomolov.GeoTanTransport

/-! Surjectivity on actual points of multiplication by any positive
integer. Two dense images, the powers and their translate, meet after
amalgamation over the common generic point. Specialization then gives
an intersection on the original field. -/
namespace Bogomolov
open Set Filter MvPolynomial
noncomputable section
variable {I A F Y : Type*} [Field F] [AddCommGroup A]
    {P : A → I → F} (D : PolarizedModel P)

include D in
theorem geo_generic_coordinates [Infinite F] {p : Y → A}
    (hd : @Dense _ (zariski P) (range p)) :
    ∃ (l : Ultrafilter (Y × F)) (x : GeoGerm l Y)
      (j : MvPolynomial I F →+* GeoGerm l F),
      j.ker = locusIdeal P univ ∧
      (∀ c : F, j (C c) = Germ.const c) ∧
      ∃ a : GeoGerm l F, a ≠ 0 ∧ (fun i => j (X i)) = a • geoPoint P (Germ.map p x) := by
  let q := fun y : Y × F => y.2 • P (p y.1)
  obtain ⟨l,hl⟩ := geo_generic_filter (Q := q) (locus_prime D.integral)
    (geo_cone_dense (fun x _ => hd x))
  let j := (Germ.coeRingHom (l : Filter (Y × F))).comp (pointEvaluation q)
  have hker : j.ker = locusIdeal P univ := by
    apply le_antisymm
    · intro f hf
      have hz : ∀ᶠ y in (l : Filter (Y × F)), eval (q y) f = 0 :=
        (geo_germ_zero (fun y => eval (q y) f)).mp hf
      by_contra h
      obtain ⟨y,hy,hy'⟩ := (hz.and (hl _ h)).exists
      exact hy' hy
    · intro f hf
      apply (geo_germ_zero (fun y => eval (q y) f)).mpr
      exact Eventually.of_forall fun y => geo_scaled_point (mem_univ (p y.1)) _ _ hf
  have hn : X (D.entry 0) ∉ locusIdeal P univ :=
    fun h => D.entry_ne 0 (by simpa using locus_eval P h (mem_univ 0))
  refine ⟨l,Germ.ofFun Prod.fst,j,hker,?_,Germ.ofFun Prod.snd,(geo_germ_nonzero _).mpr ?_,?_⟩
  · intro c
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval_C _)
  · filter_upwards [hl _ hn] with y hy
    simp only [eval_X,q,Pi.smul_apply,smul_eq_mul] at hy
    exact left_ne_zero_of_mul hy
  · funext i
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval_X _)

theorem geo_germ_power {l : Ultrafilter Y} (x : GeoGerm l A) (n : ℕ) :
    Germ.map (fun y => n • y) x = n • x := by
  induction x using Germ.inductionOn
  rfl

theorem geo_germ_translated_power {l : Ultrafilter Y} (x : GeoGerm l A) (n : ℕ) (a : A) :
    Germ.map (fun y => n • y + a) x = n • x + Germ.const a := by
  induction x using Germ.inductionOn
  rfl

theorem geo_germ_specialize {l : Ultrafilter Y} (x : GeoGerm l A) (n : ℕ) (a : A)
    (h : n • x = Germ.const a) : ∃ y : A, n • y = a := by
  induction x using Germ.inductionOn with
  | _ x =>
    have he : ∀ᶠ y in (l : Filter Y), n • x y = a := Germ.coe_eq.mp h
    obtain ⟨y,hy⟩ := he.exists
    exact ⟨_,hy⟩

include D in
theorem geo_power_surjective [Fintype I] [CharZero F] [IsAlgClosed F]
    {n : ℕ} (hn : 0 < n) : Function.Surjective (fun x : A => n • x) := by
  let _ := zariski P
  let H := D.toKummerPresentation
  intro a
  have hd : DenseRange (fun x : A => n • x) := geo_power_dense D hn
  have hs : Function.Surjective (fun x : A => x+a) := fun b => ⟨b-a,sub_add_cancel _ _⟩
  have hd' : DenseRange (fun x : A => n • x + a) :=
    hs.denseRange.comp hd (H.translate a)
  obtain ⟨l,x,j,hj,hc,c,hnc,he⟩ := geo_generic_coordinates D hd
  obtain ⟨m,y,k,hk,hc',b,hnb,he'⟩ := geo_generic_coordinates D hd'
  obtain ⟨B,l',α,β,hαβ,hα,hβ⟩ := geo_join_germs j k (hj.trans hk.symm)
    (fun t => ⟨C t,hc t,hc' t⟩)
  obtain ⟨u,hu⟩ := geo_transport_exists H hα x
  obtain ⟨v,hv⟩ := geo_transport_exists H hβ y
  obtain ⟨r,hr,hr'⟩ := hu.nsmul H hα n
  obtain ⟨s,hsv,hs'⟩ := (hv.nsmul H hβ n).add H hβ (GeoTransport.const P hβ a)
  rw [geo_germ_power] at he
  rw [geo_germ_translated_power] at he'
  have heq (i : I) : (α c*r) * geoPoint P (n • u) i =
      (β b*s) * geoPoint P (n • v + Germ.const a) i := by
    have h₁ : j (X i) = c * geoPoint P (n • x) i := congrFun he i
    have h₂ : k (X i) = b * geoPoint P (n • y + Germ.const a) i := congrFun he' i
    have h₃ : α (geoPoint P (n • x) i) = r * geoPoint P (n • u) i := congrFun hr' i
    have h₄ : β (geoPoint P (n • y + Germ.const a) i) =
        s * geoPoint P (n • v + Germ.const a) i := congrFun hs' i
    rw [mul_assoc,mul_assoc,← h₃,← h₄,← map_mul,← map_mul,← h₁,← h₂,hαβ]
  have hcn := mul_ne_zero ((map_ne_zero_iff α α.injective).mpr hnc) hr
  have hbn := mul_ne_zero ((map_ne_zero_iff β β.injective).mpr hnb) hsv
  have hsame : n • u = n • v + Germ.const a := by
    refine geoPoint_separates D _ _ _ (mul_ne_zero (inv_ne_zero hcn) hbn) ?_
    rw [mul_smul,← show (α c*r) • geoPoint P (n • u) =
      (β b*s) • geoPoint P (n • v + Germ.const a) from funext heq,inv_smul_smul₀ hcn]
  refine geo_germ_specialize (u-v) n a ?_
  rw [smul_sub,hsame,add_sub_cancel_left]

end
end Bogomolov
