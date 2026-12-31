import Bogomolov.MetricFraction

/-! Rational coordinates for a projective endomorphism at the
generic point of its graph. Irreducibility turns the resulting
cross-multiplication identities into identities on the entire graph. -/

open Set Filter Module MvPolynomial
namespace Bogomolov
noncomputable section

theorem metricGeneric_filter {X : Type*} [TopologicalSpace X]
    (h : IsIrreducible (univ : Set X)) :
    ∃ l : Ultrafilter X, ∀ U : Set X, IsOpen U → U.Nonempty → U ∈ (l : Filter X) := by
  let I := {U : Set X // IsOpen U ∧ U.Nonempty}
  let S : I → Set X := Subtype.val
  have : Nonempty I := ⟨⟨univ,isOpen_univ,h.1⟩⟩
  have hd : Directed (· ⊇ ·) S := by
    intro U V
    obtain ⟨x,_,hx⟩ := h.2 U V U.prop.1 V.prop.1 (by simpa using U.prop.2)
      (by simpa using V.prop.2)
    exact ⟨⟨U.val ∩ V.val,U.prop.1.inter V.prop.1,x,hx⟩,inter_subset_left,inter_subset_right⟩
  let t := ⨅ i, Filter.principal (S i)
  have hb := hasBasis_iInf_principal hd
  have : t.NeBot := hb.neBot_iff.mpr fun {i} _ => i.prop.2
  exact ⟨Ultrafilter.of t,fun U ho hn => Ultrafilter.of_le t
    (hb.mem_iff.mpr ⟨⟨U,ho,hn⟩,trivial,subset_rfl⟩)⟩

variable {I A F : Type*} [Field F] [AddCommGroup A]
    {P : A → I → F} (H : KummerPresentation P) (u : GeoAlgebraicEnd P)

theorem GeoAlgebraicEnd.diagonal_irreducible :
    @IsIrreducible A (zariski (diagonalSeries P (P ∘ u.toAddMonoidHom))) univ := by
  let R := diagonalSeries P (P ∘ u.toAddMonoidHom)
  let f : u.toAddMonoidHom.graph → A := fun x => x.val.1
  let _ := zariski R
  let _ := zariski (metricEndGraph u)
  have hf : Continuous f := by
    refine geo_reparam_continuous (P := metricEndGraph u) (Q := R) fun x =>
      ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    change boxCoords (P x.val.1) (P (u.toAddMonoidHom x.val.1)) = _
    rw [AddMonoidHom.mem_graph.mp x.prop]
    rfl
  have hs : Function.Surjective f := fun a =>
    ⟨⟨(a,u.toAddMonoidHom a),AddMonoidHom.mem_graph.mpr rfl⟩,rfl⟩
  have h := (geo_restrict_irreducible u.integral).image f hf.continuousOn
  rwa [image_univ,hs.range_eq] at h

variable [Fintype I] (l : Ultrafilter A)

def metricEndInput (P : A → I → F) (l : Ultrafilter A) (i : I) : GeoGerm l F :=
  Germ.ofFun fun a => P a i

include H in
theorem metricEndInput_solution :
    MetricEndSolution u (geoConst (l : Filter A)) (metricEndInput P l)
      (metricEndInput (P ∘ u.toAddMonoidHom) l) := by
  have hx : metricEndInput P l ≠ 0 :=
    geoPoint_ne H (Germ.ofFun (l := (l : Filter A)) id)
  have hy : metricEndInput (P ∘ u.toAddMonoidHom) l ≠ 0 :=
    geoPoint_ne H (Germ.ofFun (l := (l : Filter A)) u.toAddMonoidHom)
  refine ⟨⟨hx,fun p hp => ?_⟩,⟨hy,fun p hp => ?_⟩,⟨boxCoords_ne hx hy,fun p hp => ?_⟩⟩
  · exact (geo_germ_eval P p).trans ((geo_germ_zero _).mpr (Eventually.of_forall hp.2))
  · exact (geo_germ_eval (P ∘ u.toAddMonoidHom) p).trans
      ((geo_germ_zero _).mpr (Eventually.of_forall fun a => hp.2 _))
  · exact (geo_germ_eval (diagonalSeries P (P ∘ u.toAddMonoidHom)) p).trans
      ((geo_germ_zero _).mpr (Eventually.of_forall fun a =>
        hp.2 ⟨(a,u.toAddMonoidHom a),AddMonoidHom.mem_graph.mpr rfl⟩))

variable [CharZero F] [IsAlgClosed F]

include H in
theorem metricEndInput_fraction :
    let φ := Germ.coeRingHom (R := F) (l : Filter A)
    let y := metricEndInput (P ∘ u.toAddMonoidHom) l
    ∃ c : GeoGerm l F, c ≠ 0 ∧ ∀ i, MetricFraction (linearSeries P) φ (c * y i) := by
  intro φ y
  let x := metricEndInput P l
  have h := metricEndInput_solution H u l
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.1.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.2.1.1
  change x i ≠ 0 at hi
  change y j ≠ 0 at hj
  let σ : F →+* GeoGerm l F := geoConst (l : Filter A)
  let _ := σ.toAlgebra
  let X := (x i)⁻¹ • x
  let Y := (y j)⁻¹ • y
  have he : MetricEndSolution u (algebraMap F (GeoGerm l F)) X Y :=
    h.scale (inv_ne_zero hi) (inv_ne_zero hj)
  have hX (k) : MetricFraction (linearSeries P) φ (X k) := by
    refine ⟨1,fun a => P a k,fun a => P a i,?_,?_,hi,?_⟩
    · rw [pow_one]; exact coordinate_section _ _
    · rw [pow_one]; exact coordinate_section _ _
    · change x k = ((x i)⁻¹ * x k) * x i
      rw [mul_comm (x i)⁻¹,mul_assoc,inv_mul_cancel₀ hi,mul_one]
  exact ⟨(y j)⁻¹,inv_ne_zero hj,fun k =>
    metricFraction_adjoin (F := F) (fun _ => rfl) hX (he.rational H (j := j)
      (inv_mul_cancel₀ hj) k)⟩

include H in
theorem metricEndInput_numerators :
    let φ := Germ.coeRingHom (R := F) (l : Filter A)
    let y := metricEndInput (P ∘ u.toAddMonoidHom) l
    ∃ (d : ℕ) (f : I → A → F) (c : GeoGerm l F), c ≠ 0 ∧
      ∀ i, f i ∈ (linearSeries P)^d ∧ φ (f i) = c * y i := by
  intro φ y
  obtain ⟨c,hc,h⟩ := metricEndInput_fraction H u l
  obtain ⟨d,b,_,hb,he⟩ := metricFraction_common h Finset.univ
  choose f hf hf' using fun i => he i (Finset.mem_univ i)
  exact ⟨d,f,c*φ b,mul_ne_zero hc hb,fun i =>
    ⟨hf i,(hf' i).trans (mul_right_comm _ _ _)⟩⟩

end
end Bogomolov
