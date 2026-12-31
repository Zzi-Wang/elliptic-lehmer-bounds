import Bogomolov.GeoTanSegreLaw
import Bogomolov.MetricRigidity

/-! A dominant first projection forces dimension at least that of the
base. An infinite closed fibre meets every coordinate hyperplane.
These two observations suffice to bound the kernel of the projection. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I F A : Type*} [Field F] [AddCommGroup A] [Fintype I] {P : A → I → F}
    (D : PolarizedModel P)

include D in
theorem geo_chart_finite [IsAlgClosed F] {Y : Set A}
    (hY : @IsClosed _ (zariski P) Y) {i : I} (hi : ∀ y ∈ Y, P y i ≠ 0) : Y.Finite := by
  let r := fun j (y : Y) => P y.val j / P y.val i
  have hr (j : I) : (range (r j)).Finite := by
    apply projective_ratio_finite (fun y : Y => D.nonzero y.val) (closed_locus D.closed hY)
      (f := fun _ : Unit => X j) (g := fun _ : Unit => X i)
      (fun _ => isHomogeneous_X F _) (fun _ => isHomogeneous_X F _)
    · intro y
      exact Function.ne_iff.mpr ⟨(),by rw [eval_X]; exact hi _ y.prop⟩
    · intro y _
      simp only [eval_X,r,div_mul_cancel₀ _ (hi _ y.prop)]
  have hfin := (Set.Finite.pi' hr).to_subtype
  let p : Y → {v : I → F | ∀ j, v j ∈ range (r j)} :=
    fun y => ⟨fun j => r j y,fun j => mem_range_self _⟩
  apply finite_coe_iff.mp
  refine Finite.of_injective p ?_
  intro x y he
  have hx := hi _ x.prop
  have hy := hi _ y.prop
  refine Subtype.ext (D.separates _ _ (P x.val i / P y.val i) (div_ne_zero hx hy) ?_)
  funext j
  have he' : P x.val j / P x.val i = P y.val j / P y.val i :=
    congrFun (congrArg Subtype.val he) j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hy]
  exact ((div_eq_div_iff hx hy).mp he').trans (mul_comm _ _)

variable {Y : Set (A × A)}

include D in
theorem geo_dense_projection_chart (h : ∀ x, ∃ y, (x,y) ∈ Y) :
    ∃ i : I, @Dense _ (zariski P) {x | ∃ y, (x,y) ∈ Y ∧ P y i ≠ 0} := by
  classical
  let _ := zariski P
  let L (i) := closure {x | ∃ y, (x,y) ∈ Y ∧ P y i ≠ 0}
  obtain ⟨Z,hZ,hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp D.integral
    (Finset.univ.image L)
    (fun _ hz => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact isClosed_closure)
    (by
      intro x _
      obtain ⟨y,hy⟩ := h x
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.nonzero y)
      exact ⟨L i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,subset_closure ⟨y,hy,hi⟩⟩)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hZ
  exact ⟨i,fun x => hsub (mem_univ x)⟩

include D in
theorem geo_projection_dimension (h : ∀ x, ∃ y, (x,y) ∈ Y) :
    ambientDim P ≤ dimension (segreSquare P) Y := by
  let _ := zariski P
  obtain ⟨i,hi⟩ := geo_dense_projection_chart D h
  let T := {x | ∃ y, (x,y) ∈ Y ∧ P y i ≠ 0}
  have he : locusIdeal P univ = locusIdeal P T := by
    rw [← show closure T = univ from hi.closure_eq,geo_locus_closure]
  apply (hilbert_numerical (locus_homogeneous P univ)).dim_mono
    (hilbert_numerical (locus_homogeneous (segreSquare P) Y))
    (locus_hilbert_pos P D.nonzero univ_nonempty)
  intro n
  let L := LinearMap.funLeft F F (fun u : Fin n → I => fun j => (u j,i))
  let W := evaluationSpace (fun z : Y => segreSquare P z.val) n
  have hle : evaluationSpace (fun x : T => P x.val) n ≤ W.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hne⟩ := x.prop
    let z : Y := ⟨(x.val,y),hy⟩
    apply (Submodule.smul_mem_iff _ (pow_ne_zero n hne)).mp
    refine ⟨_,Submodule.subset_span (mem_range_self z),?_⟩
    funext u
    change (∏ j, P x.val (u j) * P y i) = (P y i)^n * ∏ j, P x.val (u j)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
  rw [he,hilbert_rank,hilbert_rank]
  exact_mod_cast (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le L W)

end
end Bogomolov