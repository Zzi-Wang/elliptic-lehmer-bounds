import Bogomolov.ArithSliceGrass
import Bogomolov.ArithBiCutKernel
import Bogomolov.ArithComplement
import Bogomolov.ArithFiniteMap

/-! Divisibility of high sections along a saturated cut and clearing
denominators for any auxiliary regular projective presentation. -/
namespace Bogomolov
open Filter Module Set MvPolynomial
noncomputable section

variable {Y X I J F : Type*} [Field F] [Fintype J] {Q : Y → J → F}
    {s : Y → F} {u : X → Y} {d : ℕ}

theorem power_hilbert_kernel (hi : @IsIrreducible Y (zariski Q) univ)
    (hs : s ∈ (linearSeries Q)^d) (hn : s ≠ 0) (ht : s ∘ u = 0) {n : ℕ}
    (he : powerRank Q (n+d) = powerRank Q n + powerRank (Q ∘ u) (n+d)) :
    ∀ z ∈ (linearSeries Q)^(n+d), z ∘ u = 0 → ∃ a ∈ (linearSeries Q)^n, z = a*s := by
  let g := (arith_pull (F := F) u).toLinearMap
  let W := (linearSeries Q)^(n+d)
  let V := (linearSeries Q)^n
  let f := (LinearMap.mulRight F s).comp V.subtype
  have h₁ : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply Subtype.ext
    by_contra h
    exact linearSeries_multiplicative hi _ _ _ z.prop _ hs h hn hz
  have hf : LinearMap.range f ≤ W ⊓ LinearMap.ker g := by
    rintro _ ⟨z,rfl⟩
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · unfold W
      rw [pow_add]
      exact Submodule.mul_mem_mul z.prop hs
    · change (z.val ∘ u) * (s ∘ u) = 0
      rw [ht,mul_zero]
  have hW : Module.Finite F W := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (linearSeries_finite Q)).pow _)
  have h₂ := arith_map_rank g W
  have h₃ : W.map g = (linearSeries (Q ∘ u))^(n+d) := by rw [series_pull,Submodule.map_pow]
  rw [h₃] at h₂
  simp only [powerRank_series] at he
  have h₄ : Module.Finite F ↥(W ⊓ LinearMap.ker g : Submodule F (Y → F)) :=
    Submodule.finiteDimensional_of_le (show W ⊓ LinearMap.ker g ≤ W from inf_le_left)
  have h₅ : LinearMap.range f = W ⊓ LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_eq hf
    rw [LinearMap.finrank_range_of_inj h₁]
    change finrank F W = finrank F V + _ at he
    omega
  intro z hz ht'
  have hm : z ∈ LinearMap.range f := h₅.symm ▸ (show z ∈ W ⊓ LinearMap.ker g from
    ⟨hz,LinearMap.mem_ker.mpr ht'⟩)
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,a.prop,ha.symm⟩

variable {S T : Set Y} {f : MvPolynomial J F}

def cutInclusion (ht : T ⊆ S) (x : T) : S := ⟨x.val,ht x.prop⟩

theorem graded_cut_division (hi : @IsIrreducible Y (zariski Q) S)
    (ht : T ⊆ S) (hf : f.IsHomogeneous d)
    {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T)) :
    ∀ᶠ n in atTop, ∀ z ∈ (linearSeries (arith_slice Q S))^(n+d),
      z ∘ cutInclusion ht = 0 → ∃ a ∈ (linearSeries (arith_slice Q S))^n,
        z = a*(fun y : S => eval (Q y) f) := by
  have h₀ : f ∈ locusIdeal Q T := hs.1 ((le_sup_right :
    Ideal.span {f} ≤ locusIdeal Q S ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _)))
  have h₁ : (fun y : S => eval (Q y) f) ∈ (linearSeries (arith_slice Q S))^d :=
    series_of_homogeneous hf
  have h₂ : (fun y : S => eval (Q y) f) ≠ 0 := Function.ne_iff.mpr ⟨⟨x,hx⟩,he⟩
  have h₃ : (fun y : S => eval (Q y) f) ∘ cutInclusion ht = 0 :=
    funext fun y => locus_eval Q h₀ y.prop
  filter_upwards [arith_cut_hilbert hi hf hx he hs] with n hn
  apply power_hilbert_kernel (arith_restrict_integral hi) h₁ h₂ h₃
  simp only [hilbert_rank] at hn
  exact_mod_cast hn

variable {P : Y → I → F} {e : ℕ}

omit [Fintype J] in
theorem biSeries_clear (U : Submodule F (Y → F))
    (hl : linearSeries P * U ≤ (linearSeries Q)^e)
    (hs : SeriesSaturated (linearSeries Q) (linearSeries P * U) e)
    (h : ∀ᶠ n in atTop, ∀ z ∈ (linearSeries Q)^(n+d), z ∘ u = 0 →
      ∃ a ∈ (linearSeries Q)^n, z = a*s) (k : Grid)
    {z : Y → F} (hz : z ∈ biSeries P Q k) (ht : z ∘ u = 0) :
    ∃ g n : Grid, g+k = n+(0,d) ∧ ∀ b ∈ biSeries P Q g, ∃ a ∈ biSeries P Q n, b*z = a*s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨M,hM⟩ := hs.power
  let l := M+N
  let j := l+k.2+e*k.1
  refine ⟨(0,l+d+e*k.1),(k.1,j),Prod.ext (by simp) (by simp [j];omega),?_⟩
  have he : biSeries P Q (0,l+d+e*k.1) =
      (linearSeries P)^k.1 * (U^k.1*(linearSeries Q)^(l+d)) := by
    rw [biSeries,pow_zero,one_mul,hM _ (by unfold l;omega),mul_pow]
    ac_rfl
  rw [he]
  intro b hb
  have aux {a b : Y → F}
      (ha : ∃ c ∈ biSeries P Q (k.1,j), a*z = c*s)
      (hb : ∃ c ∈ biSeries P Q (k.1,j), b*z = c*s) :
      ∃ c ∈ biSeries P Q (k.1,j), (a+b)*z = c*s := by
    obtain ⟨c,hc,he⟩ := ha
    obtain ⟨c',hc',he'⟩ := hb
    exact ⟨c+c',Submodule.add_mem _ hc hc',by rw [add_mul,he,he',add_mul]⟩
  refine Submodule.mul_induction_on (C := fun b => ∃ c ∈ biSeries P Q (k.1,j), b*z = c*s)
    hb ?_ (fun _ _ => aux)
  intro p hp c hc
  refine Submodule.mul_induction_on (C := fun c => ∃ a ∈ biSeries P Q (k.1,j),
    p*c*z = a*s) hc ?_ (fun _ _ => by rw [mul_add];exact aux)
  intro v hv q hq
  have h₁ : v*z ∈ (linearSeries Q)^(e*k.1+k.2) := by
    rw [pow_add,pow_mul]
    have h' := Submodule.mul_mem_mul hv hz
    rw [biSeries,← mul_assoc,mul_comm (U^k.1),← mul_pow] at h'
    exact Submodule.mul_le.mpr (fun _ hx _ hy => Submodule.mul_mem_mul
      (pow_le_pow_left hl k.1 hx) hy) h'
  have h₂ : q*(v*z) ∈ (linearSeries Q)^(j+d) := by
    rw [show j+d = l+d+(e*k.1+k.2) by unfold j;omega,pow_add]
    exact Submodule.mul_mem_mul hq h₁
  have h₃ : (q*(v*z)) ∘ u = 0 := by
    change (q ∘ u)*((v ∘ u)*(z ∘ u)) = 0
    rw [ht,mul_zero,mul_zero]
  obtain ⟨a,ha,he'⟩ := hN j (by unfold j l;omega) _ h₂ h₃
  refine ⟨p*a,Submodule.mul_mem_mul hp ha,?_⟩
  rw [mul_assoc p a,← he']
  ac_rfl

end
end Bogomolov
