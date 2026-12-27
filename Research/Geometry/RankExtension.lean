import Research.Geometry.RankKernel
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Subgroup

/-! Characters on a subgroup need not be given on the whole group of local
principal units. Extend the additive coordinates on their graph; clearing one
denominator then extends a positive power in the multiplicative case. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open PadicInt Multiplicative Filter Topology
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] {A : Type*} [CommGroup A]

private lemma span_clear {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [TopologicalSpace V] [ContinuousSMul ℚ_[p] V] [IsTopologicalAddGroup V]
    (H : AddSubgroup V) {x : V} (hx : x ∈ Submodule.span ℚ_[p] (H : Set V)) :
    ∃ a : ℤ_[p], a ≠ 0 ∧ (a : ℚ_[p]) • x ∈ H.topologicalClosure := by
  have hmul {z : V} (hz : z ∈ H.topologicalClosure) (a : ℤ_[p]) :
      (a : ℚ_[p]) • z ∈ H.topologicalClosure := by
    refine (denseRange_natCast (p := p)).induction_on a (H.isClosed_topologicalClosure.preimage
      (isOpenEmbedding_coe.continuous.smul (continuous_const (y := z)))) ?_
    intro n
    rw [coe_natCast,Nat.cast_smul_eq_nsmul]
    exact H.topologicalClosure.nsmul_mem hz n
  induction hx using Submodule.span_induction with
  | mem z hz => exact ⟨1,one_ne_zero,by rw [coe_one,one_smul]; exact subset_closure hz⟩
  | zero => exact ⟨1,one_ne_zero,by rw [smul_zero]; exact AddSubgroup.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha,hay⟩ := hy
    obtain ⟨b,hb,hbz⟩ := hz
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [coe_mul,smul_add,mul_smul,mul_smul,smul_comm (a : ℚ_[p]) (b : ℚ_[p]) y]
    exact H.topologicalClosure.add_mem (hmul hay b) (hmul hbz a)
  | smul c z _ hz =>
    obtain ⟨a,ha,haz⟩ := hz
    obtain ⟨b,d,hd,rfl⟩ := IsFractionRing.div_surjective ℤ_[p] c
    have hd' := nonZeroDivisors.ne_zero hd
    refine ⟨a*d,mul_ne_zero ha hd',?_⟩
    have he : (d : ℚ_[p]) ≠ 0 := fun h => hd' (PadicInt.ext h)
    change ((↑(a*d) : ℚ_[p])) • (((b : ℚ_[p]) / d) • z) ∈ _
    rw [coe_mul,← mul_smul,mul_assoc,mul_div_cancel₀ _ he,mul_comm,mul_smul]
    exact hmul haz b

/-- The linearization is taken in principal-unit coordinates, so no p-adic
logarithm or differentiability assertion is used. -/
def coordinate (hp : 2 < p) : U p →* Multiplicative ℚ_[p] :=
  (AddMonoidHom.toMultiplicative (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom).comp
    (principalEquiv hp).symm.toMulEquiv.toMonoidHom

lemma coordinate_injective (hp : 2 < p) : Function.Injective (coordinate hp) := by
  intro u v h
  exact (principalEquiv hp).symm.injective (toAdd.injective (PadicInt.ext (congrArg toAdd h)))

lemma continuous_coordinate (hp : 2 < p) : Continuous (coordinate hp) :=
  continuous_ofAdd.comp (isOpenEmbedding_coe.continuous.comp
    (continuous_toAdd.comp (principalEquiv hp).continuous_invFun))

private def coords (hp : 2 < p) (x : ι → U p) : ι → ℚ_[p] :=
  fun i => (coordinate hp (x i)).toAdd

omit [Finite ι] in
private lemma coords_continuous (hp : 2 < p) : Continuous (coords (ι := ι) hp) :=
  continuous_pi fun i => continuous_toAdd.comp ((continuous_coordinate hp).comp (continuous_apply i))

omit [Finite ι] in
private lemma tendsto_of_coords (hp : 2 < p) {x : ℕ → ι → U p}
    (h : Tendsto (coords hp ∘ x) atTop (𝓝 0)) : Tendsto x atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun n => ((principalEquiv hp).symm (x n i)).toAdd) atTop (𝓝 0) := by
    apply (isOpenEmbedding_coe (p := p)).isEmbedding.tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mp h i
  have he : Continuous (fun z : ℤ_[p] => principalEquiv hp (ofAdd z)) :=
    (principalEquiv hp).continuous_toFun.comp continuous_ofAdd
  simpa only [Function.comp_def,ofAdd_toAdd,ofAdd_zero,map_one,ContinuousMulEquiv.apply_symm_apply,
    Pi.one_apply] using (he.tendsto 0).comp ht

/-- Extension on an arbitrary subgroup presented by its points. Continuity
at the identity for the topology induced by `d` is enough. -/
theorem extend_add_character (hp : 2 < p) (d : A →* (ι → U p))
    (f : A →* Multiplicative ℚ_[p]) (hc : Tendsto f (comap d (𝓝 1)) (𝓝 1)) :
    ∃ g : (ι → U p) →* Multiplicative ℚ_[p], Continuous g ∧ ∀ x, g (d x) = f x := by
  let H : AddSubgroup ((ι → ℚ_[p]) × ℚ_[p]) := {
    carrier := Set.range fun a => (coords hp (d a), (f a).toAdd)
    zero_mem' := ⟨1, by ext <;> simp [coords]⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x*y, by ext <;> simp [coords]⟩
    neg_mem' := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x⁻¹, by ext <;> simp [coords]⟩ }
  have hz (z : (ι → ℚ_[p]) × ℚ_[p]) (h : z ∈ H.topologicalClosure) (he : z.1 = 0) : z.2 = 0 := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (show z ∈ closure (H : Set _) from h)
    choose a ha using (show ∀ n, ∃ a : A, (coords hp (d a),(f a).toAdd) = u n from hu)
    rw [← funext ha] at ht
    have h1 := (continuous_fst.tendsto z).comp ht
    rw [he] at h1
    have hd : Tendsto a atTop (comap d (𝓝 1)) := tendsto_comap_iff.mpr (tendsto_of_coords hp h1)
    exact tendsto_nhds_unique ((continuous_snd.tendsto z).comp ht)
      ((continuous_toAdd.tendsto _).comp (hc.comp hd))
  let V := ι → ℚ_[p]
  let W := Submodule.span ℚ_[p] (H : Set (V × ℚ_[p]))
  let F := (LinearMap.fst ℚ_[p] V ℚ_[p]).comp W.subtype
  have hk : LinearMap.ker F = ⊥ := by
    apply bot_unique
    rintro ⟨z,hz'⟩ (he : F _ = 0)
    change z.1 = 0 at he
    obtain ⟨c,hc',hcz⟩ := span_clear H hz'
    have h2 := hz _ hcz (by rw [Prod.smul_fst,he,smul_zero])
    have hcn : (c : ℚ_[p]) ≠ 0 := fun h => hc' (PadicInt.ext h)
    exact Subtype.ext (Prod.ext he ((smul_eq_zero.mp h2).resolve_left hcn))
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective hk
  let L : V →ₗ[ℚ_[p]] ℚ_[p] := (LinearMap.snd _ _ _).comp (W.subtype.comp g)
  let G := MonoidHom.mk' (fun a : ι → U p => ofAdd (L (coords hp a))) (by
    intro x y
    have h : coords hp (x*y) = coords hp x + coords hp y := by ext; simp [coords]
    rw [h,map_add,ofAdd_add])
  refine ⟨G,continuous_ofAdd.comp (L.continuous_of_finiteDimensional.comp (coords_continuous hp)),?_⟩
  intro x
  let z : W := ⟨(coords hp (d x),(f x).toAdd),Submodule.subset_span (show _ ∈ H from ⟨x,rfl⟩)⟩
  exact congrArg (fun w : W => ofAdd w.val.2) (DFunLike.congr_fun hg z)

/-- Clearing a fixed scalar gives a continuous principal-unit character on
the entire product, agreeing with a positive power on every input. -/
theorem extend_unit_character (hp : 2 < p) (d : A →* (ι → U p)) (f : A →* U p)
    (hc : Tendsto f (comap d (𝓝 1)) (𝓝 1)) :
    ∃ b : ℕ, 0 < b ∧ ∃ g : (ι → U p) →* U p, Continuous g ∧ ∀ x, g (d x) = f x ^ b := by
  have h := ((continuous_coordinate hp).tendsto 1).comp hc
  rw [map_one] at h
  obtain ⟨g,hg,he⟩ := extend_add_character hp d ((coordinate hp).comp f) h
  have hgc := continuous_toAdd.comp hg
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hgc.norm.continuousOn
  obtain ⟨m,hm⟩ := exists_pow_neg_lt p (show 0 < 1 / (|C|+1) by positivity)
  let b := p^m
  have hb (u : ι → U p) : ‖(b : ℚ_[p]) * (g u).toAdd‖ ≤ 1 := by
    rw [norm_mul,show (b : ℚ_[p]) = (p : ℚ_[p]) ^ m from Nat.cast_pow _ _,Padic.norm_p_pow]
    have hle : ‖(g u).toAdd‖ ≤ C := hC ⟨u,Set.mem_univ _,rfl⟩
    exact (mul_le_mul_of_nonneg_left (hle.trans ((le_abs_self C).trans (by linarith)))
      (by positivity)).trans ((lt_div_iff₀ (by positivity)).mp hm).le
  let G : (ι → U p) →* Multiplicative ℤ_[p] := MonoidHom.mk'
    (fun u => ofAdd (⟨_,hb u⟩ : ℤ_[p])) (by
      intro x y
      apply toAdd.injective
      apply PadicInt.ext
      change (b : ℚ_[p]) * (g (x*y)).toAdd = (b : ℚ_[p]) * (g x).toAdd + (b : ℚ_[p]) * (g y).toAdd
      rw [map_mul,toAdd_mul,mul_add])
  have hG : Continuous G := continuous_ofAdd.comp ((hgc.const_mul (b : ℚ_[p])).subtype_mk hb)
  refine ⟨b,pow_pos (Fact.out : p.Prime).pos _,(principalEquiv hp).toMulEquiv.toMonoidHom.comp G,
    (principalEquiv hp).continuous_toFun.comp hG,fun x => ?_⟩
  apply coordinate_injective hp
  rw [map_pow]
  apply toAdd.injective
  change (↑((principalEquiv hp).symm (principalEquiv hp (G (d x)))).toAdd : ℚ_[p]) = _
  rw [ContinuousMulEquiv.symm_apply_apply,toAdd_pow,nsmul_eq_mul]
  exact congrArg (fun z : Multiplicative ℚ_[p] => (b : ℚ_[p]) * z.toAdd) (he x)

#print axioms extend_add_character
#print axioms extend_unit_character
end TorsionFields.Geometry.RankTest
