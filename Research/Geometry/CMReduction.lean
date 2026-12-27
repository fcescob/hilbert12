import Research.Geometry.CMLieReduction
import Research.Geometry.CMLiftSpecial
import Research.Geometry.CMCentralizer
import Research.Geometry.CMIntegralScalar
import Research.Geometry.CMPrimeKernel
import Research.Geometry.CMWeilEstimate
import Research.Geometry.CMClosedTorsion

/-! Centralizers and division groups on the reductions of the actual CM model.
Neither Tate's isogeny theorem nor the Weil conjectures are input assumptions. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing
open scoped Classical MonoidalCategory nonZeroDivisors
set_option maxHeartbeats 1500000

variable {E : Type} [Field E] [CMType E] {L : Type} [Field L] [NumberField L]
  {η : L →+* ℂ} (G : GoodModel E L η)

/-- The order quotient, without a principality assumption on the period ideal. -/
theorem GoodModel.complex_free (n : ℕ) (hn : 0 < n) :
    Nonempty ((𝓞 E ⧸ Ideal.span {(n : 𝓞 E)}) ≃ₗ[𝓞 E]
      Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ G.X) (n : 𝓞 E)) := by
  let J := (G.I : Submodule (𝓞 E) E)
  let _ : Module.Invertible (𝓞 E) J := inferInstanceAs (Module.Invertible _
    (Units.map (FractionalIdeal.coeSubmoduleHom _ _).toMonoidHom G.I))
  obtain ⟨r⟩ := reducedInvertible_equiv J (n : 𝓞 E) (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨e⟩ := complexDivision_equiv_period_ideal G.u G.action G.I G.lattice n hn
  exact ⟨r.symm.trans e⟩

variable {k : Type} [Field k] {A : Over (Spec (.of k))} [AddObj A] [ModuleObj (𝓞 E) A]

omit [CMType E] in
lemma generator_of_free {n : ℕ} (h : Nonempty ((𝓞 E ⧸ Ideal.span {(n : 𝓞 E)}) ≃ₗ[𝓞 E]
    Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E))) :
    ∃ x : 𝟙_ _ ⟶ A, n • x = 0 ∧ (∀ a : 𝓞 E, a • x = 0 ↔ (n : 𝓞 E) ∣ a) ∧
      ∀ y : 𝟙_ _ ⟶ A, n • y = 0 → ∃ a : 𝓞 E, a • x = y := by
  obtain ⟨e⟩ := h
  refine ⟨(e 1).val,?_,fun a => ?_,fun y hy => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]; exact (e 1).property
  · have he : a • (e 1).val = 0 ↔ a • e 1 = 0 :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [he,← map_smul,map_eq_zero_iff _ e.injective,Algebra.smul_def,mul_one,
      Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  · let z : Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E) :=
      ⟨y,by rw [Submodule.mem_torsionBy_iff,Nat.cast_smul_eq_nsmul,hy]⟩
    obtain ⟨q,hq⟩ := e.surjective z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
    have he : a • e 1 = z := by rw [← map_smul,Algebra.smul_def,mul_one]; exact hq
    exact ⟨a,congrArg Subtype.val he⟩

lemma torsion_card_of_free {n : ℕ} (h : Nonempty ((𝓞 E ⧸ Ideal.span {(n : 𝓞 E)}) ≃ₗ[𝓞 E]
    Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E))) :
    Nat.card {x : 𝟙_ _ ⟶ A // n • x = 0} = n ^ (2 * Fintype.card (InfinitePlace E)) := by
  obtain ⟨e⟩ := h
  let d : Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ A) (n : 𝓞 E) ≃ {x : 𝟙_ _ ⟶ A // n • x = 0} :=
    Equiv.subtypeEquivRight fun x => by
      change (n : 𝓞 E) • x = 0 ↔ n • x = 0
      rw [Nat.cast_smul_eq_nsmul]
  have he : Module.finrank ℤ (𝓞 E) = 2 * Fintype.card (InfinitePlace E) := by
    rw [RingOfIntegers.rank,← InfinitePlace.card_add_two_mul_card_eq_rank,
      IsTotallyComplex.nrRealPlaces_eq_zero,zero_add]
    simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [← Nat.card_congr (e.toEquiv.trans d),← he]
  exact Ideal.absNorm_span_natCast (S := 𝓞 E) n

namespace GoodModel
variable (V : ValuationSubring ℂ)
local notation "κ" => ResidueField V

abbrev integral := (Over.pullback (specMap (integerEmbedding V η))).obj G.A
abbrev special := (Over.pullback (specMap (residue V))).obj (G.integral V)

/-- Use the complex marking over the valuation ring rather than a choice of
comparison isogeny. -/
theorem generic_over_valuation :
    ∃ q : (Over.map (specMap V.subtype)).obj G.X ⟶ G.integral V,
      IsGroupBaseChange (R := 𝓞 E) _ q ∧
      q.left ≫ Limits.pullback.fst G.A.hom (specMap (integerEmbedding V η)) = G.q.left :=
  ModelDescent.factor_linear_base_change _ _ (ModelDescent.spMap_comp_eq rfl) G.cartesian

lemma special_dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) (G.special V).hom := by
  have := G.dim
  exact inferInstanceAs (SmoothOfRelativeDimension _
    (Limits.pullback.snd (Limits.pullback.snd G.A.hom (specMap (integerEmbedding V η)))
      (specMap (residue V))))

theorem special_free (n : ℕ) (hn : 0 < n) (hu : (n : κ) ≠ 0) :
    Nonempty ((𝓞 E ⧸ Ideal.span {(n : 𝓞 E)}) ≃ₗ[𝓞 E]
      Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ G.special V) (n : 𝓞 E)) := by
  obtain ⟨_,hX,_⟩ := G.generic_over_valuation V
  have hY := isGroupBaseChange_counit (O := 𝓞 E) (A := G.integral V) (specMap (residue V))
  have hunit : IsUnit (n : V) := by rw [← residue_ne_zero_iff_isUnit,map_natCast]; exact hu
  exact (G.complex_free n hn).map fun e => e.trans (specializeTorsionEquiv hX hY hunit)

theorem special_card (n : ℕ) (hn : (n : κ) ≠ 0) :
    Nat.card {x : 𝟙_ _ ⟶ G.special V // n • x = 0} = n ^ (2 * Fintype.card (InfinitePlace E)) :=
  torsion_card_of_free (G.special_free V n (Nat.pos_of_ne_zero fun h => hn (h ▸ Nat.cast_zero)) hn)

variable {p : ℕ} [Fact p.Prime]

/-- Detection on the kernel scheme at the residue characteristic. -/
theorem special_kernel [_root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})]
    (a : 𝓞 E) (h : ∀ {T : Over (Spec (.of κ))} (x : T ⟶ G.special V),
      p • x = 0 → a • x = 0) : (p : 𝓞 E) ∣ a := by
  obtain ⟨_,hX,_⟩ := G.generic_over_valuation V
  have hY := isGroupBaseChange_counit (O := 𝓞 E) (A := G.integral V) (specMap (residue V))
  let I := Ideal.span {(p : 𝓞 E)}
  have hp := (Fact.out : p.Prime).pos
  have : Finite (𝓞 E ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne'))
  have regular (x : 𝓞 E ⧸ I) : ∃ y, x * y * x = x := by
    let _ := IsArtinianRing.fieldOfSubtypeIsMaximal (𝓞 E ⧸ I)
    let d := IsArtinianRing.equivPi (𝓞 E ⧸ I)
    obtain ⟨y,hy⟩ := d.surjective (fun i => (d x i)⁻¹)
    refine ⟨y,d.injective ?_⟩
    rw [map_mul,map_mul,hy]
    funext i
    exact mul_inv_mul_cancel (d x i)
  obtain ⟨x,hx,ann,_⟩ := generator_of_free (G.complex_free p hp)
  apply (ann a).mp
  apply hX.pointEquiv.injective
  rw [map_smul,map_zero]
  exact kills_nsmul_kernel_of_specialFiber hY (isFinite_nsmul_id _ hp.ne') regular h _
    (by rw [← map_nsmul,hx,map_zero])

variable [CharP (ResidueField V) p]

theorem special_generator (n : ℕ) (hn : n ≠ 0) (hnp : n.Coprime p) :
    ∃ x : 𝟙_ _ ⟶ G.special V, n • x = 0 ∧ ∀ a : 𝓞 E, a • x = 0 ↔ (n : 𝓞 E) ∣ a := by
  obtain ⟨x,hx,ann,_⟩ := generator_of_free (G.special_free V n (Nat.pos_of_ne_zero hn)
    (coprime_cast_ne_zero _ (Fact.out : p.Prime) hnp))
  exact ⟨x,hx,ann⟩

/-- At every unramified residue characteristic, the full centralizer of the
order on the geometric reduction is the order itself. -/
theorem special_centralizer [IsAlgClosed κ] [_root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})]
    {ι : Type} [Finite ι] {M : LineBundle (G.special V).left ι}
    (emb : M.IsProjEmbedding (G.special V).hom) (par : M.picClass.ParallelogramLaw)
    (f : G.special V ⟶ G.special V) [IsLinear (R := 𝓞 E) f] : ∃ b : 𝓞 E, f = b • 𝟙 _ := by
  obtain ⟨m,hm,a,he⟩ := exists_centralizer_relation emb par (Fact.out : p.Prime)
    (fun n hn hnp => G.special_free V n hn (coprime_cast_ne_zero _ (Fact.out : p.Prime) hnp)) f
  exact exists_integral_scalar (p := p) (G.special_generator V) (G.special_kernel V) f hm he
end GoodModel

#print axioms GoodModel.complex_free
#print axioms GoodModel.special_free
#print axioms GoodModel.special_card
#print axioms GoodModel.special_kernel
#print axioms GoodModel.special_centralizer
end TorsionFields.Geometry.CMModel
