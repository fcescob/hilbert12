import Research.Geometry.Statement
import Mathlib.NumberTheory.NumberField.CMField

/-! Simultaneous half rows and CM types on subfields of a number field. -/

noncomputable section
namespace TorsionFields.Geometry

open IntermediateField NumberField TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Restriction of complex embeddings along an intermediate field. -/
def restrictEmb (E : IntermediateField ℚ K) (τ : Emb K) : Emb E := τ.comp E.val

theorem restrictEmb_smul (E : IntermediateField ℚ K) (g : Aut) (τ : Emb K) :
    restrictEmb E (g • τ) = g • restrictEmb E τ := rfl

theorem restrictEmb_surjective (E : IntermediateField ℚ K) :
    Function.Surjective (restrictEmb E) := by
  intro i
  let τ : Emb K := IsAlgClosed.lift
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Aut (restrictEmb E τ) i
  exact ⟨g • τ, rfl⟩

/-- An equivariant assignment of algebraic values to embeddings comes from the field. -/
private theorem exists_of_equivariant (f : Emb K → ℂ) (ha : ∀ τ, IsAlgebraic ℚ (f τ))
    (he : ∀ (g : Aut) τ, f (g • τ) = g (f τ)) : ∃ x : K, ∀ τ : Emb K, τ x = f τ := by
  let i : Emb K := IsAlgClosed.lift
  have hi : f i ∈ i.fieldRange := by
    refine (mem_iff_fixed_complex _ (ha i)).mpr fun g hg => ?_
    have h : g • i = i := AlgHom.ext fun x => hg _ ⟨x, rfl⟩
    rw [← he, h]
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hi
  refine ⟨x, fun τ => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Aut i τ
  rw [emb_smul_apply, hx, he]

/-- The subfield whose values are constant on the even orbits. It is the largest
CM subfield whenever there is one. The definition needs no embedding of `K` chosen in advance. -/
def evenField (K : Type) [Field K] [NumberField K] : IntermediateField ℚ K where
  carrier := {x | ∀ i j : Emb K, orbitClass cc i = orbitClass cc j → i x = j x}
  zero_mem' _ _ _ := by rw [map_zero, map_zero]
  one_mem' _ _ _ := by rw [map_one, map_one]
  add_mem' hx hy i j h := by rw [map_add, map_add, hx i j h, hy i j h]
  mul_mem' hx hy i j h := by rw [map_mul, map_mul, hx i j h, hy i j h]
  inv_mem' _ hx i j h := by rw [map_inv₀, map_inv₀, hx i j h]
  algebraMap_mem' _ i j _ := by rw [AlgHom.commutes, AlgHom.commutes]

private def orbitSum (q : OrbitSpace cc (Emb K)) (x : K) : ℂ :=
  ∑ τ : Emb K, if orbitClass cc τ = q then τ x else 0

private theorem orbitSum_smul (g : Aut) (q : OrbitSpace cc (Emb K)) (x : K) :
    orbitSum (g • q) x = g (orbitSum q x) := by
  unfold orbitSum
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (Emb K))
    (fun τ => if orbitClass cc τ = g • q then τ x else 0)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hinj : Function.Injective (fun p : OrbitSpace cc (Emb K) => g • p) :=
    (MulAction.toPerm g : Equiv.Perm (OrbitSpace cc (Emb K))).injective
  have he : orbitClass cc (g • τ) = g • q ↔ orbitClass cc τ = q := by
    rw [orbitClass_smul]
    exact hinj.eq_iff
  change (if orbitClass cc (g • τ) = g • q then (g • τ) x else 0) = _
  rw [if_congr he rfl rfl, emb_smul_apply, apply_ite g, map_zero]

/-- Every orbit sum is the family of values of an element of `evenField K`. -/
private theorem exists_orbitSum (x : K) :
    ∃ a : evenField K, ∀ τ : Emb K, restrictEmb (evenField K) τ a = orbitSum (orbitClass cc τ) x := by
  have ha (τ : Emb K) : IsAlgebraic ℚ (orbitSum (orbitClass cc τ) x) := by
    apply IsIntegral.isAlgebraic
    apply IsIntegral.sum
    intro i _
    split
    · exact ((Algebra.IsAlgebraic.isAlgebraic x).algHom i).isIntegral
    · exact isIntegral_zero
  obtain ⟨a, h⟩ := exists_of_equivariant _ ha (fun g τ => orbitSum_smul g (orbitClass cc τ) x)
  have hmem : a ∈ evenField K := by
    intro i j hij
    rw [h, h, hij]
  exact ⟨⟨a, hmem⟩, h⟩

/-- Artin independence separates the sums over distinct orbits. Thus restriction
has exactly the even orbits as its fibers, also when `K/ℚ` is not normal. -/
theorem restrictEmb_evenField_eq_iff (i j : Emb K) :
    restrictEmb (evenField K) i = restrictEmb (evenField K) j ↔
      orbitClass cc i = orbitClass cc j := by
  refine ⟨fun h => ?_, fun h => AlgHom.ext fun x => x.property i j h⟩
  have hsum (x : K) : orbitSum (orbitClass cc i) x = orbitSum (orbitClass cc j) x := by
    obtain ⟨a, ha⟩ := exists_orbitSum x
    rw [← ha, ← ha, h]
  have hlin : LinearIndependent ℂ (fun τ : Emb K => (τ : K → ℂ)) :=
    (linearIndependent_monoidHom K ℂ).comp (fun τ : Emb K => (τ : K →* ℂ))
      AlgHom.toMonoidHom_injective
  let v (k τ : Emb K) : ℂ := if orbitClass cc τ = orbitClass cc k then 1 else 0
  have hv : (∑ τ : Emb K, v i τ • (τ : K → ℂ)) = ∑ τ : Emb K, v j τ • (τ : K → ℂ) := by
    funext x
    simpa only [orbitSum, Finset.sum_apply, Pi.smul_apply, v, smul_eq_mul, ite_mul, one_mul, zero_mul]
      using hsum x
  have hi := Fintype.linearIndependent_iffₛ.mp hlin _ _ hv i
  by_contra hn
  simp [v, hn] at hi

theorem cc_commute_evenField (g : Aut) (i : Emb (evenField K)) :
    cc • g • i = g • cc • i := by
  obtain ⟨τ, rfl⟩ := restrictEmb_surjective (evenField K) i
  exact (restrictEmb_evenField_eq_iff (cc • g • τ) (g • cc • τ)).mpr
    (orbit_commute cc_mul g (orbitClass cc τ))

theorem cc_commute_of_isCMField [IsCMField K] (g : Aut) (i : Emb K) :
    cc • g • i = g • cc • i := by
  have hc (j : Emb K) (x : K) : j (IsCMField.complexConj K x) = (cc • j) x :=
    IsCMField.complexEmbedding_complexConj K j.toRingHom x
  apply AlgHom.ext
  intro x
  rw [← hc, emb_smul_apply, hc]
  rfl

theorem cc_smul_ne_of_isTotallyComplex [IsTotallyComplex K] (i : Emb K) : cc • i ≠ i := by
  intro h
  exact IsTotallyComplex.complexEmbedding_not_isReal i.toRingHom
    (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => DFunLike.congr_fun h x))

/-- The common complex conjugation descends to an involution of the number field.
Its fixed field is the maximal real subfield, without assuming normality over `ℚ`. -/
theorem isCMField_of_cc_commute (hc : ∀ (g : Aut) (i : Emb K), cc • g • i = g • cc • i)
    (hf : ∀ i : Emb K, cc • i ≠ i) : IsCMField K := by
  have htc : IsTotallyComplex K := ⟨fun w => by
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.isComplex_mk_iff]
    intro h
    exact hf w.embedding.toRatAlgHom
      (AlgHom.ext fun x => DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp h) x)⟩
  have hconj (x : K) : ∃ y : K, ∀ τ : Emb K, τ y = (cc • τ) x :=
    exists_of_equivariant _ (fun τ => (Algebra.IsAlgebraic.isAlgebraic x).algHom (cc • τ))
      (fun g τ => DFunLike.congr_fun (hc g τ) x)
  choose t ht using hconj
  let i : Emb K := IsAlgClosed.lift
  have hi : Function.Injective i := i.injective
  have ht2 : Function.Involutive t := fun x => by
    apply hi
    rw [ht, ht, ← mul_smul, cc_mul, one_smul]
  let σ : Gal(K/ℚ) := RingEquiv.toRatAlgEquiv
    { toFun := t
      invFun := t
      left_inv := ht2
      right_inv := ht2
      map_mul' := fun x y => hi (by rw [ht, map_mul, map_mul, ht, ht])
      map_add' := fun x y => hi (by rw [ht, map_add, map_add, ht, ht]) }
  have horder : orderOf σ = 2 := by
    refine orderOf_eq_prime_iff.mpr ⟨by rw [sq]; exact AlgEquiv.ext ht2, fun h => hf i ?_⟩
    apply AlgHom.ext
    intro x
    exact (ht x i).symm.trans (congrArg i (DFunLike.congr_fun h x))
  have hfixed : (fixedField (Subgroup.zpowers σ)).toSubfield = maximalRealSubfield K := by
    refine Subfield.ext fun x => ?_
    change x ∈ fixedField (Subgroup.zpowers σ) ↔ _
    rw [mem_fixedField_iff, Subgroup.forall_mem_zpowers, mem_maximalRealSubfield_iff]
    refine (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := σ) (a := x)).trans ?_
    change t x = x ↔ _
    constructor
    · intro hx φ
      exact (ht x φ.toRatAlgHom).symm.trans (congrArg φ hx)
    · intro hx
      exact i.injective ((ht x i).trans (hx i.toRingHom))
  refine { to_isTotallyComplex := htc, is_quadratic := ⟨?_⟩ }
  rw [← hfixed]
  exact (finrank_fixedField_eq_card (Subgroup.zpowers σ)).trans
    ((Nat.card_zpowers σ).trans horder)

/-- Every CM subfield lies in the same canonical intermediate field. -/
theorem le_evenField_of_isCMField (E : IntermediateField ℚ K) [IsCMField E] : E ≤ evenField K := by
  obtain ⟨f, hf, _⟩ := factor_of_commute cc_mul (restrictEmb E) (restrictEmb_smul E)
    cc_commute_of_isCMField
  intro x hx i j hij
  have h : restrictEmb E i = restrictEmb E j := by rw [hf, Function.comp_apply, hij]; rfl
  exact DFunLike.congr_fun h ⟨x, hx⟩

theorem halfRow_of_cmType (E : IntermediateField ℚ K) [IsCMField E] {Φ : Row E}
    (hΦ : IsHalf (cc • ·) Φ) : HalfRow (restrictEmb E ⁻¹' Φ) := by
  intro g τ
  change MulAut.conj g cc • restrictEmb E τ ∈ Φ ↔ restrictEmb E τ ∉ Φ
  rw [MulAut.conj_apply, mul_smul, mul_smul, cc_commute_of_isCMField, smul_inv_smul]
  exact hΦ _

/-- The simultaneous pair equations descend to a single type on the even field. -/
theorem HalfRow.descends {B : Row K} (hB : HalfRow B) :
    ∃ Φ : Row (evenField K), IsHalf (cc • ·) Φ ∧ B = restrictEmb (evenField K) ⁻¹' Φ := by
  have hp : AllPairSums cc (indicator B) := fun g => ⟨1, (hB g).pair⟩
  obtain ⟨m, _, hm⟩ := (allPairSums_iff_descends cc_mul).mp hp
  let p := restrictEmb (evenField K)
  have hi (τ : Emb K) : p τ ∈ p '' B ↔ τ ∈ B := by
    refine ⟨?_, fun h => ⟨τ, h, rfl⟩⟩
    rintro ⟨i, h, he⟩
    have hv : indicator B i = indicator B τ := by
      rw [hm, Function.comp_apply, (restrictEmb_evenField_eq_iff i τ).mp he]
      rfl
    by_contra hn
    simp [indicator, h, hn] at hv
  refine ⟨p '' B, ?_, Set.ext fun τ => (hi τ).symm⟩
  have hc : IsHalf (cc • ·) B := by simpa only [map_one, MulAut.one_apply] using hB 1
  intro i
  obtain ⟨τ, rfl⟩ := restrictEmb_surjective (evenField K) i
  change p (cc • τ) ∈ p '' B ↔ p τ ∉ p '' B
  rw [hi, hi]
  exact hc τ

theorem HalfRow.isCMField {B : Row K} (hB : HalfRow B) : IsCMField (evenField K) := by
  obtain ⟨_, hΦ, _⟩ := hB.descends
  exact isCMField_of_cc_commute cc_commute_evenField hΦ.free

theorem halfRow_iff_evenField (B : Row K) :
    HalfRow B ↔ IsCMField (evenField K) ∧ ∃ Φ : Row (evenField K),
      IsHalf (cc • ·) Φ ∧ B = restrictEmb (evenField K) ⁻¹' Φ := by
  refine ⟨fun h => ⟨h.isCMField, h.descends⟩, ?_⟩
  rintro ⟨h, Φ, hΦ, rfl⟩
  exact halfRow_of_cmType _ hΦ

/-- A half row is precisely a pullback of a CM type from a CM subfield of `K`. -/
theorem halfRow_iff_cmType (B : Row K) :
    HalfRow B ↔ ∃ E : IntermediateField ℚ K, IsCMField E ∧
      ∃ Φ : Row E, IsHalf (cc • ·) Φ ∧ B = restrictEmb E ⁻¹' Φ := by
  refine ⟨fun h => ⟨evenField K, h.isCMField, h.descends⟩, ?_⟩
  rintro ⟨E, h, Φ, hΦ, rfl⟩
  exact halfRow_of_cmType E hΦ

theorem exists_halfRow_iff_exists_cmSubfield (K : Type) [Field K] [NumberField K] :
    (∃ B : Row K, HalfRow B) ↔ ∃ E : IntermediateField ℚ K, IsCMField E := by
  refine ⟨fun ⟨_, h⟩ => ⟨evenField K, h.isCMField⟩, ?_⟩
  rintro ⟨E, h⟩
  have hc : Function.Involutive (fun i : Emb E => cc • i) := fun i => by
    simp only [← mul_smul, cc_mul, one_smul]
  obtain ⟨Φ, hΦ⟩ := exists_half hc cc_smul_ne_of_isTotallyComplex
  exact ⟨_, halfRow_of_cmType E hΦ⟩

theorem no_cmSubfield_iff_no_halfRow (K : Type) [Field K] [NumberField K] :
    (¬ ∃ E : IntermediateField ℚ K, IsCMField E) ↔ ¬ ∃ B : Row K, HalfRow B :=
  (exists_halfRow_iff_exists_cmSubfield K).symm.not

/-- If there is a CM subfield, `evenField K` is the unique greatest one. -/
theorem evenField_isGreatest (h : ∃ E : IntermediateField ℚ K, IsCMField E) :
    IsGreatest {E : IntermediateField ℚ K | IsCMField E} (evenField K) := by
  obtain ⟨B, hB⟩ := (exists_halfRow_iff_exists_cmSubfield K).mpr h
  refine ⟨hB.isCMField, fun E hE => ?_⟩
  exact @le_evenField_of_isCMField K _ _ E hE

#print axioms halfRow_iff_cmType
#print axioms halfRow_iff_evenField
#print axioms no_cmSubfield_iff_no_halfRow
#print axioms evenField_isGreatest

end TorsionFields.Geometry
