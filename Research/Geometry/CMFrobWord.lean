import Research.Geometry.CMAbsoluteFrob
import Research.Geometry.MovingAction
import Research.Geometry.PrimeOneFrob
import Mathlib.RingTheory.Valuation.LocalSubring
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes

/-! Simultaneous approximation of a Galois element on a finite layer and of an idèle
in a narrow ray quotient by a positive word of degree-one absolute Frobenii. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField IntermediateField IsLocalRing
open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open ClassFieldTheory.GlobalClassFieldComparison
open scoped Classical IsMulCommutative nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Extend the valuation at the prescribed prime, with respect to the given embedding. -/
theorem exists_valuation_center (w : Place L) (i : L →+* ℂ) :
    ∃ V : ValuationSubring ℂ,
      RingHom.ker ((residue V).comp (integerEmbedding V i)) = w.asIdeal := by
  let f := i.comp (PlaceLocal.incl w)
  obtain ⟨V, h, hlocal⟩ := exists_factor_valuationRing f
  let j := f.codRestrict V.toSubring h
  refine ⟨V, Ideal.ext fun x => ?_⟩
  have he : integerEmbedding V i x = j (algebraMap (𝓞 L) (PlaceLocal.Local w) x) := by
    apply Subtype.ext
    exact congrArg i (PlaceLocal.incl_algebraMap w x).symm
  rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, he, ← Ideal.mem_comap,
    maximalIdeal_comap]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (PlaceLocal.Local w) w.asIdeal x

variable [Algebra K L]

omit [NumberField K] in
private lemma frob_unique {v : Place K} {w : Place L} {σ τ : Gal(L/K)}
    (hu : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) (hσ : FrobAt v w σ) (hτ : FrobAt v w τ) :
    σ = τ := by
  have hw := hσ.1
  have hf (ρ : Gal(L/K)) (hρ : FrobAt v w ρ) :
      (RingOfIntegers.mapAlgHom ρ).IsArithFrobAt w.asIdeal := by
    intro x
    rw [← w.asIdeal.over_def v.asIdeal]
    exact hρ.2 x
  have he := (hf σ hσ).eq_of_isUnramifiedAt (hf τ hτ) w.asIdeal.primeCompl_le_nonZeroDivisors
  have h : σ.toRingHom = τ.toRingHom := IsLocalization.ringHom_ext (𝓞 L)⁰
    (RingHom.ext fun x => congrArg (fun z : 𝓞 L => (z : L)) (DFunLike.congr_fun he x))
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

private def ramified (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Set (Place K) :=
  {v | ∃ w : Place L, w.asIdeal.LiesOver v.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal}

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma ramified_finite (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : (ramified K L).Finite :=
  AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes (𝓞 K) (𝓞 L)

variable [Algebra K ℂ]

/-- A degree-one prime, its valuation on the complex field and an arithmetic lift. -/
structure FrobLetter (K : Type) [Field K] [NumberField K] [Algebra K ℂ] where
  v : Place K
  δ : Gal(ℂ/K)
  V : ValuationSubring ℂ
  prime : v.asIdeal.absNorm.Prime
  center : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal
  frob : AbsoluteFrobAt v V δ

private lemma lift_letter {N : IntermediateField K ℂ} [NumberField N] [IsGalois K N]
    {v : Place K} {w : Place N} {σ : Gal(N/K)} (hp : v.asIdeal.absNorm.Prime)
    (hu : v ∉ ramified K N) (hf : FrobAt v w σ) :
    ∃ e : FrobLetter K, e.v = v ∧ e.δ.restrictNormal N = σ := by
  obtain ⟨V, hV⟩ := exists_valuation_center w (algebraMap N ℂ)
  have hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal := by
    rw [hf.1.over, ← hV]
    refine Ideal.ext fun x => ?_
    rw [Ideal.mem_under, RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply]
    have he : integerEmbedding V (algebraMap K ℂ) x =
        integerEmbedding V (algebraMap N ℂ) (algebraMap (𝓞 K) (𝓞 N) x) :=
      Subtype.ext (IsScalarTower.algebraMap_apply K N ℂ (x : K))
    rw [he]
  obtain ⟨δ, hδ⟩ := exists_absoluteFrobAt hv
  exact ⟨⟨v, δ, V, hp, hv, hδ⟩, rfl, frob_unique (not_not.mp fun h => hu ⟨w, hf.1, h⟩)
    (hδ.restrictNormal hf.1 hV) hf⟩

variable [IsAbelianGalois K L]

/-- Track the restriction to `L` in the arithmetic convention for reciprocity. -/
private def artin (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] : Id K →* Gal(L/K) :=
  (MulEquiv.inv _).toMonoidHom.comp ((globalArtinMonoidHom (L := L)).comp (idealIdele K))

omit [Algebra K ℂ] in
private lemma frob_artin {v : Place K} {w : Place L} {σ : Gal(L/K)}
    (hu : v ∉ ramified K L) (hf : FrobAt v w σ) : artin K L (primeId v) = σ := by
  have hw := hf.1
  have h : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_not.mp fun e => hu ⟨w, hw, e⟩
  change (globalArtinMonoidHom (L := L) (idealIdele K (primeId v)))⁻¹ = _
  rw [idealIdele_primeId]
  have he : (globalArtinMonoidHom (L := L) (IdeleGroup.finitePrimeIdele v))⁻¹ =
      _root_.ClassFieldTheory.arithmeticFrobeniusAt (K := K) w := by
    rw [← arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v w hw h, arithmeticPrimeArtin_eq_inverse]
    rfl
  rw [he]
  refine frob_unique h ⟨hw, fun x => ?_⟩ hf
  have hx := _root_.ClassFieldTheory.arithmeticFrobeniusAt_isArithFrobAt (K := K) w x
  rwa [← w.asIdeal.over_def v.asIdeal] at hx

private lemma word_on_layer (N : IntermediateField K ℂ) [NumberField N] [IsGalois K N]
    (i : L →ₐ[K] N) (S : Set (Place K)) (hS : S.Finite) (σ : Gal(N/K)) :
    ∃ l : List (FrobLetter K), (∀ e ∈ l, e.v ∉ S) ∧ (l.map FrobLetter.δ).prod.restrictNormal N = σ ∧
      ∀ x : L, i (artin K L (l.map fun e => primeId e.v).prod x) = σ (i x) := by
  let T := S ∪ ramified K N ∪ ramified K L
  have ht : T.Finite := (hS.union (ramified_finite K N)).union (ramified_finite K L)
  have hs := (frobenius_generate_prime_norm_monoid K N T ht).ge (Submonoid.mem_top σ)
  let r : Gal(ℂ/K) →* Gal(N/K) := AlgEquiv.restrictNormalHom N
  induction hs using Submonoid.closure_induction_left with
  | one =>
    refine ⟨[], by simp, map_one r, fun x => ?_⟩
    rw [List.map_nil, List.prod_nil, map_one]
    rfl
  | mul_left τ hτ ρ _ ih =>
    obtain ⟨v, w, hv, hp, hf⟩ := hτ
    obtain ⟨e, he, hδ⟩ := lift_letter hp (fun h => hv (.inl (.inr h))) hf
    obtain ⟨l, hl, hr, ha⟩ := ih
    let : Algebra L N := i.toRingHom.toAlgebra
    have : IsScalarTower K L N := .of_algebraMap_eq fun x => (i.commutes x).symm
    obtain ⟨u, hu⟩ := hf.comap i (τ := τ.restrictNormal L) (τ.restrictNormal_commutes L)
    have heq := frob_artin (fun h => hv (.inr h)) hu
    refine ⟨e :: l, ?_, ?_, fun x => ?_⟩
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · rw [he]; exact fun h => hv (.inl (.inl h))
      · exact hl a h
    · exact (map_mul r e.δ (l.map FrobLetter.δ).prod).trans (congrArg₂ (· * ·) hδ hr)
    · rw [List.map_cons, List.prod_cons, map_mul, he, heq, AlgEquiv.mul_apply,
        AlgEquiv.mul_apply, ← ha]
      exact τ.restrictNormal_commutes L _

private lemma rec_on_embedding (j : L →ₐ[K] KAb K) (γ : Gal(ℂ/K)) (t : IdeleGroup K)
    (ht : recK K t = γ.restrictNormal (KAb K)) (x : L) :
    (j ((globalArtinMonoidHom (L := L) t)⁻¹ x) : ℂ) = γ (j x) := by
  let : Algebra L (KAb K) := j.toRingHom.toAlgebra
  have : IsScalarTower K L (KAb K) := .of_algebraMap_eq fun y => (j.commutes y).symm
  have he : AlgEquiv.restrictNormalHom L (recK K t) = (globalArtinMonoidHom (L := L) t)⁻¹ := by
    change AlgEquiv.restrictNormalHom L ((infiniteGlobalArtinMonoidHom K (KAb K) t)⁻¹) = _
    rw [map_inv, restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower]
  rw [← he, ht, ← AlgEquiv.restrictNormal_apply (KAb K) γ (j x)]
  exact congrArg Subtype.val ((γ.restrictNormal (KAb K)).restrictNormal_commutes L x)

omit [Algebra K ℂ] in
private lemma ray_congruent (m : RayClass.Modulus K) (u : IdeleGroup K)
    (h : globalArtinMonoidHom (L := rayClassField K m) u = 1) :
    ∃ α : Kˣ, u / IdeleGroup.principalIdele K α ∈ m.ideleCongruenceSubgroup := by
  have hc : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) u ∈ m.congruenceSubgroup := by
    rw [← rayClassField_ideleClassNorm_range_over_original,
      ← globalIdeleClassArtinMonoidHom_eq_one_iff, globalIdeleClassArtinMonoidHom_mk]
    exact h
  rw [RayClass.Modulus.congruenceSubgroup, ← Subgroup.mem_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_assoc, sup_idem, Subgroup.mem_sup] at hc
  obtain ⟨a, ha, _, ⟨α, rfl⟩, he⟩ := hc
  exact ⟨α, by rwa [← he, mul_div_cancel_right]⟩

private lemma word_at_abelian_layer (L : Type) [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (γ : Gal(ℂ/K)) (t : IdeleGroup K)
    (ht : recK K t = γ.restrictNormal (KAb K))
    (D : IntermediateField K ℂ) [FiniteDimensional K D] [Normal K D]
    (S : Set (Place K)) (hS : S.Finite) :
    ∃ l : List (FrobLetter K), (∀ e ∈ l, e.v ∉ S) ∧
      (l.map FrobLetter.δ).prod.restrictNormal D = γ.restrictNormal D ∧
      globalArtinMonoidHom (L := L) (idealIdele K (l.map fun e => primeId e.v).prod / t) = 1 := by
  let f : L →ₐ[K] ℂ := IsAlgClosed.lift
  have : IsAbelianGalois K f.fieldRange := IsAbelianGalois.of_algHom f.equivFieldRange.symm.toAlgHom
  have : FiniteDimensional K f.fieldRange :=
    Module.Finite.of_surjective f.equivFieldRange.toLinearMap f.equivFieldRange.surjective
  let N := D ⊔ f.fieldRange
  have : NumberField N := NumberField.of_module_finite K _
  have : IsGalois K N := {}
  let i := (inclusion (show f.fieldRange ≤ N from le_sup_right)).comp f.equivFieldRange.toAlgHom
  let j := (inclusion (abelian_le_KAb f.fieldRange)).comp f.equivFieldRange.toAlgHom
  obtain ⟨l, hl, hd, ha⟩ := word_on_layer N i S hS (γ.restrictNormal N)
  refine ⟨l, hl, ?_, ?_⟩
  · refine AlgEquiv.ext fun x => Subtype.ext ?_
    let y := inclusion (show D ≤ N from le_sup_left) x
    rw [AlgEquiv.restrictNormal_apply, AlgEquiv.restrictNormal_apply]
    exact (AlgEquiv.restrictNormal_apply N _ y).symm.trans
      ((congrArg (fun σ : Gal(N/K) => (σ y : ℂ)) hd).trans (AlgEquiv.restrictNormal_apply N γ y))
  · rw [map_div, div_eq_one, ← inv_inj]
    apply AlgEquiv.ext
    intro x
    apply f.injective
    have h := (congrArg (fun y : N => (y : ℂ)) (ha x)).trans
      (AlgEquiv.restrictNormal_apply N γ (i x))
    exact h.trans (rec_on_embedding j γ t ht x).symm

/-- A single positive word has the required Galois action on `D` and the required
idèle class at the chosen narrow level. The principal correction is common to all places. -/
theorem exists_frobWord (γ : Gal(ℂ/K)) (t : IdeleGroup K)
    (ht : recK K t = γ.restrictNormal (KAb K))
    (D : IntermediateField K ℂ) [FiniteDimensional K D] [Normal K D]
    (S : Set (Place K)) (hS : S.Finite) (n : Level K) :
    ∃ l : List (FrobLetter K), (∀ e ∈ l, e.v ∉ S) ∧
      (l.map FrobLetter.δ).prod.restrictNormal D = γ.restrictNormal D ∧
      ∃ α : Kˣ, idealIdele K (l.map fun e => primeId e.v).prod / t / IdeleGroup.principalIdele K α ∈
        (RayClass.Modulus.narrowOfFinite n).ideleCongruenceSubgroup := by
  let m := RayClass.Modulus.narrowOfFinite n
  obtain ⟨l, hl, hd, ha⟩ := word_at_abelian_layer (rayClassField K m) γ t ht D S hS
  exact ⟨l, hl, hd, ray_congruent m _ ha⟩

#print axioms exists_valuation_center
#print axioms FrobLetter
#print axioms exists_frobWord
end TorsionFields.Geometry.CMModel
