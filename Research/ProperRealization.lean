import Research.ProperChebyshev
import Research.ProperSpectrum
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.LocalProperties.Basic

namespace TorsionFields.Rigidity.ProperRealization

open IsDedekindDomain TensorProduct
open scoped NumberField nonZeroDivisors

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B]

omit [IsDedekindDomain A] [Module.IsTorsionFree A B] in
/-- An arithmetic Frobenius simultaneously at all primes over `p` acts by the
residue-cardinality power modulo `pB` if `p` is unramified. -/
theorem frobenius_mod_map {p : Ideal A} [p.IsMaximal] (hp : Algebra.IsUnramifiedIn B p)
    {f : B →ₐ[A] B} (hf : ∀ Q : p.primesOver B, f.IsArithFrobAt Q.1) (b : B) :
    f b - b ^ Nat.card (A ⧸ p) ∈ p.map (algebraMap A B) := by
  apply Ideal.mem_of_localization_maximal
  intro Q hQ
  by_cases h : p.map (algebraMap A B) ≤ Q
  · have hQp : Q.LiesOver p := (Ideal.liesOver_iff_dvd_map hQ.ne_top).mpr (Ideal.dvd_iff_le.mpr h)
    let := Localization.AtPrime.algebraOfLiesOver p Q
    have he := ((Algebra.isUnramifiedAt_iff_map_eq A p Q).mp (hp Q hQ.isPrime hQp)).2
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, he]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr
    have hb := hf ⟨Q, hQ.isPrime, hQp⟩ b
    change f b - b ^ Nat.card (A ⧸ Q.under A) ∈ Q at hb
    rwa [← hQp.over] at hb
  · obtain ⟨a, ha, haQ⟩ := IsConcreteLE.not_le_iff_exists.mp h
    have hu := IsLocalization.map_units (Localization.AtPrime Q) (⟨a, haQ⟩ : Q.primeCompl)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu]
    exact Submodule.mem_top

section Abelian

variable [Ring.HasFiniteQuotients A] (G : Type*) [Group G] [IsMulCommutative G]
    [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- Abelianity makes a single group element work at all primes above a place,
without any choice of splitting or of an unramified model. -/
theorem exists_common_frobenius (v : HeightOneSpectrum A) :
    ∃ σ : G, ∀ Q : v.asIdeal.primesOver B, IsArithFrobAt A σ Q.1 := by
  have := IsGaloisGroup.finite G A B
  have := Ring.HasFiniteQuotients.of_module_finite A B
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) v.asIdeal
  have : NeZero P := ⟨Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let P' : v.asIdeal.primesOver B := ⟨P, hP.isPrime, hPv⟩
  obtain ⟨σ, hf, hc⟩ := IsArithFrobAt.exists_primesOver_isConj B G v.asIdeal
    ⟨P', inferInstanceAs (Finite (B ⧸ P))⟩
  refine ⟨σ P', fun Q ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (hc P' Q)
  rw [mul_comm' τ, mul_inv_cancel_right] at hτ
  rw [hτ]
  exact hf Q

variable (B) in
/-- Choose common arithmetic Frobenius elements. Values over bad primes will
not enter the resulting endomorphisms. -/
noncomputable def frobeniusElement (v : HeightOneSpectrum A) : G :=
  (exists_common_frobenius (B := B) G v).choose

variable (B) in
/-- All places act on the same integral order. -/
noncomputable def psi (m : Ideal A) (v : HeightOneSpectrum A) :
    order B m →ₐ[A] order B m :=
  lift m v.asIdeal (MulSemiringAction.toAlgHom A B (frobeniusElement B G v))

variable (B) in
theorem psi_commute (m : Ideal A) (v w : HeightOneSpectrum A) :
    Function.Commute (psi B G m v) (psi B G m w) := by
  apply lift_commute
  intro x
  simp only [MulSemiringAction.toAlgHom_apply, ← mul_smul, mul_comm' (frobeniusElement B G v)]

theorem psi_frobenius {m : Ideal A} (v : HeightOneSpectrum A)
    (hm : ¬ m ≤ v.asIdeal → Algebra.IsUnramifiedIn B v.asIdeal) (x : order B m) :
    psi B G m v x - x ^ Nat.card (A ⧸ v.asIdeal) ∈ v.asIdeal.map (algebraMap A (order B m)) := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  apply lift_frobenius
  intro h
  exact frobenius_mod_map (hm h) (exists_common_frobenius (B := B) G v).choose_spec

/-- Every point has a finite joint orbit: all words act through the original
finite group with one extra absorbing element, the scalar retraction. -/
theorem finite_orbit {m : Ideal A} {D : Type*} [CommRing D] [Algebra A D]
    (x : order B m →ₐ[A] D) :
    ∃ T : Set (order B m →ₐ[A] D), T.Finite ∧ x ∈ T ∧
      ∀ y ∈ T, ∀ v, y.comp (psi B G m v) ∈ T := by
  have := IsGaloisGroup.finite G A B
  let u := fun σ : G ↦ x.comp (act m (MulSemiringAction.toAlgHom A B σ))
  refine ⟨insert (x.comp (collapse B m)) (Set.range u), (Set.finite_range u).insert _,
    Set.mem_insert_of_mem _ ⟨1, ?_⟩, ?_⟩
  · apply AlgHom.ext
    intro z
    exact congrArg x (Subtype.ext (Prod.ext (one_smul G z.1.1) rfl))
  · rintro y (rfl | ⟨σ, rfl⟩) v
    · left
      unfold psi lift
      split <;> rfl
    · unfold psi lift
      split
      · left
        apply AlgHom.ext
        intro z
        exact congrArg x ((act m (MulSemiringAction.toAlgHom A B σ)).commutes z.1.2)
      · right
        refine ⟨σ * frobeniusElement B G v, ?_⟩
        apply AlgHom.ext
        intro z
        exact congrArg x (Subtype.ext (Prod.ext (mul_smul σ _ z.1.1) rfl))

end Abelian

section Different

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A B) in
/-- Contract the different. Multiplicities do not matter: only the support
must contain all ramified places. -/
noncomputable def modulus : Ideal A := (differentIdeal A B).under A

variable [CharZero A]

variable (A B) in
theorem modulus_ne_bot : modulus A B ≠ ⊥ :=
  Ideal.under_ne_bot A differentIdeal_ne_bot

variable (B) in
theorem unramified_off_modulus {p : Ideal A} (hp : ¬ modulus A B ≤ p) :
    Algebra.IsUnramifiedIn B p := by
  intro Q hQ hQp
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  apply hp
  rw [hQp.over]
  exact Ideal.comap_mono (Ideal.dvd_iff_le.mp hd)

end Different

section NumberField

variable (K H : Type*) [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H]

/-- The order on the two integral components of the model. -/
noncomputable abbrev model := order (𝓞 H) (modulus (𝓞 K) (𝓞 H))

/-- The generic algebra is precisely the desired field times a base point. -/
noncomputable def genericFiber : K ⊗[𝓞 K] model K H ≃ₐ[K] H × K := by
  have : IsLocalizedModule (𝓞 K)⁰ (IsScalarTower.toAlgHom (𝓞 K) (𝓞 H) H).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr (IsIntegralClosure.isLocalization (𝓞 K) K H (𝓞 H))
  apply split K (𝓞 K)⁰ (IsScalarTower.toAlgHom (𝓞 K) (𝓞 H) H)
  obtain ⟨d, hd, hd'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (modulus_ne_bot (𝓞 K) (𝓞 H))
  exact ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd'⟩, hd⟩

variable [IsAbelianGalois K H]

/-- A finite flat model for *every* abelian extension of number fields, including
ramified extensions. There is no unramifiedness or Frobenius input hypothesis. -/
theorem realization :
    Module.Finite (𝓞 K) (model K H) ∧ Module.Flat (𝓞 K) (model K H) ∧
    Nonempty (K ⊗[𝓞 K] model K H ≃ₐ[K] H × K) ∧
    ∃ ψ : HeightOneSpectrum (𝓞 K) → (model K H →ₐ[𝓞 K] model K H),
      (∀ v w, Function.Commute (ψ v) (ψ w)) ∧
      (∀ v x, ψ v x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 K) (model K H))) ∧
      ∀ (D : Type*) [CommRing D] [Algebra (𝓞 K) D] (x : model K H →ₐ[𝓞 K] D),
        ∃ T : Set (model K H →ₐ[𝓞 K] D), T.Finite ∧ x ∈ T ∧ ∀ y ∈ T, ∀ v, y.comp (ψ v) ∈ T := by
  refine ⟨inferInstance, flat, ⟨genericFiber K H⟩, psi (𝓞 H) Gal(H/K) _,
    psi_commute (𝓞 H) Gal(H/K) _, ?_, ?_⟩
  · exact fun v ↦ psi_frobenius Gal(H/K) v (unramified_off_modulus (𝓞 H))
  · intro D _ _ x
    exact finite_orbit Gal(H/K) x

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]

omit [NumberField K] [NumberField H] in
private theorem product_value (f : H × K →ₐ[K] Ω) (z : H × K) :
    f z ∈ (IsScalarTower.toAlgHom K H Ω).fieldRange := by
  by_cases he : f (1, 0) = 0
  · have hz : f z = f (algebraMap K (H × K) z.2) := by
      rw [← sub_eq_zero, ← map_sub]
      have e : z - algebraMap K (H × K) z.2 = (z.1 - algebraMap K H z.2, 0) * (1, 0) :=
        Prod.ext (mul_one _).symm ((sub_self _).trans (zero_mul _).symm)
      rw [e, map_mul, he, mul_zero]
    rw [hz, f.commutes]
    exact IntermediateField.algebraMap_mem _ _
  · have hu : f (1, 0) = 1 := (mul_eq_left₀ he).mp (by rw [← map_mul]; simp)
    have hfst (w : H × K) : f (w.1, 0) = f w := by
      rw [show (w.1, (0 : K)) = w * (1, 0) from Prod.ext (mul_one _).symm (mul_zero _).symm,
        map_mul, hu, mul_one]
    let g : H →ₐ[K] Ω :=
      { toFun := fun h ↦ f (h, 0)
        map_one' := hu
        map_zero' := map_zero f
        map_mul' := fun a b ↦ by rw [← map_mul]; simp
        map_add' := fun a b ↦ by rw [← map_add]; simp
        commutes' := fun k ↦ (hfst (algebraMap K (H × K) k)).trans (f.commutes k) }
    exact AlgHom.mem_fieldRange.mpr
      ⟨g.restrictNormal H z.1, (g.restrictNormal_commutes H z.1).trans (hfst z)⟩

/-- Every geometric point has finite joint orbit by `finite_orbit`. The field
generated by their integral coordinate values is exactly the given copy of `H`,
not merely a subextension. -/
theorem pointField_eq [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω] :
    IntermediateField.adjoin K {z : Ω | ∃ x : model K H →ₐ[𝓞 K] Ω, z ∈ Set.range x} =
      (IsScalarTower.toAlgHom K H Ω).fieldRange := by
  let e := genericFiber K H
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, r, rfl⟩
    let y := Algebra.TensorProduct.lift (Algebra.ofId K Ω) x (fun _ _ ↦ Commute.all _ _)
    have h := product_value K H Ω (y.comp e.symm.toAlgHom) (e (1 ⊗ₜ[𝓞 K] r))
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
    change x r ∈ (IsScalarTower.toAlgHom K H Ω).fieldRange
    simpa only [y, Algebra.TensorProduct.lift_tmul, map_one, one_mul] using h
  · let F := IntermediateField.adjoin K {z : Ω | ∃ x : model K H →ₐ[𝓞 K] Ω, z ∈ Set.range x}
    let f := (IsScalarTower.toAlgHom K H Ω).comp ((AlgHom.fst K H K).comp e.toAlgHom)
    have hf (w : K ⊗[𝓞 K] model K H) : f w ∈ F := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add]; exact F.add_mem hu hv
      | tmul k r =>
        have hr : f (1 ⊗ₜ[𝓞 K] r) ∈ F := IntermediateField.subset_adjoin K _
          ⟨(f.restrictScalars (𝓞 K)).comp Algebra.TensorProduct.includeRight, r, rfl⟩
        rw [show k ⊗ₜ[𝓞 K] r = k • ((1 : K) ⊗ₜ[𝓞 K] r) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Algebra.smul_def]
        exact F.mul_mem (F.algebraMap_mem k) hr
    intro z hz
    obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    have hmem := hf (e.symm (h, 0))
    simpa only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      AlgHom.fst_apply] using hmem

end NumberField

section Product

variable (K H Ω : Type*) [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] [Field Ω] [Algebra (𝓞 K) Ω]

/-- Finite joint orbit on the product of the order model and the projective
Chebyshev line. Only the line coordinate can have infinite orbit. -/
def ProductFiniteOrbit (x : model K H →ₐ[𝓞 K] Ω) (z : Option Ω) : Prop :=
  ∃ T : Set ((model K H →ₐ[𝓞 K] Ω) × Option Ω), T.Finite ∧ (x, z) ∈ T ∧
    ∀ y ∈ T, ∀ v : HeightOneSpectrum (𝓞 K),
      (y.1.comp (psi (𝓞 H) Gal(H/K) (modulus (𝓞 K) (𝓞 H)) v),
        ChebyshevLine.onLine (Nat.card (𝓞 K ⧸ v.asIdeal)) y.2) ∈ T

variable [IsAlgClosed Ω]

theorem productFiniteOrbit_iff (x : model K H →ₐ[𝓞 K] Ω) (z : Option Ω) :
    ProductFiniteOrbit K H Ω x z ↔ z = none ∨ ∃ t : Ω, IsOfFinOrder t ∧ z = some (t + t⁻¹) := by
  have hq : ∃ v : HeightOneSpectrum (𝓞 K), 1 < Nat.card (𝓞 K ⧸ v.asIdeal) := by
    obtain ⟨p, hp, hprime⟩ := Ring.not_isField_iff_exists_prime.mp
      (NumberField.RingOfIntegers.not_isField K)
    have : NeZero p := ⟨hp⟩
    let := Fintype.ofFinite (𝓞 K ⧸ p)
    refine ⟨⟨p, hprime, hp⟩, ?_⟩
    change 1 < Nat.card (𝓞 K ⧸ p)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rw [← ChebyshevLine.finiteOrbit_iff (q := fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (𝓞 K ⧸ v.asIdeal)) hq]
  constructor
  · rintro ⟨T, hT, hx, hs⟩
    refine ⟨Prod.snd '' T, hT.image _, Set.mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ v
    exact Set.mem_image_of_mem _ (hs y hy v)
  · rintro ⟨U, hU, hz, hs⟩
    obtain ⟨T, hT, hx, ht⟩ := finite_orbit Gal(H/K) x
    exact ⟨T ×ˢ U, hT.prod hU, ⟨hx, hz⟩, fun y hy v ↦ ⟨ht y.1 hy.1 v, hs y.2 hy.2 v⟩⟩

variable [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω] [IsScalarTower (𝓞 K) K Ω]

/-- The two factors realize exactly the compositum of `H` with the field
generated by the real cyclotomic traces. Infinity contributes no extra value. -/
theorem productPointField_eq :
    IntermediateField.adjoin K {z : Ω | ∃ x w, ProductFiniteOrbit K H Ω x w ∧
      (z ∈ Set.range x ∨ w = some z)} =
      (IsScalarTower.toAlgHom K H Ω).fieldRange ⊔
        IntermediateField.adjoin K {z : Ω | ∃ t : Ω, IsOfFinOrder t ∧ z = t + t⁻¹} := by
  rw [← pointField_eq K H Ω, ← IntermediateField.adjoin_union]
  congr 1
  ext z
  constructor
  · rintro ⟨x, w, hw, hx | rfl⟩
    · exact Or.inl ⟨x, hx⟩
    · obtain ⟨t, ht, he⟩ := ((productFiniteOrbit_iff K H Ω x _).mp hw).resolve_left
        (by simp)
      exact Or.inr ⟨t, ht, Option.some.inj he⟩
  · rintro (⟨x, hx⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨x, none, (productFiniteOrbit_iff K H Ω x none).mpr (Or.inl rfl), Or.inl hx⟩
    · let x : model K H →ₐ[𝓞 K] Ω := (Algebra.ofId (𝓞 K) Ω).comp (augmentation _)
      exact ⟨x, some (t + t⁻¹), (productFiniteOrbit_iff K H Ω x _).mpr
        (Or.inr ⟨t, ht, rfl⟩), Or.inr rfl⟩

end Product

end TorsionFields.Rigidity.ProperRealization
