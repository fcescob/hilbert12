import Lib.ClassField.Places.InertiaFieldResidue
import Lib.Shimura.AbelianScheme.DivisionFixedField
import Lib.Shimura.AbelianScheme.GenericOverlap
import Lib.Shimura.AbelianScheme.ProjectiveCMModelSpread
import Lib.Shimura.WeakNeron.Birational.ModelMaps

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/PhysicalCMProjectiveDescent,
PhysicalCMStrictLocal and PhysicalCMMarkedProlongation. Separate the inertia-field argument
from the weak Néron construction, without any restriction on the CM field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory New New.Variety New.ModelDescent
  NumberField IsLocalRing

namespace TorsionFields.Geometry.CMModel

private theorem exists_projective_finite_baseChange {K C O ι : Type} [Field K] [Field C] [Algebra K C]
    [CommRing O] [Finite ι] (A : Over (Spec (.of K))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    {p : (Over.map (specMap (algebraMap K C))).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ p) (L : LineBundle X.left ι) (emb : L.IsProjEmbedding X.hom)
    (M : Type) [Field M] [Algebra K M] [IsAlgClosed M] :
    ∃ F : IntermediateField K M, FiniteDimensional K F ∧
      let Y := (Over.pullback (specMap (algebraMap K F))).obj A
      ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  classical
  obtain ⟨S, _, B, _, _, _, q, N, _, hq, hN, _⟩ := exists_relative_projective_order_spread A X hp L emb
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.IsTorsionFree K (S ⧸ m) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap K (S ⧸ m)).injective
  have : FiniteDimensional K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  have : Algebra.IsAlgebraic K (S ⧸ m) := Algebra.IsAlgebraic.of_finite K (S ⧸ m)
  let j : S ⧸ m →ₐ[K] M := IsAlgClosed.lift
  let F := j.fieldRange
  let σ := j.equivFieldRange.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  let t := specMap σ.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj A
  let W := (Over.pullback t).obj B
  let hW := isGroupBaseChange_counit (O := O) (A := B) t
  obtain ⟨u, hu, _⟩ := compose_linear_base_changes (spMap_comp_eq σ.comp_algebraMap) hW hq
  obtain ⟨e, _, _⟩ := exists_linearIso_over_model (isGroupBaseChange_counit (O := O) (A := A) f) hu
  have he : IsPullback e.hom.left Y.hom W.hom (𝟙 (Spec (.of F))) :=
    .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  exact ⟨F, Module.Finite.equiv j.equivFieldRange.toLinearEquiv, _,
    (hN.of_isPullback hW.isPullback).of_isPullback he⟩

private theorem projective_of_inclusion {K M O ι : Type} [Field K] [Field M] [Algebra K M]
    [CommRing O] {D F : IntermediateField K M} (le : D ≤ F) (X : Over (Spec (.of K)))
    [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle ((Over.pullback (specMap (algebraMap K D))).obj X).left ι)
    (emb : L.IsProjEmbedding ((Over.pullback (specMap (algebraMap K D))).obj X).hom) :
    let Y := (Over.pullback (specMap (algebraMap K F))).obj X
    ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  let j := IntermediateField.inclusion le
  obtain ⟨u, hu, _⟩ := factor_linear_base_change (specMap j.toRingHom) (specMap (algebraMap K D))
    (spMap_comp_eq j.comp_algebraMap) (isGroupBaseChange_counit (O := O) (A := X) (specMap (algebraMap K F)))
  exact ⟨L.pull u.left, emb.of_isPullback hu.isPullback⟩

/-- The sections of the base change killed by `m` are the original `L`-rational division points. -/
theorem card_baseChange_torsion {K L O : Type} [Field K] [Field L] [Algebra K L] [CommRing O]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X] (m : ℕ) :
    Nat.card {x : 𝟙_ _ ⟶ (Over.pullback (specMap (algebraMap K L))).obj X // m • x = 0} =
      Nat.card (divisionPoints (O := O) X L m) := by
  let f := specMap (algebraMap K L)
  let Y := (Over.pullback f).obj X
  let e := (isGroupBaseChange_counit (O := O) (A := X) f).pointEquiv (T := 𝟙_ _)
  let i : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over (Spec (.of L)))) := Over.isoMk (Iso.refl _) (by simp)
  let a : (𝟙_ _ ⟶ Y) ≃+ (Over.mk f ⟶ X) := e.toAddEquiv.trans {
    toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ comp_add .. }
  exact Nat.card_congr (a.toEquiv.subtypeEquiv fun x ↦ by
    change m • x = 0 ↔ (m : O) • a x = 0
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, map_eq_zero_iff _ a.injective])

/-- A single finite extension gives projectivity and full torsion counts in the inertia field
for infinitely many levels prime to the residue characteristic. -/
theorem strictLocal_counts_of_unramified_division {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
    {ι : Type} [Finite ι] (L : LineBundle C.left ι) (emb : L.IsProjEmbedding C.hom)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom)
    [Algebra K Ω] [IsAlgClosure K Ω]
    (card : ∀ m : ℕ, 0 < m → Nat.card (divisionPoints (O := 𝓞 E) X Ω m) = m ^ (2 * g))
    {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (unram : ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      WeakNeron.SH V F ∧
      {m : ℕ | (m : ResidueField V) ≠ 0 ∧ Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} = m ^ (2 * g)}.Infinite ∧
      ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  obtain ⟨D, finD, L, emb⟩ := exists_projective_finite_baseChange X C hp L emb Ω
  let ℓ := v.q + 1
  have hℓ : 1 < ℓ := by have := v.one_lt_q; dsimp [ℓ]; omega
  have unit : A.valuation (ℓ : Ω) = 1 := by
    rw [show (ℓ : Ω) = v.q + 1 by simp [ℓ],
      A.valuation.map_add_eq_of_lt_right (by simpa using hv.valuation_q_lt_one), map_one]
  obtain ⟨T, finT, fixed⟩ := unram ℓ (by omega) unit
  let U := T ⊔ D
  have fin : FiniteDimensional K U := IntermediateField.finiteDimensional_sup _ _
  let H := inertiaGroup Gal(Ω/U) A
  let F := (IntermediateField.fixedField H).restrictScalars K
  let V := A.comap F.val.toRingHom
  have : NumberField U := NumberField.of_module_finite K U
  have : IsGalois K Ω := {}
  obtain ⟨w, hw⟩ := exists_isPlaceOver_of_val_ne_one U (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hv.valuation_q_lt_one.ne
  have hs : WeakNeron.SH V F := ⟨hw.isDiscreteValuationRing_inertiaField,
    henselianLocalRing_inertiaField (K := U) A, hw.isAlgClosed_residue_inertiaField, inferInstance⟩
  have hUF : U ≤ F := fun x hx ↦
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ σ.commutes (⟨x, hx⟩ : U)
  refine ⟨U, fin, hs, ?_, projective_of_inclusion (O := 𝓞 E)
    ((show D ≤ U from le_sup_right).trans hUF) X L emb⟩
  have inj : Function.Injective (fun n : ℕ ↦ ℓ ^ (n + 1)) := fun _ _ e ↦ by
    have := pow_right_injective₀ (by omega : 0 < ℓ) hℓ.ne' e
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  let m := ℓ ^ (n + 1)
  have hm : 0 < m := pow_pos (by omega : 0 < ℓ) _
  have bij : Function.Bijective (divisionMap (O := 𝓞 E) X F.val m) := by
    refine ⟨divisionMap_injective X F.val m, fun x ↦ (division_fixedField X dim U H m hm x).mp ?_⟩
    intro σ hσ
    let j := IntermediateField.inclusion (show T ≤ U from le_sup_left)
    let τ : Gal(Ω/T) := { σ.toRingEquiv with commutes' := fun t ↦ σ.commutes (j t) }
    exact LinearMap.congr_fun (fixed τ hσ n) x
  refine ⟨?_, (card_baseChange_torsion (O := 𝓞 E) (L := F) X m).trans
    ((Nat.card_congr (Equiv.ofBijective _ bij)).trans (card m hm))⟩
  change ((ℓ ^ (n + 1) : ℕ) : ResidueField V) ≠ 0
  rw [Nat.cast_pow]
  apply pow_ne_zero
  intro hz
  rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff] at hz
  have small := comap_apply_lt_one_iff.mp hz
  change A.valuation (F.val ((ℓ : V) : F)) < 1 at small
  simp [unit] at small

end TorsionFields.Geometry.CMModel
