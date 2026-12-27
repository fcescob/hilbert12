import Research.Geometry.Base
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.Flat.TorsionFree

/-! Proper flat models from finite invariant quotients. The structure map is flat,
not necessarily the projection. No hypothesis on the order of the group is needed. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open TauCeti.InvariantQuotient

universe u v
variable {X Y S : Scheme.{u}}

/-- The diagonal downstairs is the surjective image of the diagonal upstairs under
`q × q`. This argument does not require the quotient projection to be flat. -/
theorem isSeparated_of_comp_surjective (q : Y ⟶ X) (p : X ⟶ S)
    [Surjective q] [UniversallyClosed q] [IsSeparated (q ≫ p)] : IsSeparated p := by
  let qq := pullback.map (q ≫ p) (q ≫ p) p p q q (𝟙 S) (by simp) (by simp)
  have : UniversallyClosed qq := MorphismProperty.pullbackMap (P := @UniversallyClosed)
    (show UniversallyClosed q from inferInstance) (show UniversallyClosed q from inferInstance)
    (f' := p) (g' := p) rfl rfl
  have h : q ≫ pullback.diagonal p = pullback.diagonal (q ≫ p) ≫ qq := by
    apply pullback.hom_ext <;> simp [qq, pullback.map]
  have : UniversallyClosed (q ≫ pullback.diagonal p) := by rw [h]; infer_instance
  have : UniversallyClosed (pullback.diagonal p) := .of_comp_surjective q _
  exact ⟨.of_isPreimmersion _ (pullback.diagonal p).isClosedMap.isClosed_range⟩

/-- Finite surjections preserve dimension, even for empty or infinite-dimensional schemes. -/
theorem dim_eq_of_finite_surjective (q : Y ⟶ X) [IsFinite q] [Surjective q] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  have dim (T : Scheme.{u}) : topologicalKrullDim T = Order.krullDim T :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))
  rw [dim Y, dim X]
  refine le_antisymm (Order.krullDim_le_of_strictMono q ?_) ?_
  · intro a b hab
    have hs := (Scheme.le_iff_specializes.mp hab.le).map q.continuous
    refine lt_iff_le_not_ge.mpr ⟨hs, fun h ↦ ?_⟩
    have e : q a = q b := ((Scheme.le_iff_specializes.mp h).antisymm hs).eq
    exact hab.ne' ((q.isDiscrete_preimage_singleton (q b)).eq_of_specializes
      (Scheme.le_iff_specializes.mp hab.le) rfl e)
  · -- Every specialization chain below the image lifts below the chosen point.
    have lift (n : ℕ) (y : Y) (hy : Order.height y ≤ n) : Order.height (q y) ≤ n := by
      induction n generalizing y
      all_goals
        refine Order.height_le_coe_iff.mpr fun x hx ↦ ?_
        obtain ⟨z, hz, rfl⟩ := q.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hx.le)
        have hzy : z < y := lt_iff_le_not_ge.mpr
          ⟨hz, fun h ↦ hx.not_ge ((Scheme.le_iff_specializes.mp h).map q.continuous)⟩
        have h := Order.height_le_coe_iff.mp hy z hzy
      · exact (not_lt_of_ge (show 0 ≤ Order.height z from bot_le) h).elim
      · rename_i n ih
        rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at h ⊢
        exact ih z h
    rw [Order.krullDim_eq_iSup_height (α := X)]
    refine iSup_le fun x ↦ ?_
    obtain ⟨y, rfl⟩ := q.surjective x
    refine le_trans (WithBot.coe_le_coe.mpr ?_) (Order.height_le_krullDim y)
    cases e : Order.height y using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact lift n y e.le

/-- Lift a geometric point using a closed point of its nonempty fibre. -/
theorem exists_lift_of_surjective (q : Y ⟶ X) [Surjective q] [LocallyOfFiniteType q]
    {F : Type u} [Field F] [IsAlgClosed F] (x : Spec (.of F) ⟶ X) :
    ∃ y : Spec (.of F) ⟶ Y, y ≫ q = x := by
  let p := pullback.snd q x
  have : JacobsonSpace (pullback q x : Scheme) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, _⟩ := p.surjective default
  obtain ⟨w, _, hw⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨z, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  change IsClosed {w} at hw
  refine ⟨pointOfClosedPoint p w hw ≫ pullback.fst q x, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]

variable {G : Type v} [Group G] [Finite G] {σ : G →* Aut Y}

section StructureMap
variable {R : Type u} [CommRing R]

/-- For a source-local property, it suffices to descend through injective integral
ring maps. The charts of the glued quotient give precisely such maps. -/
private theorem desc_of_injective_integral (hσ : HasInvariantAffineCover σ)
    (π : Y ⟶ Spec (.of R)) (hπ : ∀ g, (σ g).hom ≫ π = π)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] (h : P π)
    (descend : ∀ {A B : CommRingCat.{u}} (i : A ⟶ B), Function.Injective i.hom →
      IsIntegralHom (Spec.map i) → ∀ φ : CommRingCat.of R ⟶ A,
        P (Spec.map i ≫ Spec.map φ) → P (Spec.map φ)) : P (desc σ π hπ) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (Scheme.IsLocallyDirected.openCover (chartDiagram σ))).mpr ?_
  intro U
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := FixedPoints.subring Γ(Y, U.val) G
  let i := CommRingCat.ofHom (algebraMap A Γ(Y, U.val))
  let f : Spec (.of A) ⟶ Spec (.of R) := chartι σ U ≫ desc σ π hπ
  change P f
  rw [← Spec.map_preimage f]
  have hi : Spec.map i = TauCeti.AffineInvariantQuotient.projection Γ(Y, U.val) G := rfl
  refine descend i Subtype.val_injective (by rw [hi]; infer_instance) _ ?_
  rw [Spec.map_preimage, hi]
  dsimp only [f]
  rw [← Category.assoc, ← fromSpec_projection hσ U, Category.assoc, projection_desc]
  exact IsZariskiLocalAtSource.comp h _

/-- Over a Dedekind domain each fixed subring is torsion-free as a submodule
of a flat algebra, hence flat, including at primes dividing the group order. -/
theorem flat_desc [IsDedekindDomain R] (hσ : HasInvariantAffineCover σ)
    (π : Y ⟶ Spec (.of R)) [Flat π] (hπ : ∀ g, (σ g).hom ≫ π = π) :
    Flat (desc σ π hπ) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  refine desc_of_injective_integral hσ π hπ (@Flat) inferInstance ?_
  intro A B i hi _ φ h
  rw [← Spec.map_comp, Flat.SpecMap_iff] at h
  rw [Flat.SpecMap_iff]
  let := φ.hom.toAlgebra
  let := i.hom.toAlgebra
  let := (φ ≫ i).hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat R B := h
  have : Module.IsTorsionFree R A := Function.Injective.moduleIsTorsionFree
    (IsScalarTower.toAlgHom R A B) hi (map_smul (IsScalarTower.toAlgHom R A B))
  exact inferInstanceAs (Module.Flat R A)

/-- Finite type descends by Artin–Tate on the invariant affine charts. -/
theorem locallyOfFiniteType_desc [IsNoetherianRing R] (hσ : HasInvariantAffineCover σ)
    (π : Y ⟶ Spec (.of R)) [LocallyOfFiniteType π] (hπ : ∀ g, (σ g).hom ≫ π = π) :
    LocallyOfFiniteType (desc σ π hπ) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  refine desc_of_injective_integral hσ π hπ (@LocallyOfFiniteType) inferInstance ?_
  intro A B i hi hint φ h
  have hfin : IsFinite (Spec.map i) := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨hint, locallyOfFiniteType_of_comp _ (Spec.map φ)⟩
  rw [IsFinite.SpecMap_iff] at hfin
  rw [← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  let := φ.hom.toAlgebra
  let := i.hom.toAlgebra
  let := (φ ≫ i).hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R B := h
  have : Module.Finite A B := hfin
  exact Algebra.FiniteType.mk (fg_of_fg_of_fg R A B Algebra.FiniteType.out Module.Finite.fg_top hi)

/-- Properness of an integral finite-group quotient over a noetherian affine base. -/
theorem isProper_desc [IsNoetherianRing R] (hσ : HasInvariantAffineCover σ)
    (π : Y ⟶ Spec (.of R)) [IsProper π] (hπ : ∀ g, (σ g).hom ≫ π = π) :
    IsProper (desc σ π hπ) := by
  have : IsProper (projection σ hσ ≫ desc σ π hπ) := by rw [projection_desc]; infer_instance
  exact (isProper_iff _).mpr ⟨isSeparated_of_comp_surjective (projection σ hσ) _,
    UniversallyClosed.of_comp_surjective (projection σ hσ) _, locallyOfFiniteType_desc hσ π hπ⟩

end StructureMap

/-- Dimension is unchanged after any base change. The base change need not itself
be a quotient by the base-changed action. -/
theorem dim_pullback_desc (hσ : HasInvariantAffineCover σ) (π : Y ⟶ S)
    [LocallyOfFiniteType π] (hπ : ∀ g, (σ g).hom ≫ π = π) (i : X ⟶ S) :
    topologicalKrullDim (pullback (desc σ π hπ) i : Scheme) =
      topologicalKrullDim (pullback π i : Scheme) := by
  have := isFinite_projection_of_locallyOfFiniteType hσ π hπ
  let e := pullbackRightPullbackFstIso (desc σ π hπ) i (projection σ hσ)
  rw [← dim_eq_of_finite_surjective (pullback.snd (projection σ hσ)
      (pullback.fst (desc σ π hπ) i)),
    IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  exact congrArg (fun p : Y ⟶ S ↦ topologicalKrullDim (pullback p i : Scheme))
    (projection_desc hσ π hπ)

/-- Lift a geometric point of the quotient over the same base point. -/
theorem exists_lift_projection (hσ : HasInvariantAffineCover σ) (π : Y ⟶ S)
    [LocallyOfFiniteType π] (hπ : ∀ g, (σ g).hom ≫ π = π)
    {F : Type u} [Field F] [IsAlgClosed F] (x : Spec (.of F) ⟶ quotient σ) :
    ∃ y : Spec (.of F) ⟶ Y, y ≫ projection σ hσ = x ∧ y ≫ π = x ≫ desc σ π hπ := by
  have := isFinite_projection_of_locallyOfFiniteType hσ π hπ
  obtain ⟨y, rfl⟩ := exists_lift_of_surjective (projection σ hσ) x
  exact ⟨y, rfl, by rw [Category.assoc, projection_desc]⟩

/-- Geometric fibres on field-valued points are exactly the orbits. -/
theorem projection_eq_iff (hσ : HasInvariantAffineCover σ) {F : Type u} [Field F]
    (x y : Spec (.of F) ⟶ Y) :
    x ≫ projection σ hσ = y ≫ projection σ hσ ↔ ∃ g, x ≫ (σ g).hom = y := by
  refine ⟨exists_comp_eq_of_comp_projection_eq hσ, ?_⟩
  rintro ⟨g, rfl⟩
  rw [Category.assoc, asIso_hom_projection]

section Endomorphisms
variable (hσ : HasInvariantAffineCover σ) (f : Y ⟶ Y)
    (hf : ∀ a, (σ a).hom ≫ f ≫ projection σ hσ = f ≫ projection σ hσ)

/-- An endomorphism need only preserve orbits scheme-theoretically. In particular
it can commute with the action up to a change of group element. -/
def descEnd : quotient σ ⟶ quotient σ := desc σ (f ≫ projection σ hσ) hf

@[reassoc (attr := simp)]
theorem projection_descEnd : projection σ hσ ≫ descEnd hσ f hf = f ≫ projection σ hσ :=
  projection_desc hσ _ _

theorem descEnd_over (π : Y ⟶ S) (hπ : ∀ a, (σ a).hom ≫ π = π) (h : f ≫ π = π) :
    descEnd hσ f hf ≫ desc σ π hπ = desc σ π hπ := by
  apply TauCeti.InvariantQuotient.hom_ext hσ
  rw [projection_descEnd_assoc, projection_desc, h]

theorem descEnd_eq_iff (g : Y ⟶ Y)
    (hg : ∀ a, (σ a).hom ≫ g ≫ projection σ hσ = g ≫ projection σ hσ) :
    descEnd hσ f hf = descEnd hσ g hg ↔ f ≫ projection σ hσ = g ≫ projection σ hσ := by
  rw [← cancel_epi (projection σ hσ), projection_descEnd, projection_descEnd]

theorem descEnd_commute_iff (g : Y ⟶ Y)
    (hg : ∀ a, (σ a).hom ≫ g ≫ projection σ hσ = g ≫ projection σ hσ) :
    descEnd hσ f hf ≫ descEnd hσ g hg = descEnd hσ g hg ≫ descEnd hσ f hf ↔
      f ≫ g ≫ projection σ hσ = g ≫ f ≫ projection σ hσ := by
  rw [← cancel_epi (projection σ hσ), projection_descEnd_assoc, projection_descEnd,
    projection_descEnd_assoc, projection_descEnd]

end Endomorphisms

section Model
variable {K : Type} [Field K] [NumberField K] {Z : Scheme.{0}} {τ : G →* Aut Z}
    (hτ : HasInvariantAffineCover τ) (π : Z ⟶ Base K) [IsProper π] [Flat π]
    (hπ : ∀ a, (τ a).hom ≫ π = π) (f : Id K → (Z ⟶ Z))
    (hf : ∀ b a, (τ a).hom ≫ f b ≫ projection τ hτ = f b ≫ projection τ hτ)
    (over : ∀ b, f b ≫ π = π) (one : f 1 ≫ projection τ hτ = projection τ hτ)
    (mul : ∀ a b, f (a * b) ≫ projection τ hτ = f a ≫ f b ≫ projection τ hτ)
    (frob : ∀ v, FrobeniusAt (desc τ π hπ) (descEnd hτ (f (primeId v)) (hf _)) v)

/-- Assemble a model when the ideal laws hold modulo the finite group and the
scheme-theoretic Frobenius identities on the quotient have been proved. -/
def quotientModel : Model K := by
  have := isProper_desc hτ π hπ
  exact { X := quotient τ
          π := desc τ π hπ
          flat := flat_desc hτ π hπ
          ψ := fun a ↦ descEnd hτ (f a) (hf a)
          over := fun a ↦ descEnd_over hτ (f a) (hf a) π hπ (over a)
          one := by
            apply TauCeti.InvariantQuotient.hom_ext hτ
            rw [projection_descEnd, one, Category.comp_id]
          mul := fun a b ↦ by
            apply TauCeti.InvariantQuotient.hom_ext hτ
            rw [projection_descEnd, mul, projection_descEnd_assoc, projection_descEnd]
          frobenius := frob }

theorem quotientModel_dim :
    (quotientModel hτ π hπ f hf over one mul frob).dim =
      topologicalKrullDim (pullback π (genericMap K K) : Scheme) :=
  dim_pullback_desc hτ π hπ (genericMap K K)

end Model

#print axioms flat_desc
#print axioms locallyOfFiniteType_desc
#print axioms isProper_desc
#print axioms dim_pullback_desc
#print axioms exists_lift_projection
#print axioms projection_eq_iff
#print axioms descEnd_eq_iff
#print axioms descEnd_commute_iff
#print axioms quotientModel
#print axioms quotientModel_dim

end TorsionFields.Geometry.CMModel
