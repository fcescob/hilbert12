import Lib.Adelic.Adeles.Basic
import Lib.Shimura.AbelianScheme.CMGeometricDivision
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.QuotSMulTop

/-
Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/{CMPhysicalDivisionAction,
PhysicalCMDivisionGalois,PhysicalCMInertiaField}.lean. We allow any CM type and any invertible
period ideal, and trivialize the reduced ideal over the finite quotient of the order.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Variety NumberField Filter
open scoped Pointwise Topology nonZeroDivisors TensorProduct

namespace TorsionFields.Geometry.CMModel

section BaseChange

variable {K : IntermediateField ℚ ℂ} {O : Type} [CommRing O]
  {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
  {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj O C]
  {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X}

/-- The order-linear Cartesian marking identifies complex torsion with scheme-valued points. -/
def divisionEquiv_of_complex_fibre (hp : IsGroupBaseChange (R := O) _ π) (m : ℕ) :
    Submodule.torsionBy O (ComplexPoint C) (m : O) ≃ₗ[O] divisionPoints X ℂ m := by
  let σ := K.val.toRingHom
  let i : Over.mk (specMap σ) ≅ (Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let b : ((Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X) ≃ₗ[O]
      (Over.mk (specMap σ) ⟶ X) :=
    { toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let e : ComplexPoint C ≃ₗ[O] (Over.mk (specMap (algebraMap K ℂ)) ⟶ X) := hp.pointEquiv.trans b
  refine e.ofSubmodules _ _ ?_
  ext x
  rw [Submodule.mem_map_equiv, Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff,
    ← map_smul, map_eq_zero_iff _ e.symm.injective]

/-- Count geometric division points using the dimension of any uniformising vector space. -/
theorem card_geometric_division_of_uniformisation [NumberField K]
    (hp : IsGroupBaseChange (R := O) _ π) {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    Nat.card (divisionPoints (O := O) X L m) = m ^ (2 * g) := by
  obtain ⟨j, bij, _⟩ := division_embedding_and_open_kernel (L := L) (O := O) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans (divisionEquiv_of_complex_fibre hp m).symm
  let d : Submodule.torsionBy O (ComplexPoint C) (m : O) ≃ {x : ComplexPoint C // m • x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      change (m : O) • x = 0 ↔ m • x = 0
      rw [Nat.cast_smul_eq_nsmul]
  rw [Nat.card_congr (e.toEquiv.trans d), u.card_torsion hm.ne', rank, Nat.mul_comm]

end BaseChange

/-- An invertible module reduced modulo a nonzero element becomes free of rank one:
the quotient ring is finite, hence semilocal and has trivial Picard group. -/
theorem reducedInvertible_equiv {O : Type} [CommRing O] [Ring.HasFiniteQuotients O]
    (I : Type) [AddCommGroup I] [Module O I] [Module.Invertible O I] (r : O) (hr : r ≠ 0) :
    Nonempty (QuotSMulTop r I ≃ₗ[O] (O ⧸ Ideal.span {r})) := by
  let Q := O ⧸ Ideal.span {r}
  have : Finite Q := Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hr)
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free Q (Q ⊗[O] I))
  exact ⟨(QuotSMulTop.equivQuotTensor r I).trans (e.restrictScalars O)⟩

private theorem cyclic_of_quotient_equiv {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    {J : Ideal O} (e : (O ⧸ J) ≃ₗ[O] M) : ∃ x : M, ∀ y, ∃ a : O, a • x = y := by
  refine ⟨e 1, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨a, ?_⟩
  rw [← map_smul, Algebra.smul_def, mul_one]
  rfl

/-- Every order-linear endomorphism of a cyclic module is scalar. -/
theorem scalar_of_cyclic {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (cyclic : ∃ x : M, ∀ y, ∃ a : O, a • x = y) (f : Module.End O M) :
    ∃ c : O, ∀ x, f x = c • x := by
  obtain ⟨x, gen⟩ := cyclic
  obtain ⟨c, hc⟩ := gen (f x)
  refine ⟨c, fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := gen y
  rw [map_smul, ← hc, smul_comm]

/-- Cyclic geometric division gives a commuting Galois action with open kernel. -/
theorem division_galois_of_cyclic {K : IntermediateField ℚ ℂ} [NumberField K]
    {O : Type} [CommRing O] {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m)
    (cyclic : ∃ x : divisionPoints (O := O) X L m, ∀ y, ∃ a : O, a • x = y) :
    (∀ σ τ : Gal(L/K), Commute (divisionGalois (O := O) X m σ) (divisionGalois X m τ)) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := O) X m σ = 1) := by
  obtain ⟨_, _, cont⟩ := division_embedding_and_open_kernel (L := L) (O := O) X dim m hm
  refine ⟨fun σ τ ↦ ?_, cont⟩
  obtain ⟨a, ha⟩ := scalar_of_cyclic cyclic (divisionGalois X m σ)
  apply LinearMap.ext
  intro x
  change divisionGalois X m σ (divisionGalois X m τ x) = divisionGalois X m τ (divisionGalois X m σ x)
  rw [ha, ha, map_smul]

section Periods

variable {E : Type} [Field E] [CMType E]
  {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]

/-- Exponentiating the periods divided by `m` identifies `I / mI` with complex division. -/
theorem complexDivision_equiv_period_ideal
    (u : Uniformisation C (InfinitePlace E × Unit → ℂ))
    (action : ∀ (a : 𝓞 E) z, u.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • u.expMap z)
    (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (lattice : ∀ w, w ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), w = fun j ↦ Φ j.1 a)
    (m : ℕ) (hm : 0 < m) :
    Nonempty (QuotSMulTop (m : 𝓞 E) (I : Submodule (𝓞 E) E) ≃ₗ[𝓞 E]
      Submodule.torsionBy (𝓞 E) (ComplexPoint C) (m : 𝓞 E)) := by
  let J := (I : Submodule (𝓞 E) E)
  let V := InfinitePlace E × Unit → ℂ
  let β (x : J) : V := fun j ↦ Φ j.1 (x : E)
  have βinj : Function.Injective β := by
    intro x y h
    let v := Classical.arbitrary (InfinitePlace E)
    exact Subtype.ext ((Φ v).injective (congrFun h (v, ())))
  have mem (z : V) : z ∈ u.lattice ↔ ∃ x : J, β x = z := by
    rw [lattice]
    exact ⟨fun ⟨a, ha, e⟩ ↦ ⟨⟨a, ha⟩, e.symm⟩, fun ⟨x, e⟩ ↦ ⟨x, x.property, e.symm⟩⟩
  have nz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let t (x : J) : V := (m : ℂ)⁻¹ • β x
  have mt (x : J) : m • t x = β x := by
    simp only [t, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ nz, one_smul]
  let f : J →ₗ[𝓞 E] Submodule.torsionBy (𝓞 E) (ComplexPoint C) (m : 𝓞 E) := {
    toFun := fun x ↦ ⟨u.expMap (t x), by
      change (m : 𝓞 E) • u.expMap (t x) = 0
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, mt, ← u.eq_zero_iff]
      exact (mem _).mpr ⟨x, rfl⟩⟩
    map_add' := fun x y ↦ Subtype.ext (by
      have add : β (x + y) = β x + β y := funext fun j ↦ map_add (Φ j.1) _ _
      change u.expMap ((m : ℂ)⁻¹ • β (x + y)) = _
      rw [add, smul_add, map_add]; rfl)
    map_smul' := fun a x ↦ Subtype.ext (by
      change u.expMap (t (a • x)) = a • u.expMap (t x)
      rw [← action]
      congr 1
      funext j
      change (m : ℂ)⁻¹ * Φ j.1 ((a : E) * (x : E)) = Φ j.1 (a : E) * ((m : ℂ)⁻¹ * Φ j.1 x)
      rw [map_mul, mul_left_comm]) }
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := u.surjective x.1
    have h : u.expMap (m • z) = 0 := by
      rw [map_nsmul, hz, ← Nat.cast_smul_eq_nsmul (𝓞 E)]
      exact x.property
    obtain ⟨a, ha⟩ := (mem _).mp ((u.eq_zero_iff _).mpr h)
    exact ⟨a, Subtype.ext (show u.expMap ((m : ℂ)⁻¹ • β a) = x.1 by
      rw [ha, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ nz, one_smul, hz])⟩
  have ker : LinearMap.ker f = (m : 𝓞 E) • (⊤ : Submodule (𝓞 E) J) := by
    ext x
    constructor
    · intro hx
      have hx' : u.expMap (t x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      obtain ⟨y, hy⟩ := (mem _).mp ((u.eq_zero_iff _).mpr hx')
      refine ⟨y, Submodule.mem_top, βinj ?_⟩
      calc
        β ((m : 𝓞 E) • y) = m • β y := by
          rw [Nat.cast_smul_eq_nsmul]
          exact funext fun j ↦ map_nsmul (Φ j.1) _ _
        _ = β x := by rw [hy, mt]
    · rintro ⟨y, _, rfl⟩
      change f ((m : 𝓞 E) • y) = 0
      rw [map_smul]
      exact Subtype.ext (f y).property
  exact ⟨(Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective surj)⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
  {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X}
  (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
  (u : Uniformisation C (InfinitePlace E × Unit → ℂ))
  (action : ∀ (a : 𝓞 E) z, u.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • u.expMap z)
  (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
  (idealLattice : ∀ w, w ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), w = fun j ↦ Φ j.1 a)
  (lattice : ∀ w, w ∈ u.lattice ↔ ∃ a : 𝓞 E, w = fun j ↦ Φ j.1 (a : E))
  {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom)
  (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m)

include hp action dim hm

section IdealPeriods

include idealLattice

/-- At every positive level the geometric division module is free of rank one modulo `m`,
even for a nonprincipal period ideal and at primes dividing its denominator. -/
theorem division_equiv_of_ideal_uniformisation :
    Nonempty ((𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) ≃ₗ[𝓞 E] divisionPoints X L m) := by
  let J := (I : Submodule (𝓞 E) E)
  let _ : Module.Invertible (𝓞 E) J :=
    inferInstanceAs (Module.Invertible _ (Units.map (FractionalIdeal.coeSubmoduleHom _ _).toMonoidHom I))
  obtain ⟨r⟩ := reducedInvertible_equiv J (m : 𝓞 E) (Nat.cast_ne_zero.mpr hm.ne')
  obtain ⟨e⟩ := complexDivision_equiv_period_ideal u action I idealLattice m hm
  obtain ⟨_, bij, _⟩ := division_embedding_and_open_kernel (L := L) (O := 𝓞 E) X dim m hm
  exact ⟨r.symm.trans (e.trans ((divisionEquiv_of_complex_fibre hp m).trans
    (LinearEquiv.ofBijective _ bij).symm))⟩

theorem division_cyclic_of_ideal_uniformisation :
    ∃ x : divisionPoints (O := 𝓞 E) X L m, ∀ y, ∃ a : 𝓞 E, a • x = y := by
  obtain ⟨e⟩ := division_equiv_of_ideal_uniformisation hp u action I idealLattice dim L m hm
  exact cyclic_of_quotient_equiv e

theorem division_galois_of_ideal_uniformisation :
    (∀ σ τ : Gal(L/K), Commute (divisionGalois (O := 𝓞 E) X m σ) (divisionGalois X m τ)) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 E) X m σ = 1) :=
  division_galois_of_cyclic dim L m hm
    (division_cyclic_of_ideal_uniformisation hp u action I idealLattice dim L m hm)

end IdealPeriods

include lattice

/-- The integral period lattice is the special case `I = 1`. -/
theorem division_equiv_of_uniformisation :
    Nonempty ((𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) ≃ₗ[𝓞 E] divisionPoints X L m) := by
  refine division_equiv_of_ideal_uniformisation hp u action 1 ?_ dim L m hm
  intro w
  rw [lattice, Units.val_one]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (FractionalIdeal.mem_one_iff _).mpr ⟨a, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hx
    exact ⟨a, rfl⟩

theorem division_cyclic_of_uniformisation :
    ∃ x : divisionPoints (O := 𝓞 E) X L m, ∀ y, ∃ a : 𝓞 E, a • x = y := by
  obtain ⟨e⟩ := division_equiv_of_uniformisation hp u action lattice dim L m hm
  exact cyclic_of_quotient_equiv e

theorem division_galois_of_uniformisation :
    (∀ σ τ : Gal(L/K), Commute (divisionGalois (O := 𝓞 E) X m σ) (divisionGalois X m τ)) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 E) X m σ = 1) :=
  division_galois_of_cyclic dim L m hm
    (division_cyclic_of_uniformisation hp u action lattice dim L m hm)

end Periods

end TorsionFields.Geometry.CMModel
