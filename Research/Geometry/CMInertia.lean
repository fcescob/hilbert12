import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.TameInertia
import Lib.Shimura.AbelianScheme.DivisionCongruence
import Lib.Shimura.AbelianScheme.DivisionFixedField

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/PhysicalCMTameInertia.lean
and Lib/ClassField/Local/ArtinMap.lean. We use commutativity on a general division module
and kill the entire tower by adjoining one root of a uniformiser. -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Variety NumberField Filter
open scoped Topology IntermediateField

namespace TorsionFields.Geometry.CMModel

/-- A single root of a uniformiser suffices for all abelian representations with open
kernel and exponent prime to the residue characteristic. Frobenius forces the inertia
exponent to divide `w.q - 1`, independently of the original exponent. -/
private theorem exists_uniform_inertia_root {T : Type} [Field T] [NumberField T]
    [Algebra T Ω] [IsGalois T Ω] {w : FinPlace T} {A : ClosurePlace} (hw : IsPlaceOver A w) :
    ∃ y : Ω, ∀ {P : Type} [Monoid P] (f : Gal(Ω/T) →* P),
      (∀ᶠ g in 𝓝 1, f g = 1) → (∀ g h, Commute (f g) (f h)) →
      ∀ {m : ℕ}, A.valuation (m : Ω) = 1 → (∀ g, f g ^ m = 1) →
        ∀ g ∈ inertiaGroup Gal(Ω/T) A, g y = y → f g = 1 := by
  let D := decompGroup Gal(Ω/T) A
  have localGal := hw.isLocalGalois_decompGroup Gal(Ω/T)
  obtain ⟨π, _, hπ⟩ := hw.exists_uniformiser Gal(Ω/T)
  obtain ⟨φ, hφ⟩ := hw.exists_isFrob Gal(Ω/T)
  have frob : IsFrob A w.q (⟨φ, hφ.1⟩ : D) := hφ
  have hq : A.valuation ((w.q - 1 : ℕ) : Ω) = 1 := by
    rw [Nat.cast_sub w.one_lt_q.le, Nat.cast_one, A.valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_one]
    exact hw.valuation_q_lt_one
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T Ω π) (Nat.sub_pos_of_lt w.one_lt_q)
  refine ⟨y, ?_⟩
  intro P _ f near comm m hm expn g hg fixed
  let r := (f.domRestrict D).domRestrict (inertiaGroup D A)
  have ht : Tendsto (fun s : inertiaGroup D A ↦ s.val.val) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.subtype_val.tendsto 1
  have hopen : IsOpen (SetLike.coe r.ker) := Subgroup.isOpen_of_mem_nhds _ (ht.eventually near)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T Ω π)
    (Nat.pos_of_ne_zero (show m ≠ 0 from fun e ↦ by simp [e] at hm))
  have bound (s : inertiaGroup D A) : r s ^ (w.q - 1) = 1 := by
    let γ : Gal(Ω/T) := s.val.val
    have conj := localGal.map_conj_eq_pow_of_isFrob hπ hm hz r hopen (fun i ↦ expn i.val.val) s frob
    change f (φ * γ * φ⁻¹) = f γ ^ w.q at conj
    rw [map_mul, map_mul, (comm φ γ).eq, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one] at conj
    calc
      r s ^ (w.q - 1) = f γ ^ (w.q - 1) * (f γ * f γ⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, mul_one]; rfl
      _ = f γ ^ w.q * f γ⁻¹ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel w.one_lt_q.le]
      _ = 1 := by rw [← conj, ← map_mul, mul_inv_cancel, map_one]
  let s : inertiaGroup D A := ⟨⟨g, hg.1⟩, hg⟩
  exact localGal.stabilizer_le_ker_of_pow_eq_one hπ hq hy r hopen bound
    (show s ∈ MulAction.stabilizer (inertiaGroup D A) y from fixed)

/-- For any positive integer invertible at the chosen place, a single finite extension
kills inertia on its entire division tower, provided the geometric division actions
commute at every positive level. No integral model is assumed. -/
theorem division_potentially_unramified {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) [Algebra K Ω] [IsAlgClosure K Ω]
    (hcomm : ∀ m : ℕ, 0 < m → ∀ σ τ : Gal(Ω/K),
      Commute (divisionGalois (O := 𝓞 E) X m σ) (divisionGalois (O := 𝓞 E) X m τ))
    {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (unit : A.valuation (ℓ : Ω) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
        ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1 := by
  let f (m : ℕ) := divisionGalois (O := 𝓞 E) X m (L := Ω)
  have cont (m : ℕ) (hm : 0 < m) : ∀ᶠ σ in 𝓝 1, f m σ = 1 :=
    (division_embedding_and_open_kernel (O := 𝓞 E) (L := Ω) X dim m hm).choose_spec.2
  obtain ⟨T, fin, first⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (cont ℓ hℓ)
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K Ω := {}
  have : IsGalois T Ω := IsGalois.tower_top_of_isGalois K T Ω
  obtain ⟨w, hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hv.valuation_q_lt_one.ne
  obtain ⟨y, kills⟩ := exists_uniform_inertia_root hw
  let inc : Gal(Ω/T) →* Gal(Ω/K) := AlgEquiv.restrictScalarsHom K
  have hc : Continuous inc := (isOpenEmbedding_galois_restrict inc fun _ _ ↦ rfl).continuous
  have ht : Tendsto inc (𝓝 1) (𝓝 1) := by simpa only [map_one] using hc.tendsto 1
  have : FiniteDimensional K K⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
  let U := T ⊔ K⟮y⟯
  refine ⟨U, IntermediateField.finiteDimensional_sup _ _, fun σ hσ n ↦ ?_⟩
  let j := IntermediateField.inclusion (show T ≤ U from le_sup_left)
  let τ : Gal(Ω/T) := { σ.toRingEquiv with commutes' := fun x ↦ σ.commutes (j x) }
  exact kills ((f (ℓ ^ (n + 1))).comp inc) (ht.eventually (cont _ (pow_pos hℓ _)))
    (fun a b ↦ hcomm _ (pow_pos hℓ _) (inc a) (inc b))
    (m := ℓ ^ n) (by rw [Nat.cast_pow, map_pow, unit, one_pow])
    (fun a ↦ divisionGalois_pow_eq_one X (first (T.fixingSubgroupEquiv.symm a).2) n)
    τ hσ (σ.commutes ⟨y, (show K⟮y⟯ ≤ U from le_sup_right)
      (IntermediateField.mem_adjoin_simple_self K y)⟩)

#print axioms division_potentially_unramified

end TorsionFields.Geometry.CMModel
