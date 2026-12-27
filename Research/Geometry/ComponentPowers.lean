import Research.Geometry.UniformReturns
import Research.Geometry.CofiniteComparisonLocal
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Simultaneous powers on components and prime operators on the whole model. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Filter
open StableImage

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

section Components

variable {X : Scheme.{0}} {S : Set X}

lemma closure_mem_componentsIn_of_genericPoint (hS : IsClosed S)
    {x : S} (hx : x ∈ genericPoints S) : closure {x.val} ∈ componentsIn S := by
  refine ⟨closure {x}, hx, ?_⟩
  rw [← hS.isClosedEmbedding_subtypeVal.isClosedMap.closure_image_eq_of_continuous
    continuous_subtype_val, Set.image_singleton]

lemma closure_mem_componentsIn_of_mem (hS : IsClosed S) {x : X} (hx : x ∈ genericPoints X)
    (h : x ∈ S) : closure {x} ∈ componentsIn S := by
  obtain ⟨C, hC, hmem⟩ := exists_component h
  have hsub : closure {x} ⊆ C :=
    closure_minimal (Set.singleton_subset_iff.mpr hmem) (component_closed hS hC)
  have hmax := (show closure {x} ∈ irreducibleComponents X from hx).2
    (component_irreducible hC) hsub
  rw [Set.Subset.antisymm hsub hmax]
  exact hC

variable {L : Type} [Field L] [Algebra K L]

/-- The factorial bound depends only on the finite set of components, not the operator. -/
lemma geometricEnd_pow_fixes_of_permutes {A : Set (Set (Y.geometricFiber L))} (hA : A.Finite)
    {a : Id K} (ha : Set.BijOn (Set.image (Y.geometricEnd L a)) A A)
    {x : Y.geometricFiber L} (hx : closure {x} ∈ A) :
    Y.geometricEnd L (a ^ (Nat.card A).factorial) x = x := by
  let : Fintype A := hA.fintype
  let f : A → A := ha.mapsTo.restrict _ _ _
  have he : f^[(Nat.card A).factorial] = id := by
    rw [Nat.card_eq_fintype_card]
    exact Function.injective_iff_iterate_factorial_card_eq_id.mp ha.bijective.1
  have him (n : ℕ) : Y.geometricEnd L (a ^ n) '' closure {x} = (f^[n] ⟨_, hx⟩).val := by
    induction n with
    | zero =>
      rw [pow_zero, geometricEnd, Y.baseEnd_one]
      exact Set.image_id _
    | succ n ih =>
      rw [pow_succ, Y.geometricEnd_mul, Function.iterate_succ_apply']
      change _ = Y.geometricEnd L a '' (f^[n] ⟨_, hx⟩).val
      rw [← ih, Set.image_image]
      rfl
  have hη : IsGenericPoint x (closure {x}) := rfl
  have h := hη.image (Y.geometricEnd L (a ^ (Nat.card A).factorial)).continuous
  rw [him, he] at h
  exact (show IsGenericPoint _ (closure (closure {x})) from h).eq (by rw [closure_closure]; exact hη)

variable [IsProper Y.π]

theorem exists_stableImage_exponent (L : Type) [Field L] [Algebra K L] :
    ∃ M : ℕ, 0 < M ∧ ∀ x : Y.geometricFiber L, closure {x} ∈ componentsIn (Y.stableImage L) →
      ∀ a : Id K, Y.geometricEnd L (a ^ M) x = x := by
  have := Y.geometricFiber_noetherian L
  exact ⟨_, Nat.factorial_pos _, fun _ hx a ↦ Y.geometricEnd_pow_fixes_of_permutes
    (finite_componentsIn _) (Y.stableImage_permutes L a) hx⟩

theorem exists_stableImage_genericPoints_exponent (L : Type) [Field L] [Algebra K L] :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ genericPoints (Y.stableImage L),
      ∀ a : Id K, Y.geometricEnd L (a ^ M) x.val = x.val := by
  obtain ⟨M, hM, h⟩ := Y.exists_stableImage_exponent L
  exact ⟨M, hM, fun x hx ↦ h x.val (closure_mem_componentsIn_of_genericPoint
    (Y.stableImage_closed L) hx)⟩

/-- One dense affine open in any prescribed neighborhood works for every return ideal. -/
theorem uniform_etale_stableComponent [NumberField L] {x : Y.geometricFiber L}
    (hx : closure {x} ∈ componentsIn (Y.stableImage L))
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ W : (Y.normalComponent x).Opens, W ≤ V ∧ Dense (W : Set (Y.normalComponent x)) ∧
      IsAffineOpen W ∧ ∀ (a : Id K) (ha : Y.geometricEnd L a x = x), Etale (Y.normalReturn ha ∣_ W) := by
  obtain ⟨M, hM, h⟩ := Y.exists_stableImage_exponent L
  exact Y.uniform_etale_returns hM (h x hx) V

end Components

section Prime

/-- A strict specialization along the orbit would keep descending: on the
quasi-finite locus two comparable points in the same fiber coincide. -/
private lemma fixed_of_specializes_fixed {X : Scheme.{0}} [NoetherianSpace X]
    (f : X ⟶ X) [LocallyOfFiniteType f] {z : X} (hz : f z = z) (hq : f.QuasiFiniteAt z)
    (x : X) (hx : x ⤳ z) (hs : x ⤳ f x) : f x = x := by
  let c (y : X) : Closeds X := ⟨closure {y}, isClosed_closure⟩
  have hw : WellFounded (fun a b : X ↦ c a < c b) := InvImage.wf c wellFounded_lt
  induction x using hw.induction with
  | h x ih =>
    by_contra hne
    have hlt : c (f x) < c x := lt_of_le_of_ne hs.closure_subset fun he ↦
      hne (IsGenericPoint.eq (show IsGenericPoint (f x) (closure {x}) from
        congrArg SetLike.coe he) rfl)
    have hy : f x ⤳ z := by simpa only [hz] using hx.map f.continuous
    have e := ih (f x) hlt hy (hs.map f.continuous)
    let U := f.quasiFiniteLocus
    let a : U := ⟨x, hx.mem_open U.isOpen hq⟩
    let b : U := ⟨f x, hy.mem_open U.isOpen hq⟩
    have hab : a ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
    have hd := (U.ι ≫ f).isDiscrete_preimage_singleton (f x)
    exact hne (congrArg Subtype.val (hd.eq_of_specializes hab rfl e)).symm

/-- A nonempty open of the flat model meets the special fiber at almost every place. -/
lemma eventually_meets_open {U : Set Y.X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ᶠ v : Place K in cofinite, ∃ z ∈ U, Y.π z = ⟨v.asIdeal, inferInstance⟩ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem Y.π hx) (Y.π.isOpenMap _ hU)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hr (Y.π x).asIdeal.zero_mem
  filter_upwards [PlaceLocal.eventually_avoid r hr0] with v hv
  exact hsub (show (⟨v.asIdeal, inferInstance⟩ : Base K) ∈ PrimeSpectrum.basicOpen r from hv)

variable [IsProper Y.π]

/-- Each component contains a nonempty open. A special-fiber point in that
open is fixed by the prime operator, forcing the generic point to return. -/
theorem eventually_prime_fixes_genericPoints :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ genericPoints Y.X, Y.ψ (primeId v) x = x := by
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have : NoetherianSpace Y.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  apply (eventually_all_finite (genericPoints.finite NoetherianSpace.finite_irreducibleComponents)).mpr
  intro x hx
  obtain ⟨U, hU, hne, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure {x}) hx
  filter_upwards [Y.eventually_meets_open hU hne] with v hv
  obtain ⟨z, hz, hπ⟩ := hv
  have : IsProper (Y.ψ (primeId v) ≫ Y.π) := by rw [Y.over]; infer_instance
  have : IsProper (Y.ψ (primeId v)) := .of_comp _ Y.π
  have he := (Y.frobenius v).apply_eq hπ
  have hs := specializes_iff_mem_closure.mpr (hsub hz)
  refine fixed_of_specializes_fixed _ he ((Y.frobenius v).quasiFiniteAt (Y.over _) hπ) x hs ?_
  exact specializes_iff_mem_closure.mpr (hsub ((hs.map (Y.ψ (primeId v)).continuous).mem_open hU
    (he.symm ▸ hz)))

/-- Surjectivity holds on the integral model itself, before extension of scalars. -/
theorem eventually_prime_surjective :
    ∀ᶠ v : Place K in cofinite, Function.Surjective (Y.ψ (primeId v)) := by
  filter_upwards [Y.eventually_prime_fixes_genericPoints] with v hv
  have : IsProper (Y.ψ (primeId v) ≫ Y.π) := by rw [Y.over]; infer_instance
  have : IsProper (Y.ψ (primeId v)) := .of_comp _ Y.π
  have h : genericPoints Y.X ⊆ Set.range (Y.ψ (primeId v)) := fun x hx ↦ ⟨x, hv x hx⟩
  have hc := closure_minimal h (Y.ψ (primeId v)).isClosedMap.isClosed_range
  rw [genericPoints.closure] at hc
  exact fun x ↦ hc (Set.mem_univ x)

theorem eventually_geometricEnd_surjective (L : Type) [Field L] [Algebra K L] :
    ∀ᶠ v : Place K in cofinite, Function.Surjective (Y.geometricEnd L (primeId v)) := by
  filter_upwards [Y.eventually_prime_surjective] with v hv
  rw [← Set.range_eq_univ, geometricEnd, Y.range_baseEnd, Set.range_eq_univ.mpr hv,
    Set.preimage_univ]

/-- A single exponent and a single finite exceptional set for all components,
including those omitted by the stable image. -/
theorem exists_eventually_prime_exponent (L : Type) [Field L] [Algebra K L] :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ v : Place K in cofinite, ∀ x ∈ genericPoints (Y.geometricFiber L),
      Y.geometricEnd L (primeId v ^ M) x = x := by
  have := Y.geometricFiber_noetherian L
  let S : Set (Y.geometricFiber L) := Set.univ
  refine ⟨(Nat.card (componentsIn S)).factorial, Nat.factorial_pos _, ?_⟩
  filter_upwards [Y.eventually_geometricEnd_surjective L] with v hv x hx
  have := Y.isFinite_geometricEnd L (primeId v)
  have he : Y.geometricEnd L (primeId v) '' S = S := by
    rw [show S = Set.univ from rfl, Set.image_univ, Set.range_eq_univ.mpr hv]
  exact Y.geometricEnd_pow_fixes_of_permutes (finite_componentsIn S)
    (permutes_components _ isClosed_univ he)
    (closure_mem_componentsIn_of_mem isClosed_univ hx (Set.mem_univ x))

end Prime

#print axioms exists_stableImage_genericPoints_exponent
#print axioms uniform_etale_stableComponent
#print axioms eventually_prime_surjective
#print axioms exists_eventually_prime_exponent
end TorsionFields.Geometry.Model
