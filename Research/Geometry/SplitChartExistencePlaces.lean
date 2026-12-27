import Research.Geometry.SplitPlaceTransport
import Research.Geometry.CofiniteComparison
import Research.Geometry.ReturnComparisonLocal

/-! Simultaneous spreading in an open and Frobenius fixation for all embeddings
of a point field into the rational `p`-adic field, outside finitely many `p`. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter ReturnComparison

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {p : ℕ} [Fact p.Prime]

namespace SplitPlaceTransport

theorem norm_center (ι : D →+* ℚ_[p]) : norm (center ι) = p := by
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, norm] using absNorm_center ι

/-- The excluded rational primes are bounded by the norms of the exceptional places. -/
theorem eventually_center {T : Place D → Prop} (h : ∀ᶠ w in cofinite, T w) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]), T (center ι) := by
  obtain ⟨N, hN⟩ := ((eventually_cofinite.mp h).image norm).bddAbove
  filter_upwards [eventually_gt_atTop N] with p hp _ ι
  by_contra ht
  exact hp.not_ge (hN ⟨center ι, ht, norm_center ι⟩)

/-- The map on the local integers at the center of the embedding. -/
def localMap (ι : D →+* ℚ_[p]) : PlaceLocal.Local (center ι) →+* ℤ_[p] :=
  IsLocalization.lift (M := (center ι).asIdeal.primeCompl) (g := integerMap ι) fun a ↦ by
    rw [← notMem_maximalIdeal, ← Ideal.mem_comap, comap_integerMap]
    exact a.property

theorem localMap_algebraMap (ι : D →+* ℚ_[p]) (a : 𝓞 D) :
    localMap ι (algebraMap (𝓞 D) (PlaceLocal.Local (center ι)) a) = integerMap ι a :=
  IsLocalization.lift_eq _ _

theorem localMap_generic (ι : D →+* ℚ_[p]) :
    (algebraMap ℤ_[p] ℚ_[p]).comp (localMap ι) = ι.comp (PlaceLocal.incl (center ι)) := by
  apply IsLocalization.ringHom_ext (center ι).asIdeal.primeCompl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, localMap_algebraMap, PlaceLocal.incl_algebraMap]
  rfl

variable [Algebra K D]

theorem localMap_base (ι : D →+* ℚ_[p]) :
    (localMap ι).comp (PlaceLocal.base K (center ι)) = integerMap (ι.comp (algebraMap K D)) :=
  RingHom.ext fun a ↦ localMap_algebraMap ι (algebraMap (𝓞 K) (𝓞 D) a)

/-- Both centers have residue field the prime field. In the comparison theorem
one may take the identity Frobenius, even when `D/K` is not normal. -/
theorem frobAt_one (ι : D →+* ℚ_[p]) :
    FrobAt (center (ι.comp (algebraMap K D))) (center ι) (1 : Gal(D/K)) := by
  refine ⟨⟨rfl⟩, fun a ↦ ?_⟩
  rw [one_smul, norm_center]
  change a - a ^ p ∈ RingHom.ker (PadicInt.toZMod.comp (integerMap ι))
  rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card]
  exact sub_self _

end SplitPlaceTransport

namespace Model
open SplitPlaceTransport
variable [Algebra K D] (Y : Model K) (P : Y.Pt D)

theorem eventually_fixed_center (hP : (Set.range fun a ↦ Y.act a P).Finite) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      Y.act (primeId (center (ι.comp (algebraMap K D)))) P = P := by
  filter_upwards [eventually_center (Y.eventually_compares P hP)] with p hp _ ι
  rw [hp (ι.comp (algebraMap K D)) _ _ (frobAt_one ι)]
  apply Subtype.ext
  change Spec.map (𝟙 (CommRingCat.of D)) ≫ P.val = P.val
  rw [Spec.map_id, Category.id_comp]

/-- Spread in a prescribed open by using an affine neighborhood inside that open. -/
theorem eventually_spreads_in_open (U : Y.X.Opens) (hU : P.val (closedPoint D) ∈ U) :
    ∀ᶠ w : Place D in cofinite, ∃ S : Spec (.of (PlaceLocal.Local w)) ⟶ Y.X,
      sp (PlaceLocal.incl w) ≫ S = P.val ∧ S ≫ Y.π = sp (PlaceLocal.base K w) ∧
      Set.range S ⊆ U := by
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset hU
  let j := hV.fromSpec
  obtain ⟨f, hf⟩ := PlaceLocal.factor_chart j P.val (hV.range_fromSpec.ge hx)
  let i := (Spec.preimage (j ≫ Y.π)).hom
  have hi : sp i = j ≫ Y.π := Spec.map_preimage _
  have hft : i.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom i)).mp
    rw [show Spec.map (CommRingCat.ofHom i) = j ≫ Y.π from hi]
    infer_instance
  have hover : f.comp i = (algebraMap K D).comp (algebraMap (𝓞 K) K) := by
    apply sp_inj
    rw [sp_comp, hi, ← Category.assoc, show sp f ≫ j = P.val from hf]
    exact P.property
  filter_upwards [PlaceLocal.eventually_lift i hft f hover] with w hw
  obtain ⟨s, hs, hsi⟩ := hw
  refine ⟨sp s ≫ j, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← sp_comp, hs]
    exact hf
  · rw [Category.assoc, ← hi, ← sp_comp, hsi]
  · rintro _ ⟨a, rfl⟩
    exact hVU (hV.range_fromSpec.le (Set.mem_range_self (sp s a)))

/-- The extension at a large split embedding can be taken entirely in `U`.
Here and below the same bound works for every embedding over a given prime. -/
theorem eventually_split_spreads (U : Y.X.Opens) (hU : P.val (closedPoint D) ∈ U) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ S : Spec (.of ℤ_[p]) ⟶ Y.X, sp (algebraMap ℤ_[p] ℚ_[p]) ≫ S = sp ι ≫ P.val ∧
        S ≫ Y.π = sp (integerMap (ι.comp (algebraMap K D))) ∧ Set.range S ⊆ U := by
  filter_upwards [eventually_center (Y.eventually_spreads_in_open P U hU)] with p hp _ ι
  obtain ⟨S, hS, hπ, hSU⟩ := hp ι
  refine ⟨sp (localMap ι) ≫ S, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← sp_comp, localMap_generic, sp_comp, Category.assoc, hS]
  · rw [Category.assoc, hπ, ← sp_comp, localMap_base]
  · rintro _ ⟨a, rfl⟩
    exact hSU (Set.mem_range_self (sp (localMap ι) a))

/-- The reduction of any extension, not only the spread chosen above, lies in `U`. -/
theorem eventually_split_reduction_mem (U : Y.X.Opens) (hU : P.val (closedPoint D) ∈ U) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]) (S : Spec (.of ℤ_[p]) ⟶ Y.X),
      sp (algebraMap ℤ_[p] ℚ_[p]) ≫ S = sp ι ≫ P.val →
      S ≫ Y.π = sp (integerMap (ι.comp (algebraMap K D))) → S (closedPoint ℤ_[p]) ∈ U := by
  filter_upwards [Y.eventually_split_spreads P U hU] with p hp _ ι S hS hπ
  obtain ⟨T, hT, hTπ, hTU⟩ := hp ι
  let V : ValuativeCommSq Y.π := ⟨ℤ_[p], ℚ_[p], sp ι ≫ P.val,
    sp (integerMap (ι.comp (algebraMap K D))), ⟨by rw [← hS, Category.assoc, hπ]⟩⟩
  let s : V.commSq.LiftStruct := ⟨S, hS, hπ⟩
  let t : V.commSq.LiftStruct := ⟨T, hT, hTπ⟩
  have he : S = T := congrArg CommSq.LiftStruct.l ((IsSeparated.valuativeCriterion Y.π V).elim s t)
  rw [he]
  exact hTU (Set.mem_range_self _)

#print axioms eventually_fixed_center
#print axioms eventually_spreads_in_open
#print axioms eventually_split_spreads
#print axioms eventually_split_reduction_mem
end Model
end TorsionFields.Geometry
