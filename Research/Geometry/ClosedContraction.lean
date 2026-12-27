import Research.Geometry.BranchAtPlace
import Research.Geometry.StableClosureBase
import Research.Geometry.TangentMatrix

/-! Contraction toward an invariant flat closed subscheme at an integral returning point. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReturnComparison Disk

namespace ClosedContraction

variable {B A S O : Type} [CommRing B] [IsDedekindDomain B] [CommRing A] [IsLocalRing A]
  [CommRing S] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

/-- A generator at the base prime still generates its extension to the stalk. -/
private lemma generator (v : Ideal B) (hv : v ≠ ⊥) (j : B →+* A)
    (hj : (maximalIdeal A).comap j = v) :
    ∃ a : B, a ≠ 0 ∧ v.map j = Ideal.span {j a} := by
  have hv' : v ≠ ⊤ := by
    rw [← hj]
    exact Ideal.IsPrime.ne_top'
  obtain ⟨a, ha, ha₂⟩ := IsConcreteLE.exists_of_lt (v.pow_lt_self hv hv' 2 le_rfl)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v).mpr ha)
  have hJ' : ¬J ≤ v := by
    intro h
    apply ha₂
    rw [sq]
    exact Ideal.mul_mono le_rfl h (hJ ▸ Ideal.subset_span (Set.mem_singleton a))
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hJ'
  have ht : J.map j = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem j hb)
    (notMem_maximalIdeal.mp fun h ↦ hb' (hj ▸ (show b ∈ (maximalIdeal A).comap j from h)))
  refine ⟨a, fun h ↦ ha₂ (h.symm ▸ (v ^ 2).zero_mem), ?_⟩
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_mul, ht, Ideal.mul_top] using
    (congrArg (Ideal.map j) hJ).symm

/-- Flatness on the closed subscheme allows division of the Frobenius error
by a base uniformizer *inside* the defining ideal. -/
private lemma contract [Nontrivial S] (v : Ideal B) (hv : v ≠ ⊥) (j : B →+* A)
    (hj : (maximalIdeal A).comap j = v) (t : A →+* S) (ht : (t.comp j).Flat)
    (φ : A →+* A) (hs : ∀ x ∈ RingHom.ker t, φ x ∈ RingHom.ker t)
    {q : ℕ} (hq : 1 < q) (hφ : ∀ x, φ x - x ^ q ∈ v.map j) :
    ∀ x ∈ RingHom.ker t, φ x ∈ maximalIdeal A * RingHom.ker t := by
  obtain ⟨a, ha, hgen⟩ := generator v hv j hj
  have ham : j a ∈ maximalIdeal A := by
    have h : v.map j ≤ maximalIdeal A := Ideal.map_le_iff_le_comap.mpr hj.ge
    rw [hgen, Ideal.span_singleton_le_iff_mem] at h
    exact h
  intro x hx
  have hxq : x ^ q ∈ RingHom.ker t * RingHom.ker t := by
    rw [← sq]
    exact Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow hx q)
  have he := hφ x
  rw [hgen, Ideal.mem_span_singleton] at he
  obtain ⟨y, hy⟩ := he
  have hty : y ∈ RingHom.ker t := by
    have hz := (RingHom.ker t).sub_mem (hs x hx) (Ideal.mul_le_left hxq)
    rw [hy, RingHom.mem_ker, map_mul] at hz
    let := (t.comp j).toAlgebra
    have : Module.Flat B S := ht
    exact (smul_eq_zero (r := a) (m := t y)).mp (by rwa [Algebra.smul_def]) |>.resolve_left ha
  rw [← sub_add_cancel (φ x) (x ^ q), hy]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ham hty)
    (Ideal.mul_mono (le_maximalIdeal (RingHom.ker_ne_top t)) le_rfl hxq)

/-- Every return forces the values of the defining ideal into all powers of
the maximal ideal of the coefficient ring. -/
private lemma vanishes (t : A →+* S) (φ : A →+* A)
    (hφ : ∀ x ∈ RingHom.ker t, φ x ∈ maximalIdeal A * RingHom.ker t)
    (f : A →+* O) [IsLocalHom f] (hf : f.comp φ = f) : RingHom.ker t ≤ RingHom.ker f := by
  have h : (RingHom.ker t).map f ≤ maximalIdeal O * (RingHom.ker t).map f := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have he := Ideal.mem_map_of_mem f (hφ x hx)
    rw [Ideal.map_mul, ← RingHom.comp_apply, hf] at he
    exact Ideal.mul_mono (map_maximalIdeal_le f) le_rfl he
  apply (Ideal.map_eq_bot_iff_le_ker f).mp
  apply eq_bot_iff.mpr
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top]
  refine le_iInf fun n ↦ ?_
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact le_top
  | succ n ih => rw [pow_succ']; exact h.trans (Ideal.mul_mono le_rfl ih)

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- The congruence is on the full fiber, including nilpotents. -/
private lemma loop_congr (v : Place K) (n : ℕ) (y : Y.X)
    (hy : Y.ψ (primeId v ^ n) y = y) (a : Y.X.presheaf.stalk y) :
    loop (Y.ψ (primeId v ^ n)) y hy a - a ^ (norm v ^ n) ∈ v.asIdeal.map (stalkBase Y.π y) := by
  let j := stalkBase Y.π y
  let r := Ideal.Quotient.mk (v.asIdeal.map j)
  let P := sp r ≫ Y.X.fromSpecStalk y
  have hv : v.asIdeal ≤ RingHom.ker (r.comp j) := fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j hx)
  obtain ⟨F, hF⟩ := exists_frobenius v _ hv
  have hP := Y.frobenius v _ _ hv F hF P (by
    change (sp r ≫ Y.X.fromSpecStalk y) ≫ Y.π = sp (r.comp (stalkBase Y.π y))
    rw [Category.assoc, sp_comp, sp_stalkBase])
  have h (k : ℕ) : P ≫ Y.ψ (primeId v ^ k) = sp (F ^ k) ≫ P ∧
      ∀ b, (F ^ k) b = b ^ (norm v ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero, Y.one, Category.comp_id, pow_zero, RingHom.one_def, sp,
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      exact ⟨rfl, by simp⟩
    | succ k ih =>
      constructor
      · rw [pow_succ, Y.mul, ← Category.assoc, ih.1, Category.assoc, hP,
          pow_succ, RingHom.mul_def, sp_comp, Category.assoc]
      · intro b
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hF, ih.2, pow_succ, pow_mul]
  have he : r.comp (loop (Y.ψ (primeId v ^ n)) y hy) = (F ^ n).comp r := by
    apply sp_inj
    rw [← cancel_mono (Y.X.fromSpecStalk y), sp_comp, sp_comp, Category.assoc,
      loop_fromSpecStalk, ← Category.assoc, Category.assoc (sp (F ^ n))]
    exact (h n).1
  apply Ideal.Quotient.eq.mp
  exact (RingHom.congr_fun he a).trans (((h n).2 _).trans (map_pow r a _).symm)

omit [NumberField K] in
private lemma flat_stalkBase {X : Scheme.{0}} (π : X ⟶ Base K) [Flat π] (x : X) :
    (stalkBase π x).Flat := by
  rw [VerticalDegree.stalkBase_eq]
  refine RingHom.Flat.comp ?_ (Flat.stalkMap π x)
  have h (R : Type) [CommRing R] (p : PrimeSpectrum R) : (StructureSheaf.toStalk R p).hom.Flat := by
    have := StructureSheaf.IsLocalization.to_stalk R p
    exact IsLocalization.flat ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal.primeCompl
  exact h (𝓞 K) (π x)

/-- A fixed integral section meeting the invariant subscheme factors through it. -/
theorem factors_of_reduction (v : Place K) (Z : Spec (CommRingCat.of O) ⟶ Y.X)
    (hv : Y.π (Z (closedPoint O)) = ⟨v.asIdeal, inferInstance⟩)
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (i : X ⟶ Y.X) [IsClosedImmersion i]
    (hflat : Flat (i ≫ Y.π)) {n : ℕ} (hn : 0 < n)
    (hs : Set.MapsTo (Y.ψ (primeId v ^ n)) (Set.range i) (Set.range i))
    (hZ : Z ≫ Y.ψ (primeId v ^ n) = Z) (hr : Z (closedPoint O) ∈ Set.range i) :
    ∃ Z' : Spec (CommRingCat.of O) ⟶ X, Z' ≫ i = Z := by
  obtain ⟨x, hx⟩ := hr
  let g := Y.ψ (primeId v ^ n)
  have hy : g (i x) = i x := by
    rw [hx]
    exact congrArg (fun m : Spec (CommRingCat.of O) ⟶ Y.X ↦ m (closedPoint O)) hZ
  obtain ⟨u, hu⟩ := StableClosure.exists_lift i (i ≫ g) (by
    rintro _ ⟨z, rfl⟩
    exact hs (Set.mem_range_self z))
  have hux : u x = x := i.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, hy])
  let t := (i.stalkMap x).hom
  have ht : sp t ≫ Y.X.fromSpecStalk (i x) = X.fromSpecStalk x ≫ i :=
    Scheme.SpecMap_stalkMap_fromSpecStalk i
  have hc : t.comp (loop g (i x) hy) = (loop u x hux).comp t := by
    apply sp_inj
    rw [← cancel_mono (Y.X.fromSpecStalk (i x)), sp_comp, sp_comp, Category.assoc,
      loop_fromSpecStalk, ← Category.assoc, ht, Category.assoc (sp (loop u x hux)), ht,
      ← Category.assoc, loop_fromSpecStalk, Category.assoc, Category.assoc, hu]
  let j := stalkBase Y.π (i x)
  have hj : (maximalIdeal (Y.X.presheaf.stalk (i x))).comap j = v.asIdeal :=
    congrArg PrimeSpectrum.asIdeal ((comap_stalkBase Y.π (i x)).trans ((congrArg Y.π hx).trans hv))
  have hflat' : (t.comp j).Flat := by
    have he : t.comp j = stalkBase (i ≫ Y.π) x := by
      apply sp_inj
      rw [sp_comp, sp_stalkBase, sp_stalkBase, ← Category.assoc, ht, Category.assoc]
    rw [he]
    exact flat_stalkBase _ _
  have hq : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hc' := contract _ v.ne_bot j hj t hflat' (loop g (i x) hy) (by
    intro a ha
    rw [RingHom.mem_ker, ← RingHom.comp_apply, hc, RingHom.comp_apply, RingHom.mem_ker.mp ha,
      map_zero]) (one_lt_pow₀ hq hn.ne') (loop_congr Y v n _ hy)
  let f := sectionEval Z (i x) hx.symm
  have hf := vanishes t _ hc' f (sectionEval_loop hZ hx.symm hy)
  let l := RingHom.liftOfSurjective t (i.stalkMap_surjective x) ⟨f, hf⟩
  have hl : l.comp t = f := RingHom.liftOfSurjective_comp _ _ _
  refine ⟨sp l ≫ X.fromSpecStalk x, ?_⟩
  rw [Category.assoc, ← ht, ← Category.assoc, ← sp_comp, hl, sp_sectionEval]

end ClosedContraction

namespace Model
variable {K D : Type} [Field K] [NumberField K] [Field D] (Y : Model K)

private lemma integral_return {O : Type} [CommRing O] [IsDomain O] [ValuationRing O]
    [Algebra O D] [IsFractionRing O D] (Z : Spec (CommRingCat.of O) ⟶ Y.X) (a : Id K)
    (h : sp (algebraMap O D) ≫ Z ≫ Y.ψ a = sp (algebraMap O D) ≫ Z) : Z ≫ Y.ψ a = Z := by
  have hsep := Y.separated
  rw [IsSeparated.eq_valuativeCriterion] at hsep
  let S : ValuativeCommSq Y.π := ⟨O, D, sp (algebraMap O D) ≫ Z, Z ≫ Y.π, ⟨Category.assoc ..⟩⟩
  let l : S.commSq.LiftStruct := ⟨Z ≫ Y.ψ a, h, by
    change (Z ≫ Y.ψ a) ≫ Y.π = Z ≫ Y.π
    rw [Category.assoc, Y.over]⟩
  let r : S.commSq.LiftStruct := ⟨Z, rfl, rfl⟩
  exact congrArg CommSq.LiftStruct.l ((hsep.1 S).elim l r)

variable [NumberField D] [Algebra K D]

/-- At a place where a returning point is integral, reduction into a flat reduced
closed subscheme invariant under a positive prime power implies membership upstairs.
Neither properness nor periodicity of any other point is needed. -/
theorem tangentPoint_mem_of_reduction (P : Y.Pt D) (v : Place K) (w : Place D)
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X)
    (hZ : sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = P.val)
    (hπ : Z ≫ Y.π = VerticalBranch.valuationBase w)
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (i : X ⟶ Y.X) [IsClosedImmersion i]
    (hflat : Flat (i ≫ Y.π)) {m : ℕ} (hm : 0 < m)
    (hs : Set.MapsTo (Y.ψ (primeId v ^ m)) (Set.range i) (Set.range i))
    (hp : Y.Returns P v) (hr : Z (closedPoint (w.valuationSubringAtPrime D)) ∈ Set.range i) :
    Y.tangentPoint P ∈ Set.range i := by
  obtain ⟨n, hn, hP⟩ := hp
  have hret : Z ≫ Y.ψ (primeId v ^ (m * n)) = Z := by
    apply integral_return (D := D)
    rw [← Category.assoc, hZ, Nat.mul_comm, pow_mul]
    exact congrArg Subtype.val ((Y.mem_returnSubmonoid P _).mp
      ((Y.returnSubmonoid P).pow_mem ((Y.mem_returnSubmonoid P _).mpr hP) m))
  have hs' (k : ℕ) : Set.MapsTo (Y.ψ ((primeId v ^ m) ^ k)) (Set.range i) (Set.range i) := by
    induction k with
    | zero => rw [pow_zero, Y.one]; exact fun _ hx ↦ hx
    | succ k ih => rw [pow_succ, Y.mul]; exact fun _ hx ↦ hs (ih hx)
  have : IsDiscreteValuationRing (w.valuationSubringAtPrime D) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 D) w.ne_bot _
  obtain ⟨Z', hZ'⟩ := ClosedContraction.factors_of_reduction Y v Z (by
    change (Z ≫ Y.π) (closedPoint (w.valuationSubringAtPrime D)) = _
    rw [hπ, VerticalBranch.valuationBase_center w hw]) i hflat
      (Nat.mul_pos hm hn) (by rw [pow_mul]; exact hs' n) hret hr
  rw [tangentPoint, ← hZ, ← hZ']
  exact ⟨Z' (sp (algebraMap (w.valuationSubringAtPrime D) D) (closedPoint D)), rfl⟩

end Model

#print axioms ClosedContraction.factors_of_reduction
#print axioms Model.tangentPoint_mem_of_reduction
end TorsionFields.Geometry
