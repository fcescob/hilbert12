import Research.Geometry.FixedLift
import Research.Geometry.SplitChartExistencePlaces
import Research.Geometry.StableClosure
import Research.Geometry.LocalAction

/-! Prime-fixed points in arbitrary nonempty opens of arithmetic models. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing Filter
open ReturnComparison Disk SplitPlaceTransport

variable {K : Type} [Field K] [NumberField K]

/-- A horizontal point in the open suffices. Apply the Jacobson property on the
fraction-field fiber, which need not be reduced or even equidimensional. -/
theorem exists_numberField_point_of_horizontal {X : Scheme.{0}} (π : X ⟶ Base K)
    [LocallyOfFiniteType π] (U : X.Opens) {x : X} (hx : x ∈ U)
    (hπ : π x = (⊥ : PrimeSpectrum (𝓞 K))) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra K D)
      (P : Spec (.of D) ⟶ X), P ≫ π = genericMap K D ∧ P (closedPoint D) ∈ U := by
  let Z := pullback π (genericMap K K)
  let f := pullback.snd π (genericMap K K)
  let j := pullback.fst π (genericMap K K)
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := genericMap K K)
    x (closedPoint K) (hπ.trans (genericMap_apply _).symm)
  have hne : (j ⁻¹' (U : Set X)).Nonempty := ⟨z, show j z ∈ U from hz.symm ▸ hx⟩
  obtain ⟨y, hy, hclosed⟩ := nonempty_inter_closedPoints hne (U.isOpen.preimage j.continuous).isLocallyClosed
  have hy' : IsClosedImmersion (Z.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hclosed
  obtain ⟨i, hi⟩ := Spec.map_surjective (Z.fromSpecResidueField y ≫ f)
  let D := Z.residueField y
  let : Algebra K D := i.hom.toAlgebra
  have : Module.Finite K D := (IsFinite.SpecMap_iff i).mp (by
    rw [hi, isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance)
  refine ⟨D, inferInstance, NumberField.of_module_finite K D, inferInstance,
    Z.fromSpecResidueField y ≫ j, ?_, ?_⟩
  · rw [Category.assoc, show j ≫ π = f ≫ genericMap K K from pullback.condition,
      ← Category.assoc, ← hi, genericMap, ← Spec.map_comp]
    rfl
  · let t : Spec (Z.residueField y) := closedPoint D
    change j (Z.fromSpecResidueField y t) ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact hy

open IntermediateField in
/-- Pass to a normal closure only to choose the prime; the point field itself
need not be normal. -/
theorem exists_large_padic_embedding (D : Type) [Field D] [NumberField D] (N : ℕ) :
    ∃ p : Nat.Primes, N ≤ p.val ∧ Nonempty (D →+* ℚ_[p]) := by
  let E := normalClosure ℚ D ℂ
  have : IsNormalClosure ℚ D E := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _
  have : NumberField E := NumberField.of_module_finite ℚ E
  have : Normal ℚ E := IsNormalClosure.normal (K := D)
  have : IsGalois ℚ E := IsGalois.mk
  let j : D →ₐ[ℚ] E := (normalClosure.algHomEquiv ℚ D ℂ).symm IsAlgClosed.lift
  obtain ⟨p, hp, hs, ⟨W⟩, -⟩ := SplitValuations.exists_split (K := ℚ) (D := E)
    (Finset.range N) ∅ ∅
  obtain ⟨e, -, -⟩ := exists_embedding hs W.property
  exact ⟨p, Nat.not_lt.mp (mt Finset.mem_range.mpr hp), ⟨e.comp j.toRingHom⟩⟩

namespace Model
variable (Y : Model K)

/-- On any prescribed open hit by a split integral section, the `p`-adic
fixed lift gives a point above the generic base fixed by the prime operator. -/
theorem exists_fixed_padic_point {p : ℕ} [Fact p.Prime] (ρ : K →+* ℚ_[p])
    (U : Y.X.Opens) (S : Spec (.of ℤ_[p]) ⟶ Y.X) (hS : S ≫ Y.π = sp (integerMap ρ))
    (hU : S (closedPoint ℤ_[p]) ∈ U) :
    letI := ρ.toAlgebra
    ∃ P : Y.Pt ℚ_[p], Y.act (primeId (center ρ)) P = P ∧ P.val (closedPoint ℚ_[p]) ∈ U := by
  let := ρ.toAlgebra
  let v := center ρ
  let g := sp (integerMap ρ)
  let z := pullback.lift S (𝟙 _) (hS.trans (Category.id_comp g).symm)
  have hz : z ≫ pullback.snd Y.π g = 𝟙 _ := pullback.lift_snd ..
  have hzS : z ≫ pullback.fst Y.π g = S := pullback.lift_fst ..
  have hc : g (closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩ := PrimeSpectrum.ext (comap_integerMap ρ)
  have hn : norm v = p := norm_center ρ
  have hcard : Nat.card (ResidueField ℤ_[p]) = norm v ^ 1 := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod, hn, pow_one]
  have hr : Reduces (pullback.snd Y.π g) (Y.baseEnd g (primeId v)) (p : ℤ_[p]) p := by
    simpa only [pow_one, hn] using baseEnd_reduces_of_closedPoint Y v g hc
      PadicInt.maximalIdeal_eq_span_p hcard (one_dvd 1)
  obtain ⟨w, ⟨hw, hf, he⟩, -⟩ := hr.existsUnique_fixed_section_point
    (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl)
    (Fact.out : p.Prime).one_lt hz
  let T := w ≫ pullback.fst Y.π g
  have hT : T ≫ Y.π = g := by rw [show T = _ from rfl, Category.assoc, pullback.condition,
    ← Category.assoc, hw, Category.id_comp]
  have hTfix : T ≫ Y.ψ (primeId v) = T := by
    rw [show T = _ from rfl, Category.assoc, ← Y.baseEnd_fst, ← Category.assoc, hf]
  have hTU : T (closedPoint ℤ_[p]) ∈ U := by
    have e : T (closedPoint ℤ_[p]) = S (closedPoint ℤ_[p]) :=
      (congrArg (pullback.fst Y.π g) he).trans
        (congrArg (fun u : Spec (.of ℤ_[p]) ⟶ Y.X ↦ u (closedPoint ℤ_[p])) hzS)
    rwa [e]
  let i := sp (algebraMap ℤ_[p] ℚ_[p])
  have hi : i ≫ g = genericMap K ℚ_[p] := by
    change sp (algebraMap ℤ_[p] ℚ_[p]) ≫ sp (integerMap ρ) = _
    rw [← sp_comp]
    rfl
  refine ⟨⟨i ≫ T, by rw [Category.assoc, hT, hi]⟩, Subtype.ext ?_, ?_⟩
  · change (i ≫ T) ≫ Y.ψ (primeId v) = i ≫ T
    rw [Category.assoc, hTfix]
  · exact (specializes_closedPoint (i (closedPoint ℚ_[p]))).mem_open
      (U.isOpen.preimage T.continuous) hTU

/-- Specialize on the equalizer itself. This preserves fixation and membership
in the open without choosing an embedding of the whole `p`-adic field into `ℂ`. -/
theorem exists_fixed_numberField_of_fixed {F : Type} [Field F] [Algebra K F] (U : Y.X.Opens)
    {a : Id K} (P : Y.Pt F) (hf : Y.act a P = P) (hU : P.val (closedPoint F) ∈ U) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra K D) (Q : Y.Pt D),
      Y.act a Q = Q ∧ Q.val (closedPoint D) ∈ U := by
  let j := equalizer.ι (Y.ψ a) (𝟙 _)
  let R := equalizer.lift P.val ((congrArg Subtype.val hf).trans (Category.comp_id _).symm)
  have hR : R ≫ j = P.val := equalizer.lift_ι ..
  have hu : R (closedPoint F) ∈ j ⁻¹ᵁ U := by
    change (R ≫ j) (closedPoint F) ∈ U
    rwa [hR]
  have hη : (j ≫ Y.π) (R (closedPoint F)) = (⊥ : PrimeSpectrum (𝓞 K)) := by
    change ((R ≫ j) ≫ Y.π) (closedPoint F) = _
    rw [hR, P.property]
    exact genericMap_apply _
  obtain ⟨D, _, _, _, Q, hQ, hQU⟩ := exists_numberField_point_of_horizontal
    (j ≫ Y.π) (j ⁻¹ᵁ U) hu hη
  refine ⟨D, inferInstance, inferInstance, inferInstance,
    ⟨Q ≫ j, by rw [Category.assoc, hQ]⟩, Subtype.ext ?_, hQU⟩
  change (Q ≫ j) ≫ Y.ψ a = Q ≫ j
  rw [Category.assoc, show j ≫ Y.ψ a = j from (equalizer.condition _ _).trans (Category.comp_id _)]

/-- Every nonempty open contains an algebraic point fixed by a prime operator
of arbitrarily large norm. No properness or smoothness is needed for this step. -/
theorem exists_primeFixed_in_open (U : Y.X.Opens) (hU : (U : Set Y.X).Nonempty) (N : ℕ) :
    ∃ (v : Place K) (_ : N ≤ norm v) (D : Type) (_ : Field D) (_ : NumberField D)
      (_ : Algebra K D) (Q : Y.Pt D), Y.act (primeId v) Q = Q ∧ Q.val (closedPoint D) ∈ U := by
  obtain ⟨x, hx, hxU⟩ := Y.dense_genericLocus.exists_mem_open U.isOpen hU
  obtain ⟨D, _, _, _, z, hz, hzu⟩ := exists_numberField_point_of_horizontal Y.π U hxU hx
  let P : Y.Pt D := ⟨z, hz⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Y.eventually_split_spreads P U hzu)
  obtain ⟨p, hp, ⟨ι⟩⟩ := exists_large_padic_embedding D (max N M)
  obtain ⟨S, -, hS, hSU⟩ := hM p.val ((le_max_right _ _).trans hp) ι
  let ρ := ι.comp (algebraMap K D)
  let := ρ.toAlgebra
  obtain ⟨R, hf, hR⟩ := Y.exists_fixed_padic_point ρ U S hS (hSU (Set.mem_range_self _))
  exact ⟨center ρ, (le_max_left _ _).trans (hp.trans_eq (norm_center ρ).symm),
    Y.exists_fixed_numberField_of_fixed U R hf hR⟩

variable [Algebra K ℂ] [IsProper Y.π]

theorem exists_finiteOrbit_in_open (U : Y.X.Opens) (hU : (U : Set Y.X).Nonempty) :
    ∃ P : Y.Pt ℂ, Y.Defined P ∧ Y.FiniteOrbit P ∧ P.val (closedPoint ℂ) ∈ U := by
  obtain ⟨v, -, D, _, _, _, Q, hQ, hQU⟩ := Y.exists_primeFixed_in_open U hU 0
  let j : D →ₐ[K] ℂ := IsAlgClosed.lift
  have hr : Y.Returns (Y.change j Q) v := by
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one, ← Y.change_act, hQ]
  refine ⟨Y.change j Q, Y.defined_of_returns hr, Y.finiteOrbit_of_returns hr, ?_⟩
  change Q.val (sp j.toRingHom (closedPoint ℂ)) ∈ U
  rwa [Subsingleton.elim (sp j.toRingHom (closedPoint ℂ)) (closedPoint D)]

theorem dense_finiteOrbit : Dense {x : Y.X | ∃ P : Y.Pt ℂ,
    Y.Defined P ∧ Y.FiniteOrbit P ∧ P.val (closedPoint ℂ) = x} := by
  rw [dense_iff_inter_open]
  intro U ho hU
  obtain ⟨P, hd, hf, hp⟩ := Y.exists_finiteOrbit_in_open ⟨U, ho⟩ hU
  exact ⟨_, hp, P, hd, hf, rfl⟩

#print axioms exists_fixed_padic_point
#print axioms exists_primeFixed_in_open
#print axioms exists_finiteOrbit_in_open
#print axioms dense_finiteOrbit
end Model
end TorsionFields.Geometry
