import Research.Geometry.MissingBase
import Research.Geometry.LocalPowersAdic
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitStructure

noncomputable section
namespace TorsionFields.Geometry.Missing
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory.DiscreteValuationField.LocalField
open scoped Classical

variable {t : ℕ} [ht : Fact t.Prime]

private lemma cyclic_pow (x : C t) : x ^ t = 1 := by
  change t • x.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every abstract character of prime exponent on a finite completion has open
kernel. The powers in the compact open unit group are closed of finite index. -/
theorem isOpen_ker_adic_to_C {K : Type} [Field K] [NumberField K] (v : Place K)
    (χ : (v.adicCompletion K)ˣ →* C t) : IsOpen (χ.ker : Set (v.adicCompletion K)ˣ) := by
  let H := (v.adicCompletionIntegers K).units
  let P := (powMonoidHom (α := H) t).range
  have : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_finiteLocalUnits K v)
  have : P.FiniteIndex := LocalPowers.finiteIndex_pow_integralUnits v ht.out.pos
  have hP : IsOpen (P : Set H) := P.isOpen_of_isClosed_of_finiteIndex
    (isCompact_range (continuous_id.pow t)).isClosed
  apply Subgroup.isOpen_mono (H₁ := P.map H.subtype)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact MonoidHom.mem_ker.mpr ((map_pow χ x.val t).trans (cyclic_pow _))
  · exact (isOpen_finiteLocalUnits K v).isOpenMap_subtype_val _ hP

variable {G : Type*} [CommGroup G]

/-- If a cyclic direct factor sees some nontrivial `t`-torsion, reduce its
*generator* modulo `t`; the original torsion element could itself be a `t`-th
power in this factor. -/
private theorem detect_factor {n : ℕ} [NeZero n] (π : G →* C n) (ι : C n →* G)
    (hπι : Function.LeftInverse π ι) {x : G} (hx : x ^ t = 1) (hne : π x ≠ 1) :
    ∃ (χ : G →* C t) (y : G), IsOfFinOrder y ∧ χ y ≠ 1 := by
  have hp : π x ^ t = 1 := by rw [← map_pow, hx, map_one]
  have hd := orderOf_dvd_natCard (π x)
  rw [orderOf_eq_prime hp hne] at hd
  change t ∣ Nat.card (ZMod n) at hd
  rw [Nat.card_eq_fintype_card, ZMod.card] at hd
  let r := ZMod.castHom hd (ZMod t)
  let χ := (AddMonoidHom.toMultiplicative r.toAddMonoidHom).comp π
  let z : C n := Multiplicative.ofAdd 1
  refine ⟨χ, ι z, ?_, ?_⟩
  · obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite z)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩
  · rw [show χ (ι z) = AddMonoidHom.toMultiplicative r.toAddMonoidHom z from
      congrArg (AddMonoidHom.toMultiplicative r.toAddMonoidHom) (hπι z)]
    change r 1 ≠ 0
    rw [map_one]
    exact one_ne_zero

/-- In the local structure theorem the uniformizer and the additive lattice
are torsion-free. A prime-order element must project nontrivially to one of
the two finite cyclic factors, including at the residue characteristic. -/
private theorem detect_in_product {J : Type*} [AddCommGroup J] [IsAddTorsionFree J]
    {n m : ℕ} [NeZero n] [NeZero m]
    (e : (Multiplicative ℤ × C n × Multiplicative (ZMod m × J)) ≃* G)
    (c : C t →* G) (hc : Function.Injective c) :
    ∃ (χ : G →* C t) (y : G), IsOfFinOrder y ∧ χ y ≠ 1 := by
  let z : C t := Multiplicative.ofAdd 1
  have hz : z ≠ 1 := (one_ne_zero : (1 : ZMod t) ≠ 0)
  have hx : c z ^ t = 1 := by rw [← map_pow, cyclic_pow, map_one]
  let x := e.symm (c z)
  have hx' : x ^ t = 1 := by rw [show x = e.symm (c z) from rfl, ← map_pow, hx, map_one]
  let π := (MonoidHom.snd _ _).comp e.symm.toMonoidHom
  let ι := e.toMonoidHom.comp (MonoidHom.inr _ _)
  by_cases hn : x.2.1 = 1
  · let f := AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod m) J)
    let g := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod m) J)
    refine detect_factor (f.comp ((MonoidHom.snd _ _).comp π))
      (ι.comp ((MonoidHom.inr _ _).comp g)) ?_ hx ?_
    · intro a
      change f (e.symm (e (1, 1, g a))).2.2 = a
      rw [e.symm_apply_apply]
      rfl
    · intro hm
      have hu : x.1 = 1 := (pow_eq_one_iff_left ht.out.ne_zero).mp (congrArg Prod.fst hx')
      have hJ : x.2.2.toAdd.2 = 0 := (nsmul_eq_zero_iff_right ht.out.ne_zero).mp
        (congrArg (fun a => a.2.2.toAdd.2) hx')
      have he : x = 1 := Prod.ext hu (Prod.ext hn (Prod.ext hm hJ))
      exact hz (hc (e.symm.injective (he.trans (by rw [map_one, map_one]))))
  · refine detect_factor ((MonoidHom.fst _ _).comp π) (ι.comp (MonoidHom.inl _ _)) ?_ hx hn
    intro a
    change (e.symm (e (1, a, 1))).2.1 = a
    rw [e.symm_apply_apply]

/-- A cyclic embedding into the rational completion supplies a character
with open kernel detecting a finite-order local unit. The detecting unit need
not lie in the given cyclic subgroup. -/
theorem exists_character_torsion (v : Place ℚ) (c : C t →* (v.adicCompletion ℚ)ˣ)
    (hc : Function.Injective c) :
    ∃ (χ : (v.adicCompletion ℚ)ˣ →* C t) (y : (v.adicCompletion ℚ)ˣ),
      IsOpen (χ.ker : Set (v.adicCompletion ℚ)ˣ) ∧ IsOfFinOrder y ∧ χ y ≠ 1 := by
  suffices ∃ (χ : (v.adicCompletion ℚ)ˣ →* C t) (y : (v.adicCompletion ℚ)ˣ),
      IsOfFinOrder y ∧ χ y ≠ 1 by
    obtain ⟨χ, y, hy, hχ⟩ := this
    exact ⟨χ, y, isOpen_ker_adic_to_C v χ, hy, hχ⟩
  let ν : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
  let F := ofWithZeroValuation ν
  obtain ⟨a, e⟩ := chosenFieldUnitsStructure_mixedCharacteristic ν
    (v.valuedAdicCompletion_surjective ℚ)
  have : NeZero (Nat.card F.residueField - 1) := ⟨(Nat.sub_pos_of_lt Finite.one_lt_card).ne'⟩
  have : NeZero (F.residueCharacteristic ^ a) := ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  let : TopologicalSpace (v.adicCompletion ℚ) := (Valued.mk' ν).toTopologicalSpace
  exact detect_in_product e.toMulEquiv c hc

#print axioms isOpen_ker_adic_to_C
#print axioms exists_character_torsion
end TorsionFields.Geometry.Missing
