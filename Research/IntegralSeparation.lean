import Research.TypesLattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Finite cyclic characters detect the integral lattice, including torsion in its quotient. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open scoped Classical
open Filter

/-- A nonzero free coordinate survives reduction modulo a sufficiently large integer.
A nonzero torsion coordinate already takes values in a finite cyclic group. -/
theorem exists_zmod_hom_ne_zero {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {x : G} (hx : x ≠ 0) : ∃ d : ℕ, 1 < d ∧ ∃ f : G →+ ZMod d, f x ≠ 0 := by
  obtain ⟨m, ι, _, p, hp, r, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  by_contra! h
  apply hx
  apply e.injective
  rw [map_zero]
  refine Prod.ext (Finsupp.ext fun i => ?_) (DFinsupp.ext fun i => ?_)
  · let f := (Finsupp.applyAddHom i).comp ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
    change f x = 0
    by_contra hne
    let d := (f x).natAbs + 2
    have hz : (f x : ZMod d) = 0 :=
      h d (by unfold d; omega) ((Int.castRingHom (ZMod d)).toAddMonoidHom.comp f)
    have hle := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) hne
    rw [Int.natAbs_natCast] at hle
    unfold d at hle
    omega
  · by_cases hi : r i = 0
    · exact (ZMod.subsingleton_iff.mpr (by rw [hi, pow_zero])).elim _ _
    exact h (p i ^ r i) (one_lt_pow₀ (hp i).one_lt hi)
      ((DFinsupp.evalAddMonoidHom i).comp ((AddMonoidHom.snd _ _).comp e.toAddMonoidHom))

variable {Ω : Type*} [Fintype Ω] {S T : Set (Ω → ℤ)} {n : Ω → ℤ}

/-- A homomorphism on the exponent lattice is evaluation at its values on the basis. -/
theorem character_of_addMonoidHom {A : Type*} [AddCommGroup A] (f : (Ω → ℤ) →+ A)
    (a : Ω → ℤ) :
    character (fun x => Multiplicative.ofAdd (f (indicator {x}))) a = Multiplicative.ofAdd (f a) := by
  have ha : ∑ x, a x • indicator {x} = a := by
    funext y
    simp [Finset.sum_apply, indicator]
  conv_rhs => rw [← ha, map_sum]
  simp only [character, map_zsmul, ofAdd_sum, ofAdd_zsmul]

/-- A single finite cyclic point annihilates the entire family, but not the missing vector. -/
theorem exists_cyclic_character_of_notMem_span (hn : n ∉ Submodule.span ℤ S) :
    ∃ d : ℕ, 1 < d ∧ ∃ z : Ω → Multiplicative (ZMod d),
      (∀ a ∈ S, character z a = 1) ∧ character z n ≠ 1 := by
  let L := Submodule.span ℤ S
  have : AddGroup.FG ((Ω → ℤ) ⧸ L) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hq : L.mkQ n ≠ 0 := (Submodule.Quotient.mk_eq_zero L).not.mpr hn
  obtain ⟨d, hd, f, hf⟩ := exists_zmod_hom_ne_zero hq
  let g := f.comp L.mkQ.toAddMonoidHom
  refine ⟨d, hd, fun x => Multiplicative.ofAdd (g (indicator {x})), fun a ha => ?_, ?_⟩
  · rw [character_of_addMonoidHom, ofAdd_eq_one]
    change f (L.mkQ a) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span ha),
      map_zero]
  · rw [character_of_addMonoidHom, Ne, ofAdd_eq_one]
    exact hf

/-- The subgroup of `d`-th roots in the residue field has precisely order `d`. -/
theorem cyclic_embedding_units_of_modEq_one {d p : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD d]) :
    ∃ e : Multiplicative (ZMod d) →* (ZMod p)ˣ, Function.Injective e := by
  have : Fact p.Prime := ⟨hp⟩
  let H := (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker
  have hd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm
  have hc : Nat.card (Multiplicative (ZMod d)) = Nat.card H := by
    unfold H
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, IsCyclic.card_powMonoidHom_ker,
      Nat.card_units, Nat.card_zmod, Nat.gcd_eq_right hd]
  let e := mulEquivOfCyclicCardEq hc
  exact ⟨H.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

theorem character_map {A B : Type*} [CommGroup A] [CommGroup B] (e : A →* B)
    (z : Ω → A) (a : Ω → ℤ) : character (e ∘ z) a = e (character z a) := by
  simp only [character, map_prod, map_zpow, Function.comp_apply]

/-- The same cyclic witness works, after embedding, at every prime in one progression. -/
theorem exists_units_character_of_notMem_span (hn : n ∉ Submodule.span ℤ S) :
    ∃ d : ℕ, 1 < d ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD d] → ∃ z : Ω → (ZMod p)ˣ,
      (∀ a ∈ S, character z a = 1) ∧ character z n ≠ 1 := by
  obtain ⟨d, hd, z, hz, hzn⟩ := exists_cyclic_character_of_notMem_span hn
  refine ⟨d, hd, fun p hp h => ?_⟩
  obtain ⟨e, he⟩ := cyclic_embedding_units_of_modEq_one hp h
  refine ⟨e ∘ z, fun a ha => ?_, ?_⟩
  · rw [character_map, hz a ha, map_one]
  · rw [character_map, ← map_one e]
    exact he.ne hzn

theorem infinite_primes_separating (hn : n ∉ Submodule.span ℤ S) :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ z : Ω → (ZMod p)ˣ,
      (∀ a ∈ S, character z a = 1) ∧ character z n ≠ 1} := by
  obtain ⟨d, hd, h⟩ := exists_units_character_of_notMem_span hn
  exact (Nat.infinite_setOfPred_prime_modEq_one (Nat.ne_zero_of_lt hd)).mono
    fun p hp => ⟨hp.1, h p hp.1 hp.2⟩

/-- Testing joint kernels outside any finite set of primes recovers integral containment,
not just containment after tensoring with the rationals. -/
theorem span_le_iff_eventually_units_kernel :
    Submodule.span ℤ T ≤ Submodule.span ℤ S ↔
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z : Ω → (ZMod p)ˣ,
        (∀ a ∈ S, character z a = 1) → ∀ b ∈ T, character z b = 1 := by
  constructor
  · exact fun h => Eventually.of_forall fun _ _ z hz _ hb =>
      (character_span_iff z S).mpr hz _ (h (Submodule.subset_span hb))
  · intro h
    apply Submodule.span_le.mpr
    intro b hb
    by_contra hn
    obtain ⟨k, hk⟩ := eventually_atTop.mp h
    obtain ⟨p, ⟨hp, z, hz, hzb⟩, hkp⟩ := (infinite_primes_separating hn).exists_gt k
    exact hzb (hk p hkp.le hp z hz b hb)

end TorsionFields.Rigidity.CM
