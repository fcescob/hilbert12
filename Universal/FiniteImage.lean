import Universal.Spectrum

noncomputable section
namespace TorsionFields
open IntermediateField
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]

private lemma pow_factorial_eq_one {z : ℂ} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hz : z ^ m = 1) : z ^ n.factorial = 1 := by
  obtain ⟨i, hi⟩ := Nat.dvd_factorial hm hmn
  rw [hi, pow_mul, hz, one_pow]

/-- The order of every mode through level `n` divides `n!`. -/
private lemma mode_pow_factorial (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
    {n : ℕ} (k : Levels n) (u : Word k.val) (σ : Gal(ℂ/K)) :
    modeHom x hx u σ ^ n.factorial = 1 := by
  obtain ⟨hk, hkn⟩ := Finset.mem_Icc.mp k.property
  rw [modeHom_apply, mode, mul_pow, pow_right_comm,
    pow_factorial_eq_one (by decide) (hk.trans hkn) (eps_sq _), one_pow, one_mul, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [pow_right_comm, pow_factorial_eq_one (NeZero.pos _) ((u.2 j).1.hi.trans hkn)
    ((u.2 j).1.phase_pow x hx σ), one_pow]

private def modeLabel (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
    {n : ℕ} [NeZero n.factorial] (k : Levels n) (u : Word k.val) :
    Gal(ℂ/K) →* rootsOfUnity n.factorial ℂ where
  toFun σ := rootsOfUnity.mkOfPowEq _ (mode_pow_factorial x hx k u σ)
  map_one' := rootsOfUnity.coe_injective (map_one (modeHom x hx u))
  map_mul' σ τ := rootsOfUnity.coe_injective (map_mul (modeHom x hx u) σ τ)

/-- Simultaneous finite image for the target, the argument and the word characters. -/
theorem exists_model (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (L : IntermediateField K ℂ)
    [FiniteDimensional K L] [IsAbelianGalois K L] (n : ℕ) [NeZero n] :
    ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R), Nonempty (Model x L n R) := by
  let : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
  let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  let labels : Gal(ℂ/K) →* (∀ k : Levels n, Word k.val → rootsOfUnity n.factorial ℂ) :=
    MonoidHom.pi fun k => MonoidHom.pi (modeLabel x hx k)
  let ρ := (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K)).prod
    (((cyc n).comp (lifted K)).prod labels)
  refine ⟨ρ.range, inferInstance, Fintype.ofFinite ρ.range, ⟨{
    read := ρ.rangeRestrict
    onto := ρ.rangeRestrict_surjective
    res := { toFun := fun a => a.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    res_read := fun _ => rfl
    power := { toFun := fun a => a.1.2.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    power_read := fun _ => rfl
    modeAt := fun k u => {
      toFun := fun a => (a.1.2.2 k u).val.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    mode_read := fun _ _ _ => rfl }⟩⟩

/-- Every unit exponent is realized by a complex automorphism over the rationals. -/
theorem cyc_surjective (n : ℕ) [NeZero n] : Function.Surjective (cyc n) := by
  intro u
  have hp := principal_primitive n
  have hi : IsIntegral ℚ (principal n) := by
    apply IsIntegral.of_pow (NeZero.pos n)
    rw [hp.pow_eq_one]
    exact isIntegral_one
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  have hu := hp.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hmp := (hp.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
    (hu.minpoly_eq_cyclotomic_of_irreducible hirr)
  let := adjoin.finiteDimensional hi
  let e := minpoly.algEquiv hi.isAlgebraic hmp
  obtain ⟨σ, hσ⟩ := exists_complex_aut_between (ℚ⟮principal n⟯).val
    ((ℚ⟮principal n ^ u.val.val⟯).val.comp e.toAlgHom)
  refine ⟨σ.toRingEquiv, Units.ext (ZMod.val_injective n (hp.pow_inj
    (cyc n σ.toRingEquiv).val.val_lt u.val.val_lt ?_))⟩
  exact (cyc_spec σ.toRingEquiv hp.pow_eq_one).symm.trans
    ((hσ (AdjoinSimple.gen ℚ (principal n))).trans
      (congrArg Subtype.val (minpoly.algEquiv_apply hi.isAlgebraic hmp)))

/-- Restricting complex automorphisms to `K` gives a surjection from the embeddings
of `K` onto the cosets of the cyclotomic image. -/
theorem Model.power_index_le [NumberField K] {x : K} {L : IntermediateField K ℂ}
    [Normal K L] {n : ℕ} [NeZero n] {R : Type} [CommGroup R] (M : Model x L n R) :
    M.power.range.index ≤ Module.finrank ℚ K := by
  choose s hs using fun v : K →+* ℂ => exists_complex_aut_of_embedding v
  let f : (K →+* ℂ) → (ZMod n)ˣ ⧸ M.power.range := fun v => QuotientGroup.mk (cyc n (s v))
  rw [Subgroup.index_eq_card, ← NumberField.Embeddings.card K ℂ, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_surjective f
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨τ, rfl⟩ := cyc_surjective n u
  let v := τ.toRingHom.comp (algebraMap K ℂ)
  let g : Gal(ℂ/K) := { (s v)⁻¹ * τ with
    commutes' := fun a => by
      change (s v).symm (v a) = algebraMap K ℂ a
      rw [← hs v a, RingEquiv.symm_apply_apply] }
  refine ⟨v, QuotientGroup.eq.mpr ⟨M.read g, ?_⟩⟩
  rw [M.power_read]
  change cyc n ((s v)⁻¹ * τ) = (cyc n (s v))⁻¹ * cyc n τ
  rw [map_mul, map_inv]

end TorsionFields
