import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Detect a nonzero formal series on a one-parameter subgroup of the formal torus. -/
namespace TorsionFields.Geometry.TorusEscape
open MvPowerSeries IsLocalRing

variable {J : Type*}

/-- The first increase outweighs the entire tail of `d`. No bound on `e` is needed. -/
private lemma weight_ne_of_lt [Fintype J] [LinearOrder J] {d e : J →₀ ℕ}
    (hde : toLex d < toLex e) {B : ℕ} (hB : (∑ j, d j) < B)
    {w : J → ℕ} (hpos : ∀ j, 0 < w j) (hsep : ∀ i j, i < j → B * w j ≤ w i) :
    (∑ j, w j * d j) ≠ ∑ j, w j * e j := by
  obtain ⟨i, hprior, hi⟩ : ∃ i, (∀ j, j < i → d j = e j) ∧ d i < e i := hde
  have bound (j : J) : B * (w j * d j) + (if i = j then B * w i else 0) ≤
      B * (w j * e j) + w i * d j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [ite_eq_right hj.ne', add_zero, hprior j hj]
      exact Nat.le_add_right _ _
    · rw [ite_eq_left rfl, ← Nat.mul_add, ← Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hj.ne, add_zero, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (hsep i j hj)).trans (Nat.le_add_left _ _)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  intro heq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, heq, Nat.add_le_add_iff_left,
    Nat.mul_comm B] at hs
  exact (Nat.mul_lt_mul_of_pos_left hB (hpos i)).not_ge hs

private lemma prod_pow_eq [Fintype J] {M : Type*} [CommMonoid M] (x : M) (w : J → ℕ)
    (d : J →₀ ℕ) : d.prod (fun j n => (x ^ w j) ^ n) = x ^ (∑ j, w j * d j) := by
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum _ _ _

variable [Finite J] (p : ℕ) [hp : Fact p.Prime]

/-- Substitute powers of a single parameter, placing the first lexicographic variable
in the highest place in base `p ^ N`, where `N` is the total degree of the initial term. -/
theorem exists_subst_pow_ne_zero {k : Type*} [CommRing k] {h : MvPowerSeries J k}
    (hh : h ≠ 0) : ∃ m : J → ℕ,
      h.subst (fun j => (X () : MvPowerSeries Unit k) ^ (p ^ m j)) ≠ 0 := by
  let := Fintype.ofFinite J
  let r : J → ℕ := fun j => (Fintype.equivFin J j).val
  let := LinearOrder.lift' (fun j => OrderDual.toDual (r j))
    (OrderDual.toDual.injective.comp (Fin.val_injective.comp (Fintype.equivFin J).injective))
  obtain ⟨d, hd⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hh
  let N := ∑ j, d j
  let m := fun j => N * r j
  let w := fun j => p ^ m j
  have hpos (j : J) : 0 < w j := Nat.pow_pos hp.out.pos
  have hsep (i j : J) (hij : i < j) : p ^ N * w j ≤ w i := by
    change r j < r i at hij
    dsimp only [w, m]
    rw [← pow_add, Nat.add_comm, ← Nat.mul_succ]
    exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left _ hij)
  let a := fun j => (X () : MvPowerSeries Unit k) ^ w j
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero fun j => by
    simp only [a, map_pow, constantCoeff_X, zero_pow (hpos j).ne']
  have heq : coeff (Finsupp.single () (∑ j, w j * d j)) (h.subst a) = coeff d h := by
    rw [coeff_subst ha, finsum_eq_single _ d]
    · rw [prod_pow_eq _ w, coeff_X_pow, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro e he
      by_cases h0 : coeff e h = 0
      · rw [h0, zero_smul]
      have hle := lexOrder_le_of_coeff_ne_zero h0
      rw [hd, WithTop.coe_le_coe] at hle
      have hlt := lt_of_le_of_ne hle (fun h => he (toLex.injective h.symm))
      have hne := weight_ne_of_lt hlt (Nat.lt_pow_self hp.out.one_lt) hpos hsep
      rw [prod_pow_eq _ w, coeff_X_pow, ite_eq_right ((Finsupp.single_injective ()).ne hne),
        smul_zero]
  refine ⟨m, fun hz => coeff_ne_zero_of_lexOrder hd.symm ?_⟩
  change h.subst a = 0 at hz
  rw [← heq, hz, map_zero]

variable {O : Type*} [CommRing O]

omit [Fact p.Prime] in
lemma hasSubst_torus (m : J → ℕ) :
    HasSubst (fun j => (1 + X () : MvPowerSeries Unit O) ^ (p ^ m j) - 1) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

/-- Reduction of a multiplicative one-parameter subgroup gives the monomial substitution. -/
theorem exists_subst_residue_ne_zero [IsLocalRing O] [CharP (ResidueField O) p]
    {h : MvPowerSeries J O} (hh : h.map (residue O) ≠ 0) : ∃ m : J → ℕ,
      (h.subst (fun j => (1 + X () : MvPowerSeries Unit O) ^ (p ^ m j) - 1)).map
        (residue O) ≠ 0 := by
  let : CharP (MvPowerSeries Unit (ResidueField O)) p := charP_of_injective_ringHom C_injective p
  obtain ⟨m, hm⟩ := exists_subst_pow_ne_zero p hh
  refine ⟨m, ?_⟩
  rw [map_subst (hasSubst_torus p m)]
  simpa only [map_sub, map_pow, map_add, map_one, map_X, add_pow_char_pow, one_pow,
    add_sub_cancel_left] using hm

end TorsionFields.Geometry.TorusEscape
