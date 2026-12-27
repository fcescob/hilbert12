import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.Filtration

/-! Periodic lifting through a stable flat closed subscheme. The ideal `P` of the
special fiber may be nonprincipal. Only the target needs adic separation. -/
namespace TorsionFields.Rigidity.Boundary

open Function IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B]
  {φ : A →+* A} {x : A →+* B} {J P K : Ideal A} {m : Ideal B} {q t : ℕ}

/-- The Frobenius error of a function in `J` belongs to **both** ideals.
Flatness is used precisely to turn this intersection into a product. -/
theorem frobenius_contraction (hq : 2 ≤ q) (hlift : ∀ a, φ a - a ^ q ∈ P)
    (hstable : J.map φ ≤ J) (hflat : J ⊓ P = P * J) :
    J.map φ ≤ J ^ 2 ⊔ P * J := by
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro a ha
  have hpow : a ^ q ∈ J ^ 2 := Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow ha q)
  have herr : φ a - a ^ q ∈ P * J := by
    rw [← hflat]
    exact ⟨J.sub_mem (hstable (Ideal.mem_map_of_mem φ ha))
      (Ideal.pow_le_self (by decide : 2 ≠ 0) hpow), hlift a⟩
  change φ a ∈ J ^ 2 ⊔ P * J
  exact Submodule.mem_sup.mpr ⟨_, hpow, _, herr, add_sub_cancel ..⟩

/-- Iteration gains at least one adic order on `J` at each step, even when
`φ` is not the identity on the coefficient ring. -/
theorem iterate_contraction (hK : K.map φ ≤ K) (hJ : J.map φ ≤ K * J)
    (hx : K.map x ≤ m) (n : ℕ) :
    J.map ((fun y : A →+* B => y.comp φ)^[n] x) ≤ m ^ n := by
  let T (y : A →+* B) := y.comp φ
  suffices K.map (T^[n] x) ≤ m ∧ J.map (T^[n] x) ≤ m ^ n from this.2
  induction n with
  | zero => exact ⟨hx, by rw [pow_zero, Ideal.one_eq_top]; exact le_top⟩
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ']
    unfold T
    rw [← Ideal.map_map, ← Ideal.map_map]
    refine ⟨(Ideal.map_mono hK).trans ih.1, (Ideal.map_mono hJ).trans ?_⟩
    rw [Ideal.map_mul]
    exact Ideal.mul_mono ih.1 ih.2

/-- A periodic point meeting the stable closed subscheme modulo `m` factors
through it, for any `m`-adically separated target. -/
theorem periodic_lift_separated (hq : 2 ≤ q) (hlift : ∀ a, φ a - a ^ q ∈ P)
    (hstable : J.map φ ≤ J) (hflat : J ⊓ P = P * J)
    (hsep : ⨅ n : ℕ, m ^ n = ⊥) (hxP : P.map x ≤ m) (hxJ : J.map x ≤ m)
    (ht : 0 < t) (hper : IsPeriodicPt (fun y : A →+* B => y.comp φ) t x) :
    J ≤ RingHom.ker x := by
  have hP : P.map φ ≤ P := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro a ha
    change φ a ∈ P
    have hpow := Ideal.pow_le_self (by omega : q ≠ 0) (Ideal.pow_mem_pow ha q)
    simpa only [sub_add_cancel] using P.add_mem (hlift a) hpow
  have hK : (J ⊔ P).map φ ≤ J ⊔ P := by
    rw [Ideal.map_sup]
    exact sup_le_sup hstable hP
  have hJ : J.map φ ≤ (J ⊔ P) * J := by
    rw [Ideal.sup_mul, ← pow_two]
    exact frobenius_contraction hq hlift hstable hflat
  have hx : (J ⊔ P).map x ≤ m := by rw [Ideal.map_sup]; exact sup_le hxJ hxP
  rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, ← hsep]
  refine le_iInf fun n => ?_
  have h := iterate_contraction hK hJ hx (t * n)
  rw [(hper.mul_const n).isFixedPt.eq] at h
  exact h.trans (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n ht))

/-- Principal special fiber and Noetherian local target, in particular any DVR.
The image of the base uniformizer need not be a target uniformizer. -/
theorem periodic_lift [IsLocalRing B] [IsNoetherianRing B] {π : A}
    (hq : 2 ≤ q) (hlift : ∀ a, π ∣ φ a - a ^ q)
    (hstable : ∀ a ∈ J, φ a ∈ J)
    (hflat : J ⊓ Ideal.span {π} = Ideal.span {π} * J)
    (hxπ : x π ∈ maximalIdeal B) (hxJ : ∀ a ∈ J, x a ∈ maximalIdeal B)
    (ht : 0 < t) (hper : IsPeriodicPt (fun y : A →+* B => y.comp φ) t x) :
    J ≤ RingHom.ker x := by
  apply periodic_lift_separated hq (fun a => Ideal.mem_span_singleton.mpr (hlift a))
    (Ideal.map_le_iff_le_comap.mpr fun a ha => hstable a ha) hflat
    (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal B)
      (inferInstance : (maximalIdeal B).IsMaximal).ne_top)
    _ (Ideal.map_le_iff_le_comap.mpr fun a ha => hxJ a ha) ht hper
  rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
  exact hxπ

end TorsionFields.Rigidity.Boundary
