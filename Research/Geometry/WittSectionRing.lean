import Research.Geometry.WittDVR
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.AdicCompletion

/-! A Frobenius-equivariant lift of a residue evaluation on a formally smooth algebra. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open IsLocalRing

variable {A : Type*} [CommRing A] {p : ℕ}

section Contraction

variable {O : Type*} [CommRing O] [IsLocalRing O]

private lemma equiv_congr (σ : O ≃+* O) {n : ℕ} {a b : O}
    (h : a - b ∈ maximalIdeal O ^ n) : σ a - σ b ∈ maximalIdeal O ^ n := by
  have h' := Ideal.mem_map_of_mem (σ : O →+* O) h
  rw [map_sub, Ideal.map_pow] at h'
  exact Ideal.pow_right_mono (map_maximalIdeal_le (σ : O →+* O)) n h'

/-- The divisibility of the Frobenius error by the integer `p` makes the gain
independent of any choice of coefficient algebra on the source. -/
private lemma improve (hp : (p : O) ∈ maximalIdeal O) {g : A →+* A}
    (hg : ∀ a, (p : A) ∣ g a - a ^ p) {v w : A →+* O} {n : ℕ}
    (h : ∀ a, v a - w a ∈ maximalIdeal O ^ (n + 1)) (a : A) :
    v (g a) - w (g a) ∈ maximalIdeal O ^ (n + 1 + 1) := by
  obtain ⟨b, hb⟩ := hg a
  rw [sub_eq_iff_eq_add.mp hb, map_add, map_add, map_mul, map_mul, map_natCast,
    map_natCast, map_pow, map_pow, add_sub_add_comm, ← mul_sub, pow_succ' (maximalIdeal O)]
  refine Ideal.add_mem _ (Ideal.mul_mem_mul hp (h b)) ?_
  rw [← geom_sum₂_mul]
  refine Ideal.mul_mem_mul ?_ (h a)
  have he := Ideal.Quotient.eq.mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) (h a))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  simp only [map_mul, map_pow, he, geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk _),
    Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul]

/-- Iterate `u ↦ σ⁻¹ ∘ u ∘ g`. The iterates preserve the initial reduction, and every
step gains one order of agreement. Fixed scalars of the initial evaluation are retained. -/
theorem exists_twisted_evaluation [IsAdicComplete (maximalIdeal O) O]
    (hp : (p : O) ∈ maximalIdeal O) (g : A →+* A) (hg : ∀ a, (p : A) ∣ g a - a ^ p)
    (σ : O ≃+* O) (hσ : ∀ x, residue O (σ x) = residue O x ^ p) (e : A →+* O) :
    ∃ d : A →+* O, (∀ a, residue O (d a) = residue O (e a)) ∧
      (∀ a, g a = a → σ (e a) = e a → d a = e a) ∧ d.comp g = σ.toRingHom.comp d := by
  let m := maximalIdeal O
  let u : ℕ → A →+* O := Nat.rec e fun _ v => σ.symm.toRingHom.comp (v.comp g)
  have step (n : ℕ) (a : A) : σ (u (n + 1) a) = u n (g a) := σ.apply_symm_apply _
  have red (n : ℕ) (a : A) : residue O (u n a) = residue O (e a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ResidueField.map (σ : O →+* O)).injective
      obtain ⟨b, hb⟩ := hg a
      rw [ResidueField.map_residue, ResidueField.map_residue, RingEquiv.coe_toRingHom,
        step, hσ, ← ih, ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub, hb,
        map_mul, map_natCast, map_mul, (residue_eq_zero_iff _).mpr hp, zero_mul]
  have close {j n : ℕ} (h : j ≤ n) (a : A) : u n a - u j a ∈ m ^ (j + 1) := by
    induction j generalizing n a with
    | zero =>
      rw [pow_one, ← residue_eq_zero_iff, map_sub, red, red, sub_self]
    | succ j ih =>
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ n =>
        exact equiv_congr σ.symm (improve hp hg (ih (Nat.le_of_succ_le_succ h)) a)
  have eq {j n : ℕ} (h : j ≤ n) (a : A) :
      Ideal.Quotient.mk (m ^ j) (u n a) = Ideal.Quotient.mk (m ^ j) (u j a) :=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ j) (close h a))
  let F (n : ℕ) := (Ideal.Quotient.mk (m ^ n)).comp (u n)
  have hF {j n : ℕ} (h : j ≤ n) : (Ideal.Quotient.factorPow m h).comp (F n) = F j :=
    RingHom.ext (eq h)
  let d := IsAdicComplete.liftRingHom m F hF
  have hd (n : ℕ) (a : A) : Ideal.Quotient.mk (m ^ n) (d a) =
      Ideal.Quotient.mk (m ^ n) (u n a) := IsAdicComplete.mk_liftRingHom m F hF n a
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a
    have h := hd 1 a
    rw [pow_one] at h
    exact h.trans (red 1 a)
  · intro a ha he
    rw [IsHausdorff.eq_iff_smodEq (I := m)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hd]
    apply congrArg
    induction n with
    | zero => rfl
    | succ n ih => exact σ.injective (by rw [step, ha, ih, he])
  · apply RingHom.ext
    intro a
    change d (g a) = σ (d a)
    rw [IsHausdorff.eq_iff_smodEq (I := m)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hd, ← step]
    exact Ideal.Quotient.eq.mpr (equiv_congr σ (Ideal.Quotient.eq.mp
      ((eq (Nat.le_succ n) a).trans (hd n a).symm)))

end Contraction

open WittDVR

/-- First lift the prescribed point by formal smoothness, then impose the twisted
Frobenius identity without changing that point or its map on the base. -/
theorem exists_equivariant_wittLift [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] (i : ℤ_[p] →+* A) (hi : i.FormallySmooth)
    (g : A →+* A) (hg : ∀ c, g (i c) = i c)
    (hpow : ∀ a, g a - a ^ p ∈ Ideal.span {i (p : ℤ_[p])})
    (e : A →+* k) (he : e.comp i = (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod) :
    ∃ d : A →+* WittVector p k, d.comp i = padicHom p k ∧ WittVector.constantCoeff.comp d = e ∧
      d.comp g = (WittVector.frobeniusEquiv p k).toRingHom.comp d := by
  let := i.toAlgebra
  have : Algebra.FormallySmooth ℤ_[p] A := hi
  let O := WittVector p k
  let r : A →ₐ[ℤ_[p]] O ⧸ maximalIdeal O :=
    { (residueEquiv p k).symm.toRingHom.comp e with
      commutes' := fun c => by
        change (residueEquiv p k).symm (e (i c)) = residue O (padicHom p k c)
        rw [RingEquiv.symm_apply_eq, residueEquiv_residue, constantCoeff_padicHom]
        exact RingHom.congr_fun he c }
  obtain ⟨v, hv⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete r
  have hp : (p : O) ∈ maximalIdeal O := by
    rw [maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self _
  have hdiv (a : A) : (p : A) ∣ g a - a ^ p := by
    simpa only [map_natCast, Ideal.mem_span_singleton] using hpow a
  obtain ⟨d, hd, hc, hcomm⟩ := exists_twisted_evaluation hp g hdiv
    (WittVector.frobeniusEquiv p k) (residue_frobenius p k) v.toRingHom
  refine ⟨d, RingHom.ext fun c => ?_, RingHom.ext fun a => ?_, hcomm⟩
  · have hvc : v.toRingHom (i c) = padicHom p k c := v.commutes c
    exact (hc (i c) (hg c) (by rw [hvc, frobenius_padicHom])).trans hvc
  · change WittVector.constantCoeff (d a) = e a
    rw [← residueEquiv_residue, hd, ← RingEquiv.eq_symm_apply]
    exact AlgHom.congr_fun hv a

#print axioms exists_twisted_evaluation
#print axioms exists_equivariant_wittLift
end TorsionFields.Geometry.Disk
