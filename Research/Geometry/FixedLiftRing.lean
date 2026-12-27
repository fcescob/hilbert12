import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! Convergence of Frobenius iterates of local retractions over a complete base. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open IsLocalRing

variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A]

/-- Two local retractions induce the same residue homomorphism. -/
lemma retractions_congr (i : O →+* A) (e d : A →+* O) [IsLocalHom e] [IsLocalHom d]
    (he : ∀ r, e (i r) = r) (hd : ∀ r, d (i r) = r) (a : A) : e a - d a ∈ maximalIdeal O := by
  have h : a - i (d a) ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap d, Ideal.mem_comap, map_sub, hd, sub_self]
    exact Ideal.zero_mem _
  simpa only [map_sub, he] using map_nonunit e _ h

variable {p : O} {Q : ℕ}

/-- Each iteration gains a full power of the maximal ideal, simultaneously on
all functions. The base factor in the Frobenius error is essential here. -/
theorem iterate_retractions_congr (hp : p ∈ maximalIdeal O) (hQ : (Q : O) ∈ maximalIdeal O)
    (i : O →+* A) (g : A →+* A) (hg : ∀ r, g (i r) = i r)
    (hpow : ∀ a, g a - a ^ Q ∈ Ideal.span {i p}) (e d : A →+* O) [IsLocalHom e] [IsLocalHom d]
    (he : ∀ r, e (i r) = r) (hd : ∀ r, d (i r) = r) (n : ℕ) (a : A) :
    e ((g ^ n) a) - d ((g ^ n) a) ∈ maximalIdeal O ^ (n + 1) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, RingHom.one_def, RingHom.id_apply, pow_one]
    exact retractions_congr i e d he hd a
  | succ n ih =>
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hpow a)
    have hb' : (g ^ n) (i p) = i p := by
      rw [RingHom.coe_pow, Function.iterate_fixed (hg p)]
    rw [pow_succ g, RingHom.mul_def, RingHom.comp_apply, sub_eq_iff_eq_add.mp hb,
      map_add, map_mul, hb', map_pow, map_add, map_mul, he, map_pow, map_add, map_mul, hd,
      map_pow, add_sub_add_comm, ← mul_sub, pow_succ' (maximalIdeal O)]
    refine Ideal.add_mem _ (Ideal.mul_mem_mul hp (ih b)) ?_
    rw [← geom_sum₂_mul]
    refine Ideal.mul_mem_mul ?_ (ih a)
    have h := Ideal.pow_le_self (Nat.succ_ne_zero n) (ih a)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_mul, map_pow, Ideal.Quotient.eq.mpr h, geom_sum₂_self,
      ← map_natCast (Ideal.Quotient.mk (maximalIdeal O)), Ideal.Quotient.eq_zero_iff_mem.mpr hQ,
      zero_mul]

variable [IsAdicComplete (maximalIdeal O) O]

/-- The compatible reductions of `e ∘ gⁿ` define the unique invariant local
retraction. The source ring need not be regular, Noetherian or complete. -/
theorem existsUnique_fixed_retraction (hp : p ∈ maximalIdeal O) (hQ : (Q : O) ∈ maximalIdeal O)
    (i : O →+* A) (g : A →+* A) [IsLocalHom g] (hg : ∀ r, g (i r) = i r)
    (hpow : ∀ a, g a - a ^ Q ∈ Ideal.span {i p}) (e : A →+* O) [IsLocalHom e]
    (he : ∀ r, e (i r) = r) :
    ∃! d : A →+* O, IsLocalHom d ∧ (∀ r, d (i r) = r) ∧ d.comp g = d := by
  let m := maximalIdeal O
  have hb (n : ℕ) (r : O) : (g ^ n) (i r) = i r := by
    rw [RingHom.coe_pow, Function.iterate_fixed (hg r)]
  have local_pow (n : ℕ) : IsLocalHom (g ^ n) := by
    induction n with
    | zero => rw [pow_zero, RingHom.one_def]; infer_instance
    | succ n ih => rw [pow_succ, RingHom.mul_def]; infer_instance
  have close {j n : ℕ} (h : j ≤ n) (a : A) :
      Ideal.Quotient.mk (m ^ j) (e ((g ^ n) a)) = Ideal.Quotient.mk (m ^ j) (e ((g ^ j) a)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := local_pow k
    rw [pow_add, RingHom.mul_def, Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right (Nat.le_succ j)
      (iterate_retractions_congr hp hQ i g hg hpow (e.comp (g ^ k)) e
        (fun r ↦ by rw [RingHom.comp_apply, hb, he]) he j a)
  let F (n : ℕ) := (Ideal.Quotient.mk (m ^ n)).comp (e.comp (g ^ n))
  have hF {j n : ℕ} (h : j ≤ n) : (Ideal.Quotient.factorPow m h).comp (F n) = F j :=
    RingHom.ext (close h)
  let d := IsAdicComplete.liftRingHom m F hF
  have hd (n : ℕ) (a : A) : Ideal.Quotient.mk (m ^ n) (d a) =
      Ideal.Quotient.mk (m ^ n) (e ((g ^ n) a)) := IsAdicComplete.mk_liftRingHom m F hF n a
  refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply ((local_hom_TFAE d).out 1 4).mpr
    intro a ha
    have h := hd 1 a
    rw [pow_one, pow_one] at h
    change d a ∈ m
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [h, Ideal.Quotient.eq_zero_iff_mem]
    exact map_nonunit e _ (map_nonunit g a ha)
  · intro r
    rw [IsHausdorff.eq_iff_smodEq (I := m)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hd, hb, he]
  · apply IsAdicComplete.eq_liftRingHom m F hF
    intro n
    apply RingHom.ext
    intro a
    change Ideal.Quotient.mk (m ^ n) (d (g a)) = Ideal.Quotient.mk (m ^ n) (e ((g ^ n) a))
    rw [hd]
    simpa only [pow_succ g, RingHom.mul_def, RingHom.comp_apply] using close (Nat.le_succ n) a
  · rintro u ⟨hu, hr, hfix⟩
    apply IsAdicComplete.eq_liftRingHom m F hF
    intro n
    apply RingHom.ext
    intro a
    have h : u ((g ^ n) a) = u a := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
        exact (RingHom.congr_fun hfix _).trans ih
    have hc := iterate_retractions_congr hp hQ i g hg hpow u e hr he n a
    rw [h] at hc
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ n) hc)

#print axioms iterate_retractions_congr
#print axioms existsUnique_fixed_retraction
end TorsionFields.Geometry.Disk
