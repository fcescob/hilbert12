import Research.Geometry.Comparison
import Mathlib.RingTheory.Filtration

noncomputable section
namespace TorsionFields.Geometry.ReturnComparison
open NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K]

/-- The norm-power map exists even on nonreduced algebras over the residue field. -/
lemma exists_frobenius (v : Place K) {R : Type} [CommRing R]
    (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i) :
    ∃ F : R →+* R, ∀ x, F x = x ^ norm v := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let := (Ideal.Quotient.lift v.asIdeal i (fun _ hx => hi hx)).toAlgebra
  refine ⟨(FiniteField.frobeniusAlgHom (𝓞 K ⧸ v.asIdeal) R).toRingHom, fun x => ?_⟩
  rw [norm, Nat.card_eq_fintype_card]
  rfl

lemma norm_mem (v : Place K) : (norm v : 𝓞 K) ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, norm, Nat.card_eq_fintype_card]
  exact FiniteField.cast_card_eq_zero _

variable {B A D : Type} [CommRing B] [CommRing A] [CommRing D]

/-- A difference of powers gains a factor of the maximal ideal: the geometric
sum reduces to `q * y ^ (q - 1)` and `q` vanishes in the residue field. -/
private lemma pow_diff {m J : Ideal D} {q : ℕ} (hq : (q : D) ∈ m)
    {x y : D} (h : x - y ∈ m) (hj : x - y ∈ J) : x ^ q - y ^ q ∈ m * J := by
  rw [← geom_sum₂_mul]
  refine Ideal.mul_mem_mul ?_ hj
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  simp only [map_mul, map_pow, Ideal.Quotient.eq.mpr h, geom_sum₂_self,
    ← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_mul]

/-- The Frobenius error lies in the *extended* base ideal. Its scalar factors
have identical values, so it too gains a factor of the maximal ideal. -/
private lemma error_diff {m J : Ideal D} (I : Ideal B) (i : B →+* A)
    (f g : A →+* D) (hbase : ∀ x, f (i x) = g (i x))
    (hi : ∀ x ∈ I, f (i x) ∈ m) (hj : ∀ x, f x - g x ∈ J)
    {z : A} (hz : z ∈ I.map i) : f z - g z ∈ m * J := by
  suffices ∀ a, f (z * a) - g (z * a) ∈ m * J by simpa using this 1
  change z ∈ Submodule.span A (i '' (I : Set B)) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    intro a
    rw [map_mul, map_mul, ← hbase, ← mul_sub]
    exact Ideal.mul_mem_mul (hi x hx) (hj a)
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [add_mul, map_add, map_add, add_sub_add_comm]
    exact (m * J).add_mem (hx a) (hy a)
  | smul a x _ hx =>
    intro b
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

/-- Two congruent evaluations with a common return under a Frobenius lift
are equal. `β` represents the remaining steps of the return. -/
lemma eq_of_return [IsLocalRing D] [IsNoetherianRing D]
    (I : Ideal B) (i : B →+* A) (q : ℕ) (hq : (q : B) ∈ I)
    (φ β : A →+* A) (hφ : ∀ x, φ x - x ^ q ∈ I.map i)
    (f g : A →+* D) (hbase : ∀ x, f (i x) = g (i x))
    (hi : ∀ x ∈ I, f (i x) ∈ maximalIdeal D)
    (hr : ∀ x, f x - g x ∈ maximalIdeal D)
    (hf : ∀ x, f (φ (β x)) = f x) (hg : ∀ x, g (φ (β x)) = g x) : f = g := by
  let m := maximalIdeal D
  have hqm : (q : D) ∈ m := by simpa only [map_natCast] using hi _ hq
  have h : ∀ n : ℕ, ∀ x, f x - g x ∈ m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ', ← hf x, ← hg x]
      have he := error_diff (m := m) I i f g hbase hi ih (hφ (β x))
      rw [map_sub, map_sub, map_pow, map_pow, sub_sub_sub_comm] at he
      simpa only [sub_add_cancel] using
        (m * m ^ n).add_mem he (pow_diff hqm (hr (β x)) (ih _))
  ext x
  apply sub_eq_zero.mp
  have hx : f x - g x ∈ ⨅ n : ℕ, m ^ n := Ideal.mem_iInf.mpr fun n => h n x
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m (maximalIdeal.isMaximal D).ne_top] at hx
  exact hx

end TorsionFields.Geometry.ReturnComparison
