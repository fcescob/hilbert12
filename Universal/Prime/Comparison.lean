import Universal.Prime.PrimeSplitting
import Universal.Prime.PrimeExcluded
import Universal.Prime.Numeric
import SignedRay.CutField

/-! If all the tested primes have classes in H, they split completely in the
corresponding field Y. Compare the *ordinary* zeta functions of K and Y. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField Module Hilbert12 Ground
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K]

lemma norm_pos (m : Modulus K) : 0 < m.finite.absNorm :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp m.finite_ne_bot)

lemma logDisc_nonnegative (K : Type) [Field K] [NumberField K] : 0 ≤ logDisc K :=
  Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K))

lemma log_norm_nonnegative (m : Modulus K) : 0 ≤ Real.log m.finite.absNorm :=
  Real.log_nonneg (by exact_mod_cast norm_pos m)

lemma log_product (m : Modulus K) :
    Real.log ((discr K).natAbs * (m.finite.absNorm : ℝ)) = logDisc K + Real.log m.finite.absNorm :=
  Real.log_mul (Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)).ne')
    (Nat.cast_ne_zero.mpr (norm_pos m).ne')

variable [Algebra K ℂ] (m : Modulus K) (H : Subgroup (RayClass m))

local instance quotientNumberField : NumberField (quotientField m H) :=
  NumberField.of_module_finite K _

lemma quotient_log_disc : logDisc (quotientField m H) ≤
    (finrank K (quotientField m H) : ℝ) * (logDisc K + Real.log m.finite.absNorm) := by
  have h := SignedRay.Bridge.absolute_bound m ((cft K).subgroupField_finiteAbelian m H)
    (Ray.quotient_le m H)
  change logDisc (quotientField m H) ≤ _
  refine (Real.log_le_log (Nat.cast_pos.mpr (SignedRay.delta_pos (quotientField m H)))
    (Nat.cast_le (α := ℝ) |>.mpr h)).trans_eq ?_
  rw [← mul_pow,Nat.cast_pow,Nat.cast_mul,mul_comm (m.finite.absNorm : ℝ),Real.log_pow]
  exact congrArg (fun y => (finrank K (quotientField m H) : ℝ) * y) (log_product m)

omit [Algebra K ℂ] in
lemma rank_or : (finrank ℚ K : ℝ) = 1 ∨ 2 ≤ (finrank ℚ K : ℝ) := by
  have h : 0 < finrank ℚ K := finrank_pos
  exact_mod_cast (show finrank ℚ K = 1 ∨ 2 ≤ finrank ℚ K by omega)

omit [Algebra K ℂ] in
lemma selected_nonneg {B : ℝ} (hb : 0 < B) (P : Place K → Prop) : 0 ≤ selected B P := by
  apply tsum_nonneg
  intro v
  split
  · exact perPlace_nonneg hb _
  · exact le_rfl

def Compares (K : Type) [Field K] [NumberField K] : Prop :=
  Estimate K ∧ ∀ B : ℝ, 31 ≤ B →
    primeSum K B = ∑' v : Place K, perPlace B v ∧
    high K B ≤ 3/4 * (finrank ℚ K:ℝ) * Chebyshev.psi B ∧
    (finrank ℚ K = 1 → high K B = 0)

lemma not_all_split {A B : ℝ} (ha : 4.8 * (finrank ℚ K : ℝ) ≤ A)
    (hN : Real.log m.finite.absNorm ≤ A) (he : B = 5 * (logDisc K + A) + 2 * finrank ℚ K + 5)
    (hK : Compares K) (hY : Compares (quotientField m H))
    (hs : ∀ P : PrimeTo m, P.val.IsPrime → P.val.absNorm.Prime →
      (P.val.absNorm : ℝ) ≤ B^2 → idealClass m P ∈ H) : H = ⊤ := by
  by_contra ht
  let Y := quotientField m H
  have hr : 2 ≤ (finrank K Y:ℝ) := by
    have hne : finrank K Y ≠ 1 := by
      rw [show Y = _ from rfl, (cft K).finrank_subgroupField,Ne,Subgroup.index_eq_one]
      exact ht
    have := finrank_pos (R := K) (M := Y)
    exact_mod_cast (show 2 ≤ finrank K Y by omega)
  have hd : (1:ℝ) ≤ finrank ℚ K := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hB : 31 ≤ B := by linarith [logDisc_nonnegative K]
  have h1 : 1 ≤ B := by linarith
  have hb : 0 < B := by linarith
  have hbound := (quotient_log_disc m H).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hN _) (Nat.cast_nonneg _))
  obtain ⟨hp,hh,hh1⟩ := hK.2 B hB
  obtain ⟨hp',_⟩ := hY.2 B hB
  have hu := hK.1 B hB
  have hv := hY.1 B hB
  rw [← finrank_mul_finrank ℚ K (quotientField m H), Nat.cast_mul, mul_comm (finrank ℚ K:ℝ)] at hv
  have hex := (excluded_le h1 m.finite_ne_bot).trans (show _ ≤ 3/2*Real.log B*A/0.69 by
    have := Real.log_nonneg h1
    gcongr)
  refine prime_contradiction rank_or (logDisc_nonnegative K) ha he hr hbound hh
    (fun h => hh1 (by exact_mod_cast h)) hex
    (add_nonneg (selected_nonneg hb _) (selected_nonneg hb _)) hu hv ?_
  rw [hp,hp']
  have hsplit : ∀ P : PrimeTo m, P.val.IsPrime → P.val.absNorm.Prime →
      (P.val.absNorm : ℝ) ≤ B^2 → IsArithmeticFrobenius Y P.val 1 := by
    intro P hP hn hz
    have hg : Ray.label (Ray.quotient_le m H) (idealClass m P) = 1 := by
      rw [← MonoidHom.mem_ker,Ray.label_kernel]
      exact hs _ hP hn hz
    exact hg ▸ Ray.frobenius (Ray.quotient_le m H) P hP
  have hpart := tsum_perPlace_le hb m.finite
  rw [add_assoc] at hpart
  apply (mul_le_mul_of_nonneg_left hpart (Nat.cast_nonneg (finrank K Y))).trans
  rw [mul_add]
  exact add_le_add_left (ordinary_le_of_split Y m h1 hsplit) _

end TorsionFields.PrimeEstimate
