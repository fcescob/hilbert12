import Research.Geometry.DyadicRaysIdeal
import Research.Geometry.RayMonoid

/-! For rational ideals the signed ray relation at `N∞` is congruence
of their positive generators modulo `N`. Without imposing the sign, the
same congruence is still sufficient. -/
namespace TorsionFields.Geometry.Dyadic
open Hilbert12 Hilbert12.RationalProofParts NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

private lemma span_norm (a : Id ℚ) :
    spanSingleton (𝓞 ℚ)⁰ (a.val.absNorm : ℚ) = (a.val : Fractional ℚ) :=
  rank_one_spanSingleton_absNorm (Module.finrank_self ℚ) _ (nonZeroDivisors.coe_ne_zero a)

private lemma sub_mem_iff (m : Modulus ℚ) (a b : ℕ) :
    (a : ℚ) - b ∈ (m.finite : Fractional ℚ) ↔ Nat.ModEq m.finite.absNorm a b := by
  rw [← rank_one_spanSingleton_absNorm (Module.finrank_self ℚ) m.finite m.finite_ne_bot,
    mem_spanSingleton, Nat.ModEq.comm, Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨k, hk⟩ := (rankOne_integral_iff_intCast (Module.finrank_self ℚ) (z : ℚ)).mp z.property
    refine ⟨k, Rat.intCast_injective ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      hk, mul_comm]
    exact hz.symm
  · rintro ⟨k, hk⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    rw [Algebra.smul_def, map_intCast, mul_comm]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℚ) hk.symm

/-- The sign at infinity forces the ratio of the two ideals to use the
positive generators, even for ideals that meet the finite modulus. -/
theorem exists_modulus (N : ℕ) (hN : 0 < N) :
    ∃ m : Modulus ℚ, ∀ a b : Id ℚ, Related m a b →
      Nat.ModEq N (Ideal.absNorm a.val) (Ideal.absNorm b.val) := by
  obtain ⟨d, hd⟩ := exists_ideal N hN
  let w := algebraMap ℚ ℝ
  let m : Modulus ℚ := ⟨d.val, nonZeroDivisors.coe_ne_zero d, {w}⟩
  refine ⟨m, ?_⟩
  intro a b hab
  obtain ⟨α, hpos, ha, hcong⟩ := (related_iff m a b).mp hab
  rw [← span_norm b, spanSingleton_mul_spanSingleton] at ha hcong
  have hi : IsIntegral ℤ ((α : ℚ) * b.val.absNorm) := by
    have hx : (α : ℚ) * b.val.absNorm ∈ (a.val : Fractional ℚ) := by
      rw [ha]
      exact mem_spanSingleton_self _ _
    obtain ⟨x, _, hx⟩ := (mem_coeIdeal _).mp hx
    rw [← hx]
    exact x.property
  have hp : 0 < w ((α : ℚ) * b.val.absNorm) := by
    rw [map_mul, map_natCast]
    exact mul_pos (hpos w (Finset.mem_singleton_self w))
      (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors b))
  have he := rankOne_positive_generator_is_norm (Module.finrank_self ℚ) a.val w _ hp hi ha.symm
  rw [sub_mul, one_mul, he, spanSingleton_le_iff_mem] at hcong
  rw [← hd]
  exact (sub_mem_iff m _ _).mp hcong

/-- The positive rational ratio witnesses the relation for any choice of signs. -/
theorem exists_level (m : Modulus ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ a b : Id ℚ,
      Nat.ModEq N (Ideal.absNorm a.val) (Ideal.absNorm b.val) → Related m a b := by
  refine ⟨m.finite.absNorm, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr m.finite_ne_bot), ?_⟩
  intro a b hab
  have ha := Ideal.absNorm_pos_of_nonZeroDivisors a
  have hb := Ideal.absNorm_pos_of_nonZeroDivisors b
  let α : ℚ := (a.val.absNorm : ℚ) / b.val.absNorm
  have hα : α ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')
  have he : α * b.val.absNorm = (a.val.absNorm : ℚ) :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')
  refine (related_iff m a b).mpr ⟨Units.mk0 α hα, ?_, ?_, ?_⟩
  · intro w _
    change 0 < w ((a.val.absNorm : ℚ) / b.val.absNorm)
    rw [map_div₀, map_natCast, map_natCast]
    exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  · rw [← span_norm b, spanSingleton_mul_spanSingleton, Units.val_mk0, he, span_norm]
  · rw [← span_norm b, spanSingleton_mul_spanSingleton, Units.val_mk0, sub_mul, one_mul,
      he, spanSingleton_le_iff_mem]
    exact (sub_mem_iff m _ _).mpr hab

#print axioms exists_modulus
#print axioms exists_level
end TorsionFields.Geometry.Dyadic
