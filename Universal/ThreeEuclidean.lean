import Universal.FiveArithmetic

namespace TorsionFields.Five
open NumberField

-- Balanced division rounds x / d to the nearest integer, even when d is negative.
private lemma nearest (x : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ∃ q : ℤ, (2 * (x - d * q)) ^ 2 ≤ d ^ 2 := by
  refine ⟨d.sign * x.bdiv d.natAbs, ?_⟩
  rw [← mul_assoc, Int.mul_sign_self, ← Int.bmod_eq_self_sub_mul_bdiv,
    ← sq_abs d, ← Int.natCast_natAbs]
  have h := Int.natAbs_pos.mpr hd
  have hl := Int.le_bmod (x := x) h
  have hu := Int.bmod_lt (x := x) h
  exact sq_le_sq' (by omega) (by omega)

private lemma norm_division (a : Zsqrtd 3) {b : Zsqrtd 3} (hb : b ≠ 0) :
    ∃ q : Zsqrtd 3, (a - b * q).norm.natAbs < b.norm.natAbs := by
  have hd : b.norm ≠ 0 := (Zsqrtd.norm_eq_zero
    (fun n h => Int.prime_three.not_isSquare ⟨n, h⟩) b).not.mpr hb
  obtain ⟨x, hx⟩ := nearest (a * star b).re hd
  obtain ⟨y, hy⟩ := nearest (a * star b).im hd
  let q : Zsqrtd 3 := ⟨x, y⟩
  refine ⟨q, ?_⟩
  -- Multiplying the remainder by the conjugate clears both denominators.
  let e := (a - b * q) * star b
  have he : e = a * star b - (b.norm : Zsqrtd 3) * q := by
    rw [Zsqrtd.norm_eq_mul_conj]
    dsimp only [e]
    ring
  have hr : (2 * e.re) ^ 2 ≤ b.norm ^ 2 := by simpa [he, q] using hx
  have hi : (2 * e.im) ^ 2 ≤ b.norm ^ 2 := by simpa [he, q] using hy
  have bound : 4 * |e.norm| ≤ 3 * b.norm ^ 2 := by
    rw [← abs_of_nonneg (by decide : (0 : ℤ) ≤ 4), ← abs_mul, abs_le, Zsqrtd.norm_def e]
    constructor <;> nlinarith only [hr, hi, sq_nonneg e.re, sq_nonneg e.im, sq_nonneg b.norm]
  have hlt : |e.norm| < b.norm ^ 2 := by linarith only [bound, sq_pos_of_ne_zero hd]
  dsimp only [e] at hlt
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, abs_mul, ← sq_abs b.norm, sq] at hlt
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
  exact lt_of_mul_lt_mul_right hlt (abs_nonneg _)

theorem prime_ring_pid : IsPrincipalIdealRing (Zsqrtd 3) where
  principal I := by
    by_cases h : {z : Zsqrtd 3 | z ∈ I ∧ z ≠ 0}.Nonempty
    · obtain ⟨b, ⟨hb, hb0⟩, hmin⟩ := (measure fun z : Zsqrtd 3 => z.norm.natAbs).wf.has_min _ h
      refine ⟨⟨b, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hb)⟩⟩
      intro a ha
      obtain ⟨q, hq⟩ := norm_division a hb0
      refine Ideal.mem_span_singleton.mpr ⟨q, sub_eq_zero.mp ?_⟩
      by_contra hn
      exact hmin _ ⟨I.sub_mem ha (I.mul_mem_right _ hb), hn⟩ hq
    · use 0
      rw [Submodule.span_zero_singleton, Submodule.eq_bot_iff]
      exact fun a ha => by_contra fun hn => h ⟨a, ha, hn⟩

theorem integers_pid (h : Function.Surjective realize) : IsPrincipalIdealRing (𝓞 K) := by
  let := prime_ring_pid
  exact IsPrincipalIdealRing.of_surjective realize h

end TorsionFields.Five
