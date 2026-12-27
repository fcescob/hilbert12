import Research.Packet

noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet
open Finset Complex

namespace Packet
variable (P : Packet)

private lemma two_dvd_width : 2 ∣ P.width :=
  dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _

private lemma block_dvd_width (p : Block P.k) : p.m ∣ P.width :=
  dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos _) p.hi) _

private lemma pow_width {m : ℕ} (hm : m ∣ P.width) {z : ℂ} (hz : z ^ m = 1) :
    z ^ P.width = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hz).trans hm)

private lemma tag_pow (z : P.Tag) : z.val.val ^ P.width = 1 :=
  (mem_rootsOfUnity' _ _).mp z.property

theorem twist_one : P.twist 1 = P.u := by
  have hw : 1 < P.width := by unfold width; have := Nat.factorial_pos P.k; omega
  simp only [twist, Units.val_one, (ZMod.val_eq_one hw 1).mpr rfl, Nat.cast_one, one_mul]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

theorem character_pow (σ : Gal(ℂ/K)) : P.character x hx σ ^ P.width = 1 := by
  rw [character, modeHom_apply, mode, mul_pow, pow_right_comm,
    P.pow_width P.two_dvd_width (eps_sq _), one_pow, one_mul, ← prod_pow]
  refine prod_eq_one fun j _ => ?_
  rw [pow_right_comm, P.pow_width (P.block_dvd_width _) ((P.u.2 j).1.phase_pow x hx σ), one_pow]

include hx in
theorem value_integral (z : P.Tag) : IsIntegral K (P.value (algebraMap K ℂ x) z) := by
  have hi : IsIntegral K I := by
    apply IsIntegral.of_pow (show 0 < 4 by decide)
    rw [I_pow_four]
    exact isIntegral_one
  have hz : IsIntegral K z.val.val := by
    apply IsIntegral.of_pow (NeZero.pos P.width)
    rw [P.tag_pow]
    exact isIntegral_one
  unfold value weight
  refine IsIntegral.sum _ fun a _ => IsIntegral.mul ?_ (hz.pow _)
  refine IsIntegral.mul (hi.pow _) (IsIntegral.prod _ fun j _ => ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ((((P.twist a).2 j).1.R_isIntegral x hx _).mul (isIntegral_natCast _).inv).mul
    (isIntegral_natCast _).inv

/-- The packet's cyclotomic permutation reduces to the letter's own permutation. -/
private lemma reduce_index (p : Block P.k) (τ : RingAut ℂ) (a : (ZMod P.width)ˣ) :
    ((cyc P.width τ * a).val.val : ZMod p.m) = (cyc p.m τ).val * (a.val.val : ZMod p.m) := by
  have hc : (ZMod.cast (cyc P.width τ).val : ZMod p.m) = (cyc p.m τ).val := by
    have hp := principal_primitive p.m
    apply ZMod.val_injective p.m
    apply hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [ZMod.cast_eq_val, ZMod.val_natCast,
      pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hp.pow_eq_one, ← cyc_spec τ hp.pow_eq_one]
    exact (cyc_spec τ (P.pow_width (P.block_dvd_width p) hp.pow_eq_one)).symm
  rw [Units.val_mul, ZMod.natCast_val, ZMod.cast_mul (P.block_dvd_width p), hc, ZMod.natCast_val]

private lemma eps_pow_unit (τ : RingAut ℂ) (a : (ZMod P.width)ˣ) : eps τ ^ a.val.val = eps τ := by
  have ha := Nat.coprime_two_right.mp ((ZMod.val_coe_unit_coprime a).of_dvd_right P.two_dvd_width)
  exact (pow_eq_pow_of_modEq (show a.val.val ≡ 1 [MOD 2] from Nat.odd_iff.mp ha)
    (eps_sq τ)).trans (pow_one _)

include hx in
private lemma map_twisted_R (σ : Gal(ℂ/K)) (a : (ZMod P.width)ˣ) (p : Block P.k) (r : ZMod p.m) :
    σ (p.R (algebraMap K ℂ x) 1 ((a.val.val : ZMod p.m) * r)) =
      (p.phase (algebraMap K ℂ x) σ.toRingEquiv ^ r.val) ^ (cyc P.width σ.toRingEquiv * a).val.val *
      p.R (algebraMap K ℂ x) 1 (((cyc P.width σ.toRingEquiv * a).val.val : ZMod p.m) * r) := by
  rw [p.map_R x hx, ← mul_assoc, ← P.reduce_index p σ.toRingEquiv a]
  congr 1
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ (p.phase_pow x hx σ)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, mul_comm]

private lemma map_weight (σ : Gal(ℂ/K)) (a : (ZMod P.width)ˣ) :
    σ (weight (algebraMap K ℂ x) (P.twist a)) =
      P.character x hx σ ^ (cyc P.width σ.toRingEquiv * a).val.val *
      weight (algebraMap K ℂ x) (P.twist (cyc P.width σ.toRingEquiv * a)) := by
  have hi : σ I = eps σ.toRingEquiv * I := map_I σ.toRingEquiv
  simp only [weight, twist, map_mul, map_pow, hi, map_prod, map_div₀, map_natCast,
    P.map_twisted_R x hx σ, mul_div_assoc, prod_mul_distrib, character, modeHom_apply,
    mode, mul_pow, ← prod_pow]
  rw [pow_right_comm (eps σ.toRingEquiv) P.u.1.val _, P.eps_pow_unit]
  exact mul_mul_mul_comm _ _ _ _

/-- Reindexing cancels the cyclotomic action, leaving translation by the word character. -/
theorem value_action (σ : Gal(ℂ/K)) (z z' : P.Tag)
    (h : z'.val.val = z.val.val * P.character x hx σ) :
    σ (P.value (algebraMap K ℂ x) z) = P.value (algebraMap K ℂ x) z' := by
  rw [value, value, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (cyc P.width σ.toRingEquiv)) _ _ fun a => ?_
  have hz : σ (z.val.val ^ a.val.val) = z.val.val ^ (cyc P.width σ.toRingEquiv * a).val.val :=
    cyc_pow σ.toRingEquiv (P.tag_pow z) a.val
  rw [Equiv.coe_mulLeft, map_mul, P.map_weight x hx σ, hz, h, mul_pow]
  ac_rfl

end Packet
end TorsionFields.RayWave
