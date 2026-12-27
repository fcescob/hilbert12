import Universal.Point
import Universal.LocalFrobenius

/-! Section 7.2: the finite linear system for the monodromy of the analytic germ. -/

noncomputable section
namespace TorsionFields
open Finset

variable {k m n : ℕ}

private def windChar (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ :=
  AddChar.zmodChar m (principal_primitive m).pow_eq_one

private lemma windChar_injective (m : ℕ) [NeZero m] : Function.Injective (windChar m) :=
  fun a b h => ZMod.val_injective m ((principal_primitive m).pow_inj a.val_lt b.val_lt h)

private lemma turn_eq_char [NeZero m] (hm : 1 < m) (t : ℤ) :
    turn m t = windChar m t := by
  have h : windChar m 1 = principal m := by
    change principal m ^ (1 : ZMod m).val = _
    rw [(ZMod.val_eq_one hm 1).mpr rfl, pow_one]
  simpa only [turn, zsmul_eq_mul, mul_one, h] using ((windChar m).map_zsmul_eq_zpow t 1).symm

/-- The inverse-residue product of the twists is the character of a linear form
in the integer windings, including negative windings. -/
theorem Block.twist_R_one (p : Block k) (X : ℂ) (D : ℂ → ℤ) :
    Hilbert12.Circular.R (p.twist X D) 1 = principal p.m ^
      (∑ v : (ZMod p.m)ˣ, v⁻¹.val * (D (p.arg X v) : ZMod p.m)).val := by
  let z := windChar p.m
  let f (v : (ZMod p.m)ˣ) := v⁻¹.val * (D (p.arg X v) : ZMod p.m)
  have hz : z (∑ v, f v) = ∏ v, z (f v) :=
    map_prod z.toMonoidHom (fun v => Multiplicative.ofAdd (f v)) univ
  change Hilbert12.Circular.R (p.twist X D) 1 = z (∑ v, f v)
  rw [hz, Hilbert12.Circular.R]
  refine prod_congr rfl fun v _ => ?_
  rw [one_mul, twist, turn_eq_char p.lo, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

/-- The right sides of the linear system add under composition, even though
individual radical defects need not be characters. -/
theorem Block.frobIndex_mul (p : Block k) (σ τ : Gal(ℂ/K)) :
    p.frobIndex x hx (σ * τ) = p.frobIndex x hx σ + p.frobIndex x hx τ := by
  have he (ρ : Gal(ℂ/K)) : windChar p.m (p.frobIndex x hx ρ) = p.phaseHom x hx ρ :=
    (p.phase_eq_frobIndex x hx ρ).symm
  apply windChar_injective p.m
  rw [AddChar.map_add_eq_mul, he, he, he, map_mul]

/-- Equation (wind), indexed by the slope `c = b - 1`. Thus a radicand shared
by different blocks, even of different orders, has only one unknown `D c`. -/
def WindCongruences (n : ℕ) (σ : Gal(ℂ/K)) (D : ℂ → ℤ) : Prop :=
  D 0 = 0 ∧ (-1 : ℂ) ^ D (-2) = eps σ.toRingEquiv ∧
    ∀ k ≤ n, ∀ p : Block k,
      (∑ v : (ZMod p.m)ˣ, v⁻¹.val * (D (p.arg (algebraMap K ℂ x) v) : ZMod p.m)) =
        p.frobIndex x hx σ

theorem matches_iff_windCongruences (n : ℕ) (σ : Gal(ℂ/K)) (D : ℂ → ℤ) :
    Matches (algebraMap K ℂ x) n σ.toRingEquiv D ↔ WindCongruences x hx n σ D := by
  unfold Matches WindCongruences
  rw [turn, (principal_primitive 2).eq_neg_one_of_two_right]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun _ => forall_congr' fun p => ?_
  rw [p.twist_R_one, p.phase_eq_frobIndex x hx]
  exact (windChar_injective p.m).eq_iff

variable {x hx} {σ τ : Gal(ℂ/K)} {D E : ℂ → ℤ}

/-- Add the same slope coordinates, without permuting or choosing any roots. -/
theorem WindCongruences.add (hD : WindCongruences x hx n σ D)
    (hE : WindCongruences x hx n τ E) : WindCongruences x hx n (σ * τ) (D + E) := by
  refine ⟨by rw [Pi.add_apply, hD.1, hE.1, zero_add], ?_, fun k hk p => ?_⟩
  · rw [Pi.add_apply, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), hD.2.1, hE.2.1]
    exact (map_mul (epsHom.comp (lifted K)) σ τ).symm
  · simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, hD.2.2 k hk p,
      hE.2.2 k hk p, p.frobIndex_mul x hx]

variable (hx)

include hx in
theorem Matches.add (hD : Matches (algebraMap K ℂ x) n σ.toRingEquiv D)
    (hE : Matches (algebraMap K ℂ x) n τ.toRingEquiv E) :
    Matches (algebraMap K ℂ x) n (σ * τ).toRingEquiv (D + E) := by
  rw [matches_iff_windCongruences x hx] at hD hE ⊢
  exact hD.add hE

/-- A common modulus for every coordinate, including the sign at levels below 2. -/
theorem Matches.mod_factorial {X : ℂ} {ρ : RingAut ℂ} (hD : Matches X n ρ D) :
    Matches X n ρ (fun c => D c % ((max n 2).factorial : ℤ)) := by
  have he (m : ℕ) [NeZero m] (hm : 1 < m) (hle : m ≤ max n 2) (c : ℂ) :
      turn m (D c % ((max n 2).factorial : ℤ)) = turn m (D c) := by
    rw [turn_eq_char hm, turn_eq_char hm]
    apply congrArg (windChar m)
    rw [ZMod.intCast_eq_intCast_iff]
    exact (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (NeZero.pos m) hle))
  refine ⟨by simp only [hD.1, Int.zero_emod],
    (he 2 (by decide) (le_max_right _ _) _).trans hD.2.1, fun k hk p => ?_⟩
  rw [← hD.2.2 k hk p]
  exact congrArg (fun r => Hilbert12.Circular.R r 1) (funext fun v =>
    he p.m p.lo (p.hi.trans (hk.trans (le_max_left _ _))) (p.arg X v))

variable (x)

/-- The finite search over active slopes and nonnegative representatives below
`(max n 2)!` contains an actual simultaneous solution. -/
theorem exists_windCongruences (n : ℕ) (σ : Gal(ℂ/K)) :
    ∃ D : ℂ → ℤ, WindCongruences x hx n σ D ∧
      (∀ c, 0 ≤ D c ∧ D c < ((max n 2).factorial : ℤ)) ∧
      (∀ c, ¬ Active (algebraMap K ℂ x) n c → D c = 0) ∧ (Function.support D).Finite := by
  obtain ⟨D, hD, hzero⟩ := exists_matches x hx n σ
  have hpos : 0 < ((max n 2).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
  have hoff (c : ℂ) (hc : ¬ Active (algebraMap K ℂ x) n c) :
      D c % ((max n 2).factorial : ℤ) = 0 := by rw [hzero c hc, Int.zero_emod]
  refine ⟨_, (matches_iff_windCongruences x hx n σ _).mp hD.mod_factorial,
    fun c => ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩, hoff, ?_⟩
  exact (finite_active (algebraMap K ℂ x) n).subset fun c hc =>
    Classical.byContradiction fun hn => hc (hoff c hn)

variable {x hx}

/-- Every finitely supported solution realizes the arithmetic action by one loop
for all the torsion arguments at this level. No particular radical lift is required. -/
theorem WindCongruences.point_rule [NeZero n] (hD : WindCongruences x hx n σ D)
    (hf : (Function.support D).Finite) :
    ∃ γ : Path (1 : ℂ) 1, Winds (algebraMap K ℂ x) γ D ∧
      ∀ q : ℂ, q ^ n = 1 →
        let q' := q ^ (cyc n σ.toRingEquiv).val.val
        Continues γ (germ (algebraMap K ℂ x) q') (rolled n (algebraMap K ℂ x) q' D) ∧
          σ (F (algebraMap K ℂ x) q) = rolled n (algebraMap K ℂ x) q' D 1 := by
  have hM := (matches_iff_windCongruences x hx n σ D).mpr hD
  obtain ⟨γ, hγ⟩ := exists_winds hx hf hD.1
  refine ⟨γ, hγ, fun q hq => ⟨hγ.continues hx (NeZero.pos n) ?_, map_F_of_matches x hx hM hq⟩⟩
  rw [pow_right_comm, hq, one_pow]

end TorsionFields
