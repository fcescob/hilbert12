import Universal.Ground

/-! Tuples in the level expansion. The power is kept modulo the least common
multiple, and each original circular mean is evaluated without expanding it. -/
noncomputable section
namespace TorsionFields.Ground
open Finset Complex
open scoped Classical

variable {k n M : ℕ} {K : Type} [Field K] [Algebra K ℂ] (x : K)
  (hx : ‖algebraMap K ℂ x‖ < 1) (L : IntermediateField K ℂ) [Normal K L]

lemma four_dvd (n : ℕ) (a : Fin k → Block k) : 4 ∣ modulus n a :=
  (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..)
lemma order_dvd (n : ℕ) (a : Fin k → Block k) : n ∣ modulus n a :=
  (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..)
lemma block_dvd (n : ℕ) (a : Fin k → Block k) (i : Fin k) : (a i).m ∣ modulus n a :=
  (Finset.dvd_lcm (f := fun i => (a i).m) (mem_univ i)).trans (Nat.dvd_lcm_right ..)

instance neZero_modulus [NeZero n] (a : Fin k → Block k) : NeZero (modulus n a) := by
  refine ⟨Nat.lcm_ne_zero (Nat.lcm_ne_zero (by decide) (NeZero.ne _)) ?_⟩
  exact Finset.lcm_ne_zero_iff.mpr fun _ _ => NeZero.ne _

def shift (p : Block k) : Gal(ℂ/K) →* rootsOfUnity p.m ℂ where
  toFun σ := rootsOfUnity.mkOfPowEq _ (p.phase_pow x hx σ)
  map_one' := rootsOfUnity.coe_injective (map_one (p.phaseHom x hx))
  map_mul' σ τ := rootsOfUnity.coe_injective (map_mul (p.phaseHom x hx) σ τ)

def tuple (M : ℕ) [NeZero M] (a : Fin k → Block k) : Gal(ℂ/K) →* Product L M a :=
  (AlgEquiv.restrictNormalHom L).prod (((cyc M).comp (lifted K)).prod
    (MonoidHom.pi fun i => shift x hx (a i)))

variable {L}

def part (X : ℂ) (p : Block k) (v : rootsOfUnity p.m ℂ) :=
  ((∑ t : ZMod p.m, v.val.val ^ t.val * p.R X 1 t) / (p.m : ℂ)) /
    (Fintype.card (Block k) : ℂ)

def termAt {G : Type} (X q : ℂ) {a : Fin k → Block k} (r : Entry G M a) :=
  (d k : ℂ) * W (q ^ r.2.1.val.val) k * (1 + I ^ r.2.1.val.val) *
    ∏ j, part X (a j) (r.2.2 j)

def baseAt {G : Type} (q : ℂ) {a : Fin k → Block k} (r : Entry G M a) := 2 + q ^ r.2.1.val.val

def empty : Fin 0 → Block 0 := Fin.elim0

private lemma pow_of_dvd {z : ℂ} (hz : z^n = 1) (hd : n ∣ M) : z^M = 1 := by
  obtain ⟨t,rfl⟩ := hd
  rw [pow_mul,hz,one_pow]

variable (L) [NeZero n] {q : ℂ}

lemma image_base (hq : q^n = 1) (σ : Gal(ℂ/K)) :
    baseAt q (tuple x hx L (modulus n empty) empty σ) = 2 + σ q := by
  exact congrArg (2 + ·) (cyc_spec σ.toRingEquiv (pow_of_dvd hq (order_dvd n empty))).symm

lemma image_term (hq : q^n = 1) (σ : Gal(ℂ/K)) (a : Fin k → Block k) :
    termAt (algebraMap K ℂ x) q (tuple x hx L (modulus n a) a σ) =
      (d k : ℂ) * W (σ q) k * (1 + σ I) *
        ∏ j, (σ ((a j).C (algebraMap K ℂ x) 1) / (Fintype.card (Block k) : ℂ)) := by
  have hI : I ^ 4 = 1 := I_pow_four
  rw [termAt, show (tuple x hx L (modulus n a) a σ).2.1 = cyc (modulus n a) σ.toRingEquiv from rfl,
    ← cyc_spec σ.toRingEquiv (pow_of_dvd hq (order_dvd n a)),
    ← cyc_spec σ.toRingEquiv (pow_of_dvd hI (four_dvd n a))]
  simp only [Block.map_C x hx]; rfl

theorem image_sum (hq : q^n = 1) (σ : Gal(ℂ/K)) :
    σ (F (algebraMap K ℂ x) q) = baseAt q (tuple x hx L (modulus n empty) empty σ) +
      ∑ k : Levels n, ∑ a : Fin k.val → Block k.val,
        termAt (algebraMap K ℂ x) q (tuple x hx L (modulus n a) a σ) := by
  rw [F_truncate _ (NeZero.pos n) hq, map_add, map_add, map_ofNat, map_sum, image_base x hx L hq]
  refine congrArg (2 + σ q + ·) (sum_congr rfl fun k _ => ?_)
  rw [map_mul,map_mul,map_W,B,bit_one,map_mul,map_add,map_one,map_pow,map_div₀,
    map_sum,map_natCast,sum_div]
  have hd : σ (d k.val : ℂ) = d k.val := by
    rw [d,Hilbert12.TorsionSeparation.factorialCoeff,ofReal_div,ofReal_one,ofReal_natCast,
      map_div₀,map_one,map_natCast]
  let t (p : Block k.val) := σ (p.C (algebraMap K ℂ x) 1) / (Fintype.card (Block k.val) : ℂ)
  have hpow : (∑ p, t p) ^ k.val = ∑ a : Fin k.val → Block k.val, ∏ j, t (a j) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (κ := fun _ : Fin k.val => Block k.val) fun _ p => t p)
  rw [hd,hpow,← mul_assoc,mul_sum]
  exact sum_congr rfl fun a _ => (image_term x hx L hq σ a).symm

end TorsionFields.Ground
