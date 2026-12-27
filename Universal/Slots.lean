import Universal.Occurrence
import Universal.RealSignature
import DivisionFrobenius.Families

/-! Decompose the single bounded word supplied by the signed-ray transfer theorem
into primitive-order factors of our grid. The equality is on actual complex
field automorphisms, with the cyclotomic factor on the inverse index. -/

noncomputable section
namespace TorsionFields.Transfer
open Finset DivisionFrobenius DigitArray Realization Inputs Families Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

lemma level_root {m n : ℕ} [NeZero n] [NeZero m] (h : m ∣ n) :
    principal n ^ (n / m) = principal m := by
  unfold principal Hilbert12.TorsionSeparation.principal
  rw [← Complex.exp_nat_mul]
  congr 1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : ((n / m : ℕ) : ℂ) * m = n := by exact_mod_cast Nat.div_mul_cancel h
  rw [← mul_div_assoc, div_eq_div_iff hn hm]
  linear_combination (2 * (Real.pi : ℂ) * I) * he

lemma cyc_red {m n : ℕ} [NeZero n] [NeZero m] (h : m ∣ n) (σ : RingAut ℂ) :
    ZMod.castHom h (ZMod m) (cyc n σ).val = (cyc m σ).val := by
  apply ZMod.val_injective m
  apply (principal_primitive m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    pow_mod_of_pow_eq_one (principal_primitive m).pow_eq_one,
    ← cyc_spec σ (principal_primitive m).pow_eq_one]
  have hm := (principal_primitive m).pow_eq_one
  exact (cyc_spec (m := n) σ (show (principal m)^n = 1 by
    obtain ⟨a,ha⟩ := h
    rw [ha,pow_mul,hm,one_pow])).symm

lemma cyc_red_inv {m n : ℕ} [NeZero n] [NeZero m] (h : m ∣ n) (σ : RingAut ℂ) :
    ZMod.castHom h (ZMod m) (cyc n σ)⁻¹.val = (cyc m σ)⁻¹.val := by
  simpa only [map_inv] using cyc_red h σ⁻¹

variable {n : ℕ} (a : Input K (n+1))

/-- The input bound holds at *every* embedding, not just at the one which
selected the sign. This matters when x has other small conjugates. -/
lemma small_all (φ : K →+* ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖a.poly.eval₂ φ z - 1‖ ≤ 1 / 2 := by
  have hb (j r : ℕ) : ‖φ (a.digits j r)‖ ≤ 4 * (deg K:ℝ) * disc K := by
    unfold Input.digits
    split_ifs with h
    · have hδ := (a.2.2 ⟨j,h.1⟩ ⟨r,h.2⟩).2
      simp only [digitSet,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hδ
      exact_mod_cast hδ.2 φ
    · rw [map_zero,norm_zero]; positivity
  let ds := a.digits
  change ‖(inputPoly (deg K) (disc K) (len n) ds).eval₂ φ z - 1‖ ≤ 1 / 2
  let : Algebra K ℂ := φ.toAlgebra
  have h := norm_inputPoly_sub_one_le (deg K) (disc K) (len n) (NeZero.ne _) ds _ hb hz
  refine h.trans ?_
  rw [mul_div_assoc,two_pow_m0_div]
  have hsize : (1600 * (len n : ℝ) * deg K * disc K) ≤ 2 ^ (sk (deg K) (disc K) (len n) ^ 2) := by
    exact_mod_cast size_bound (deg K) (disc K) (len n)
  have hp : (0 : ℝ) < 2 ^ (sk (deg K) (disc K) (len n) ^ 2) := by positivity
  have hd : (1:ℝ) ≤ deg K := by exact_mod_cast deg_pos K
  have hδ : (1:ℝ) ≤ disc K := by exact_mod_cast disc_pos K
  have hl : (1:ℝ) ≤ (len n:ℝ) := by exact_mod_cast NeZero.pos (len n)
  rw [mul_one_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul hd hδ zero_le_one (by positivity)]

lemma input_scalable (x : K) (d : DigitArray.Div (len n)) : Scalable x d.1 a.poly := by
  intro φ t ht
  have h := small_all a φ t (norm_eq_one_of_pow_eq_one ht (NeZero.ne _))
  have hpos : 0 < (a.poly.eval₂ φ t).re := by
    have hb := (abs_re_le_norm (a.poly.eval₂ φ t - 1)).trans h
    rw [sub_re,one_re,abs_le] at hb
    linarith
  exact ⟨fun he => by simp [he] at hpos, fun _ _ _ => hpos⟩

abbrev raw (i : Idx (len n)) := roots (zeta (n+1)) a.poly a.nu a.aval i

def slot (x : K) (d : DigitArray.Div (len n)) : Slot x where
  m := d.val
  lo := d.one_lt
  U := a.poly
  admissible := input_scalable a x d
  r := fun v => raw a (.inl ⟨d,v⟩)
  pow := by
    intro v
    have h := roots_pow' (Nat.succ_pos n) a (.inl ⟨d,v⟩)
    change raw a (.inl ⟨d,v⟩) ^ d.val =
      a.poly.eval₂ (algebraMap K ℂ) ((principal (len n) ^ (len n / d.val)) ^ v.val.val) at h
    rw [level_root d.dvd] at h
    exact h

abbrev bitRoot := raw a (.inr ())

theorem bitRoot_sq : bitRoot a ^ 2 = algebraMap K ℂ a.bitConst :=
  roots_pow' (Nat.succ_pos n) a (.inr ())

theorem bitConst_ne : a.bitConst ≠ 0 := by
  have hn : algebraMap K ℂ a.bitConst ≠ 0 := radicand_ne_zero (Nat.succ_pos n) a (.inr ())
  exact fun h => hn (by rw [h,map_zero])

lemma split_word (x : K) (s : ZMod (len n)) :
    value a s = (∏ d : DigitArray.Div (len n),
      Hilbert12.Circular.R (slot a x d).r (ZMod.castHom d.dvd (ZMod d.1) s)) *
      bitRoot a ^ (ZMod.castHom (two_dvd_len n) (ZMod 2) s).val := by
  unfold value complexArray paperArray array
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  congr 1
  rw [Fintype.prod_unique]
  change bitRoot a ^ (ZMod.castHom (two_dvd_len n) (ZMod 2) s *
    ((1 : (ZMod 2)ˣ)⁻¹ : (ZMod 2)ˣ).val).val = _
  simp

lemma restrict_coe (σ : Gal(ℂ/K)) (z : Kb K) :
    ((σ.restrictNormal (Kb K)) z : ℂ) = σ z :=
  AlgEquiv.restrictNormal_commutes σ (Kb K) z

lemma multiplier (σ : Gal(ℂ/K)) :
    (family (K := K) n).cyc (σ.restrictNormal (Kb K)) = cyc (len n) σ.toRingEquiv := by
  have hσ := (family (K := K) n).cyc_spec (σ.restrictNormal (Kb K))
  have he := congrArg (fun z : Kb K => (z : ℂ)) hσ
  rw [restrict_coe,IntermediateField.coe_pow] at he
  have he' : σ (principal (len n)) = principal (len n) ^
      ((family (K := K) n).cyc (σ.restrictNormal (Kb K))).val.val := he
  apply Units.ext
  apply ZMod.val_injective _
  apply (principal_primitive (len n)).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact he'.symm.trans (cyc_spec σ.toRingEquiv (principal_primitive (len n)).pow_eq_one)

/-- The frequency-one character factors through the primitive orders and the bit. -/
theorem split_phase (x : K) (σ : Gal(ℂ/K)) :
    (((family n).lamPow a 1 (σ.restrictNormal (Kb K)) : Kb K) : ℂ) =
      (σ (bitRoot a) / bitRoot a) *
        ∏ d : DigitArray.Div (len n), phaseOf (slot a x d).r σ.toRingEquiv := by
  rw [CircularFamily.lamPow_apply, Circular.rpow,
    (ZMod.val_eq_one (by unfold len; omega : 1 < len n) 1).mpr rfl,pow_one]
  change (((σ.restrictNormal (Kb K)) ((family n).A a
    (((family n).cyc (σ.restrictNormal (Kb K)))⁻¹.val * 1)) / (family n).A a 1 : Kb K) : ℂ) = _
  rw [IntermediateField.coe_div,restrict_coe,multiplier,mul_one,
    family_A,family_A,split_word a x,split_word a x,map_mul,map_prod]
  have ht : (cyc 2 σ.toRingEquiv)⁻¹.val = 1 := zmod_two_unit _ (Units.isUnit _)
  simp only [cyc_red_inv,ht,map_one,show (1 : ZMod 2).val = 1 by decide,
    pow_one,phaseOf,AlgEquiv.coe_ringEquiv, Finset.prod_div_distrib]
  rw [div_mul_div_comm,mul_comm (σ (bitRoot a)), mul_comm (bitRoot a)]
  rfl

def prepend {ι T : Type} [Fintype ι] (t : T) (s : ι → T) :
    Fin (Fintype.card ι + 1) → T :=
  Fin.cons t (s ∘ (Fintype.equivFin ι).symm)

lemma prod_prepend {ι T : Type} [Fintype ι] (t : T) (s : ι → T) (f : T → ℂ) :
    ∏ j, f (prepend t s j) = f t * ∏ j, f (s j) := by
  rw [Fin.prod_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  exact congrArg (f t * ·) (Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ => rfl)

omit [NumberField K] in
private lemma pack {ι : Type} [Fintype ι] {x : K} {χ : Gal(ℂ/K) → ℂ}
    (b : Fin 2) (t : Slot x) (s : ι → Slot x)
    (h : ∀ σ : Gal(ℂ/K), χ σ = eps σ.toRingEquiv ^ b.val * phaseOf t.r σ.toRingEquiv *
      ∏ j, phaseOf (s j).r σ.toRingEquiv) : Supplied x χ := by
  refine ⟨b, Fintype.card ι + 1, prepend t s, fun σ => ?_⟩
  rw [h, mul_assoc]
  exact congrArg (eps σ.toRingEquiv ^ b.val * ·)
    (prod_prepend t s (fun z => phaseOf z.r σ.toRingEquiv)).symm

/-- The sign on the remaining quadratic slot is the sign of the desired
character at every small real place. Consequently only one global bit is needed. -/
theorem supplied {x : K} {χ : Gal(ℂ/K) → ℂ}
    (hχ : ∀ σ : Gal(ℂ/K), χ σ =
      (((family n).lamPow a 1 (σ.restrictNormal (Kb K)) : Kb K) : ℂ))
    (hc : EvenAtSmall x χ) : Supplied x χ := by
  have hr {v : K →+* ℝ} (hv : |v x| ≤ 1) {σ : Gal(ℂ/K)} (hσ : realAction K v σ) :
      χ σ = σ (bitRoot a) / bitRoot a := by
    rw [hχ,split_phase a x,prod_eq_one (fun i _ => (slot a x i).phaseOf_realAction hv hσ),
      mul_one]
  obtain ⟨b,t,ht⟩ := quadratic_slot (x := x) (bitConst_ne a) (bitRoot_sq a)
    (fun v w hv hw σ τ hσ hτ =>
      (hr hv hσ).symm.trans ((hc v w hv hw σ τ hσ hτ).trans (hr hw hτ)))
  apply pack b t (slot a x)
  intro σ
  rw [hχ,split_phase a x,ht]

end TorsionFields.Transfer
