import Research.Compact
import Research.Frequencies

/-! Prefix evaluations are finite-valued, and Galois acts on the entire
prime-square window by a permutation. No continuity of the automorphism
of the complex field is used. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet
open Finset Filter Topology
namespace Code
variable (C : Code)

/-- The extra sparsity condition is imposed without choosing an input field. -/
theorem sparse_codes : ∃ D : Code, D.packet = C.packet ∧ StrictMono D.prime ∧ D.Sparse := by
  obtain ⟨D,hd,hm,hb,_⟩ := codes_exist_for C.packet C.exhaustive (fun i => 2^i)
  refine ⟨D,hd,hm, .of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))⟩
  rw [div_pow,one_pow,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hb i).le)

def windowValue (X : ℂ) (k : ℕ) (a : C.Window k) : ℂ :=
  ∑ i : Fin k, C.term i.val X (a i).val

lemma term_window_nat (X : ℂ) (n i : ℕ) :
    C.term i X n = (scale i (C.packet i) : ℂ) * ∑ z : (C.packet i).Tag,
      if C.Hit n i z then (C.packet i).value X z else 0 := by
  unfold term
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => ?_)
  rw [kernel_hit _ (pow_pos (C.isPrime i).pos _),ite_mul,one_mul,zero_mul]
  exact if_congr Iff.rfl rfl rfl

lemma window_at (X : ℂ) {k n : ℕ} (a : C.Window k)
    (ha : ∀ i : Fin k, ∀ z : (C.packet i.val).Tag, (a i = ↑(C.residue i.val z)) ↔ C.Hit n i.val z)
    (hk : ∀ i, k ≤ i → ∀ z, ¬C.Hit n i z) : C.windowValue X k a = C.wave X n := by
  rw [wave,tsum_eq_sum (s := range k),← Fin.sum_univ_eq_sum_range]
  · refine sum_congr rfl fun i _ => ?_
    rw [C.term_at_residue,C.term_window_nat]
    exact congrArg (_ * ·) (sum_congr rfl fun z _ => if_congr (ha i z) rfl rfl)
  · intro i hi
    rw [C.term_window_nat,sum_eq_zero,mul_zero]
    exact fun z _ => ite_eq_right (hk i (not_lt.mp (mt mem_range.mpr hi)) z)

lemma window_regular (X : ℂ) {k n : ℕ} (h : ¬C.exceptional k n) :
    C.windowValue X k (n : C.Window k) = C.wave X n := by
  refine C.window_at X _ (fun i z => ?_) (fun i hi z hh => h ⟨i,hi,(C.hit_order hh).1⟩)
  rw [Pi.natCast_apply,ZMod.natCast_eq_natCast_iff]; rfl

lemma eventually_no_hit (n : ℕ) : ∀ᶠ k in atTop, ∀ i, k ≤ i → ∀ z, ¬C.Hit n i z := by
  filter_upwards [eventually_gt_atTop ((C.factors n).sup id)] with k h i hi z hz
  exact (not_lt_of_ge (le_sup (f := id) (C.hit_mem hz))) (h.trans_le hi)

private def digit (i : ℕ) (z : (C.packet i).Tag) : (ZMod (C.prime i ^ 2))ˣ :=
  ZMod.unitOfCoprime (C.encode i z).val.val ((ZMod.val_coe_unit_coprime _).pow_right 2)

private lemma digit_mul (i : ℕ) (z a : (C.packet i).Tag) :
    (C.digit i z).val * C.residue i a = ↑(C.residue i (z*a)) := by
  rw [digit,ZMod.coe_unitOfCoprime,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  change C.Hit ((C.encode i z).val.val * C.residue i a) i (z*a)
  rw [residue, mul_left_comm, C.hit_at_multiple, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, map_mul, Units.val_mul]

private def windowPerm (k : ℕ) (z : C.Labels) : C.Window k ≃ C.Window k where
  toFun a i := (C.digit i.val (z i.val)).val * a i
  invFun a i := (C.digit i.val (z i.val))⁻¹.val * a i
  left_inv a := funext fun i => Units.inv_mul_cancel_left (C.digit i (z i)) (a i)
  right_inv a := funext fun i => Units.mul_inv_cancel_left (C.digit i (z i)) (a i)

variable {K : Type} [Field K] [Algebra K ℂ] {x : K} (hx : ‖algebraMap K ℂ x‖ < 1)

include hx in
/-- Equality in law at finite cutoffs is an exact permutation identity. -/
theorem window_action (σ : Gal(ℂ/K)) (k : ℕ) : ∃ e : C.Window k ≃ C.Window k,
    ∀ a, σ (C.windowValue (algebraMap K ℂ x) k a) = C.windowValue (algebraMap K ℂ x) k (e a) := by
  let z := C.rotations hx σ
  refine ⟨C.windowPerm k z,fun a => ?_⟩
  rw [windowValue,windowValue,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [C.term_at_residue,C.term_at_residue,map_mul,map_ratCast,map_sum]
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft (z i)) _ _ fun t => ?_)
  have he : (C.windowPerm k z a i = ↑(C.residue i (z i * t))) ↔ (a i = ↑(C.residue i t)) := by
    rw [← C.digit_mul]
    exact (C.digit i (z i)).isUnit.mul_right_inj
  rw [apply_ite σ, map_zero,C.map_packet hx]
  exact if_congr he.symm rfl rfl

end Code
end TorsionFields.RayWave
