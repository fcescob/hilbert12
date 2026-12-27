import Research.Packet

noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet
open Finset

/-- The order of the residue unit group is a multiple of the packet width. -/
private theorem tag_embedding (P : Packet) {p : ℕ} (hp : p.Prime)
    (h : p ≡ 1 [MOD P.width]) :
    ∃ e : P.Tag →* (ZMod p)ˣ, Function.Injective e := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at hg
  have hd : P.width ∣ orderOf g := hg ▸ (Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm
  let H := Subgroup.zpowers (g ^ (orderOf g / P.width))
  have he : Nat.card P.Tag = Nat.card H := by
    unfold H
    rw [Packet.Tag, Complex.card_rootsOfUnity, Nat.card_zpowers,
      orderOf_pow_orderOf_div (orderOf_pos g).ne' hd]
  let e := mulEquivOfCyclicCardEq he
  exact ⟨H.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

/-- The stream is free to repeat packets. Its primes may exceed any prescribed
sequence of lower bounds while remaining strictly increasing. -/
theorem codes_exist_for (packet : ℕ → Packet) (h : Function.Surjective packet)
    (lower : ℕ → ℕ) : ∃ C : Code, C.packet = packet ∧ StrictMono C.prime ∧
      (∀ i, lower i < C.prime i) ∧ (∀ i, C.prime i ≡ 1 [MOD (packet i).width]) := by
  choose q hq hgt hmod using fun i m =>
    Nat.exists_prime_gt_modEq_one (max m (lower i)) (NeZero.ne (packet i).width)
  let prev : ℕ → ℕ := Nat.rec 0 fun i r => q i r
  let p (i : ℕ) := q i (prev i)
  have hs : StrictMono p := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (le_max_left (prev (i + 1)) _) (hgt (i + 1) (prev (i + 1)))
  choose e he using fun i => tag_embedding (packet i) (hq i (prev i)) (hmod i (prev i))
  exact ⟨⟨packet, h, p, fun i => hq i (prev i), hs.injective, e, he⟩, rfl, hs,
    fun i => lt_of_le_of_lt (le_max_right _ _) (hgt i (prev i)), fun i => hmod i (prev i)⟩

theorem codes_exist : Nonempty Code := by
  let : Nonempty Packet := ⟨⟨2, le_rfl, (0, fun _ => ⟨zeroBlock (k := 2) le_rfl, 0⟩)⟩⟩
  let : Countable Packet := Function.Injective.countable
    (f := fun P : Packet => (⟨P.k, P.u⟩ : Σ k, Word k)) (by
      rintro ⟨k, _, u⟩ ⟨l, _, v⟩ he
      cases he
      rfl)
  obtain ⟨packet, h⟩ := exists_surjective_nat Packet
  obtain ⟨C, _⟩ := codes_exist_for packet h (fun _ => 0)
  exact ⟨C⟩

namespace Code
variable (C : Code)

private theorem coprime {i j : ℕ} (h : i ≠ j) : (C.prime i).Coprime (C.prime j) :=
  (Nat.coprime_primes (C.isPrime i) (C.isPrime j)).mpr (C.distinct.ne h)

/-- Prescribe arbitrary residue units on `S`, without introducing any prime
of valuation one. The extra full period makes the CRT representative positive
also for the empty set. -/
private theorem lift_units (S : Finset ℕ) (u : ∀ i, (ZMod (C.prime i))ˣ) :
    ∃ b : ℕ, 0 < b ∧ (∀ i ∈ S, (b : ZMod (C.prime i)) = (u i).val) ∧
      (∀ i, C.prime i ∣ b → C.prime i ^ 2 ∣ b) := by
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset (fun i => (u i).val.val) C.prime S
    (fun i _ => (C.isPrime i).ne_zero) (fun _ _ _ _ h => C.coprime h)
  let a := r + ∏ i ∈ S, C.prime i
  let d := ∏ i ∈ S, (C.prime i - 1)
  have ha : 0 < a := Nat.add_pos_right r (prod_pos fun i _ => (C.isPrime i).pos)
  have hd : 0 < d := prod_pos fun i _ => Nat.sub_pos_of_lt (C.isPrime i).one_lt
  refine ⟨a ^ (d + 1), pow_pos ha _, ?_, ?_⟩
  · intro i hi
    let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
    have he : (a : ZMod (C.prime i)) = (u i).val := by
      unfold a
      rw [Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem C.prime hi), add_zero,
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hr i hi), ZMod.natCast_zmod_val]
    have hi' : C.prime i - 1 ∣ d := dvd_prod_of_mem (fun j => C.prime j - 1) hi
    obtain ⟨m, hm⟩ := hi'
    rw [Nat.cast_pow, he, pow_succ, hm, pow_mul,
      ZMod.pow_card_sub_one_eq_one (u i).ne_zero, one_pow, one_mul]
  · intro i hi
    exact pow_dvd_pow_of_dvd_of_le ((C.isPrime i).dvd_of_dvd_pow hi) (Nat.succ_le_succ hd)

theorem multiplier_exists (S : Finset ℕ) (z : C.Labels) : ∃ b, C.Multiplier S z b :=
  C.lift_units S (fun i => C.encode i (z i))

theorem hit_at_multiple (i t : ℕ) (a : (C.packet i).Tag) :
    C.Hit (C.prime i * t) i a ↔ (t : ZMod (C.prime i)) = (C.encode i a).val := by
  rw [Hit, residue, sq, Nat.ModEq.mul_left_cancel_iff' (C.isPrime i).ne_zero,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- The cofactor of each selected prime must be divided out of its prescribed
unit before lifting. This ensures the label is exact modulo the prime square. -/
theorem mark_exists (S : Finset ℕ) (z : C.Labels) : ∃ n, C.Mark S z n := by
  let v (i : ℕ) := ZMod.unitOfCoprime (∏ j ∈ S.erase i, C.prime j)
    (show Nat.Coprime _ (C.prime i) from Nat.Coprime.prod_left fun _ hj =>
      C.coprime (mem_erase.mp hj).1)
  obtain ⟨b, hb, hu, hs⟩ := C.lift_units S (fun i => (v i)⁻¹ * C.encode i (z i))
  refine ⟨(∏ i ∈ S, C.prime i) * b, mul_pos (prod_pos fun i _ => (C.isPrime i).pos) hb, ?_, ?_⟩
  · intro i hi
    rw [← mul_prod_erase S C.prime hi, mul_assoc, C.hit_at_multiple, Nat.cast_mul, hu i hi]
    change (v i).val * ((v i)⁻¹ * C.encode i (z i)).val = _
    rw [← Units.val_mul, mul_inv_cancel_left]
  · intro i hi hdiv
    have hc : (C.prime i).Coprime (∏ j ∈ S, C.prime j) :=
      Nat.Coprime.prod_right fun j hj => C.coprime (ne_of_mem_of_not_mem hj hi).symm
    exact dvd_mul_of_dvd_right (hs i (hc.dvd_of_dvd_mul_left hdiv)) _

theorem mark_mul {S : Finset ℕ} {u z : C.Labels} {n b : ℕ}
    (h : C.Mark S u n) (hb : C.Multiplier S z b) : C.Mark S (z * u) (b * n) := by
  refine ⟨mul_pos hb.1 h.1, ?_, ?_⟩
  · intro i hi
    refine Nat.ModEq.trans (Nat.ModEq.mul_left b (h.2.1 i hi)) ?_
    change C.Hit (b * C.residue i (u i)) i ((z * u) i)
    rw [residue, mul_left_comm, C.hit_at_multiple, Nat.cast_mul, hb.2.1 i hi,
      ZMod.natCast_zmod_val, Pi.mul_apply, map_mul, Units.val_mul]
  · intro i hi hdiv
    rcases (C.isPrime i).dvd_mul.mp hdiv with h₁ | h₂
    · exact dvd_mul_of_dvd_left (hb.2.2 i h₁) _
    · exact dvd_mul_of_dvd_right (h.2.2 i hi h₂) _

theorem mark_hit {S : Finset ℕ} {z : C.Labels} {n : ℕ} (h : C.Mark S z n)
    (i : ℕ) (a : (C.packet i).Tag) : C.Hit n i a ↔ i ∈ S ∧ a = z i := by
  constructor
  · intro ha
    have hi : i ∈ S := by
      by_contra hn
      have hd : C.prime i ∣ n := Nat.modEq_zero_iff_dvd.mp <|
        (Nat.ModEq.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)) ha).trans
          (dvd_mul_right (C.prime i) _).modEq_zero_nat
      have hzero : C.Hit (C.prime i * 0) i a := by
        rw [mul_zero]
        exact (h.2.2 i hn hd).zero_modEq_nat.trans ha
      let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
      exact (C.encode i a).ne_zero (((C.hit_at_multiple i 0 a).mp hzero).symm.trans Nat.cast_zero)
    refine ⟨hi, C.faithful i (Units.ext ?_)⟩
    have he := (C.hit_at_multiple i (C.encode i a).val.val (z i)).mp
      ((Nat.ModEq.symm ha).trans (h.2.1 i hi))
    rwa [ZMod.natCast_zmod_val] at he
  · rintro ⟨hi, rfl⟩
    exact h.2.1 i hi

end Code
end TorsionFields.RayWave
