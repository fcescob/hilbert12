import Research.Samples

/-! A fixed three-place prefix. The only choices in the tail are exhaustive
words and primes larger than the three displayed inputs and the multiplier. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet

namespace Code

/-- Put a single specified prime and its label character before a stream. -/
def prepend (D : Code) (P : Packet) (p : ℕ) (hp : p.Prime) (h : ∀ i, p < D.prime i)
    (e : P.Tag →* (ZMod p)ˣ) (he : Function.Injective e) : Code where
  packet := fun n => Nat.casesOn n P D.packet
  exhaustive := by
    intro Q
    obtain ⟨i,rfl⟩ := D.exhaustive Q
    exact ⟨i+1,rfl⟩
  prime := fun n => Nat.casesOn n p D.prime
  isPrime := by rintro (_|n); exact hp; exact D.isPrime n
  distinct := by
    rintro (_|i) (_|j) hij
    · rfl
    · exact ((h j).ne hij).elim
    · exact ((h i).ne' hij).elim
    · exact congrArg Nat.succ (D.distinct hij)
  encode := by rintro (_|i); exact e; exact D.encode i
  faithful := by rintro (_|i); exact he; exact D.faithful i

end Code

namespace Concrete

private def exponent {n : ℕ} [NeZero n] (z : rootsOfUnity n ℂ) : ℕ :=
  ((principal_primitive n).eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp z.property)).choose

private lemma exponent_spec {n : ℕ} [NeZero n] (z : rootsOfUnity n ℂ) :
    exponent z < n ∧ principal n ^ exponent z = z.val.val :=
  ((principal_primitive n).eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp z.property)).choose_spec

private lemma power_transfer {n : ℕ} [NeZero n] {A : Type} [Monoid A] {u : A}
    (hu : u^n = 1) {i j : ℕ} (h : principal n ^ i = principal n ^ j) : u^i = u^j := by
  have hp := principal_primitive n
  rw [pow_eq_pow_mod i hp.pow_eq_one,pow_eq_pow_mod j hp.pow_eq_one] at h
  exact pow_eq_pow_of_modEq (hp.pow_inj (Nat.mod_lt i (NeZero.pos _)) (Nat.mod_lt j (NeZero.pos _)) h) hu

private def embedding {n p : ℕ} [NeZero n] {r : ZMod p} (hr : IsPrimitiveRoot r n) :
    rootsOfUnity n ℂ →* (ZMod p)ˣ where
  toFun z := (Units.ofPowEqOne r n hr.pow_eq_one (NeZero.ne _)) ^ exponent z
  map_one' := Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change r ^ exponent (1 : rootsOfUnity n ℂ) = 1
    exact (power_transfer hr.pow_eq_one ((exponent_spec (1 : rootsOfUnity n ℂ)).2.trans
      (pow_zero (principal n)).symm)).trans (pow_zero r))
  map_mul' z z' := Units.ext (by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,← pow_add]
    apply power_transfer hr.pow_eq_one
    rw [(exponent_spec _).2,pow_add,(exponent_spec _).2,(exponent_spec _).2]; rfl)

private lemma embedding_val {n p : ℕ} [NeZero n] {r : ZMod p} (hr : IsPrimitiveRoot r n)
    (z : rootsOfUnity n ℂ) : (embedding hr z).val = r ^ exponent z := by
  change (Units.ofPowEqOne r n hr.pow_eq_one (NeZero.ne _) ^ exponent z).val = _
  rw [Units.val_pow_eq_pow_val]; rfl

private lemma embedding_inj {n p : ℕ} [NeZero n] {r : ZMod p} (hr : IsPrimitiveRoot r n) :
    Function.Injective (embedding hr) := by
  intro z w h
  have hv := congrArg Units.val h
  rw [embedding_val,embedding_val] at hv
  have he := hr.pow_inj (exponent_spec z).1 (exponent_spec w).1 hv
  apply rootsOfUnity.coe_injective
  change z.val.val = w.val.val
  rw [← (exponent_spec z).2,← (exponent_spec w).2,he]

private lemma embedding_cubic {p : ℕ} {r : ZMod p} (hr : IsPrimitiveRoot r 480)
    (z : rootsOfUnity 480 ℂ) (j : ZMod 3) (hj : z.val.val = principal 3 ^ j.val) :
    (embedding hr z).val = (r ^ 160) ^ j.val := by
  have h : principal 480 ^ 160 = principal 3 := by
    unfold principal Hilbert12.TorsionSeparation.principal
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [embedding_val,← pow_mul]
  apply power_transfer hr.pow_eq_one
  rw [(exponent_spec _).2,hj,pow_mul,h]

private lemma order480 {p : ℕ} {r : ZMod p} (h : r^480 = 1) (h2 : r^240 ≠ 1)
    (h3 : r^160 ≠ 1) (h5 : r^96 ≠ 1) : IsPrimitiveRoot r 480 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h fun t ht hd => ?_
  rw [show 480 = 2^5 * (3 * 5 : ℕ) by decide, ht.dvd_mul, ht.dvd_mul,
    Nat.prime_dvd_prime_iff_eq ht Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq ht (by decide : Nat.Prime 5)] at hd
  have he : t = 2 ∨ t = 3 ∨ t = 5 :=
    hd.imp_left fun h => (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h)
  rcases he with rfl|rfl|rfl
  · exact h2
  · exact h3
  · exact h5

private lemma root₀ : IsPrimitiveRoot (11 : ZMod 3361) 480 := order480
  (by decide) (by decide) (by decide) (by decide)
private lemma root₁ : IsPrimitiveRoot (40 : ZMod 4801) 480 := order480
  (by decide) (by decide) (by decide) (by decide)
private lemma root₂ : IsPrimitiveRoot (171 : ZMod 5281) 480 := order480
  (by decide) (by decide) (by decide) (by decide)

def mark (j : ZMod 3) : ℕ := if j = 0 then 1663729357731964998436
  else if j = 1 then 5018960515434499305308 else 535706647453659975917

def step : ℕ := 53603637838

def prime (i : ℕ) := if i = 0 then 3361 else if i = 1 then 4801 else 5281
def cube (i : ℕ) := if i = 0 then 892 else if i = 1 then 2340 else 1403

def digit (i : ℕ) (a : ZMod 3) : ℕ := cube i ^ a.val % prime i

lemma mark_le (j : ZMod 3) : 0 < mark j ∧ mark j < 10^23 := by
  exact (by decide : ∀ j : ZMod 3, 0 < mark j ∧ mark j < 10^23) j

lemma mark_hit (i : ℕ) (hi : i < 3) (j : ZMod 3) :
    mark j ≡ prime i * digit i (i*j) [MOD prime i ^ 2] := by
  exact (by decide : ∀ k : Fin 3, ∀ b : ZMod 3,
    mark b ≡ prime k.val * digit k.val (k.val*b) [MOD prime k.val ^ 2]) ⟨i,hi⟩ j

lemma step_hit (i : ℕ) (hi : i < 3) : step ≡ digit i i [MOD prime i] ∧ ¬ prime i ∣ step := by
  exact (by decide : ∀ k : Fin 3, step ≡ digit k.val k.val [MOD prime k.val] ∧
    ¬ prime k.val ∣ step) ⟨i,hi⟩

structure Prefix (P : ZMod 3 → Packet) (C : Code) : Prop where
  packet : ∀ i : ℕ, i < 3 → C.packet i = P i
  primes : ∀ i : ℕ, i < 3 → C.prime i = prime i
  digits : ∀ (i : ℕ), i < 3 → ∀ (z : (C.packet i).Tag) (j : ZMod 3),
    z.val.val = principal 3 ^ j.val → (C.encode i z).val.val = digit i j
  rest : ∀ i : ℕ, 3 ≤ i → 10^23 < C.prime i

private lemma attach (D : Code) (P : Packet) (p r : ℕ) (hp : p.Prime) (h : ∀ i, p < D.prime i)
    (hw : P.width = 480) (hr : IsPrimitiveRoot (r : ZMod p) 480) :
    ∃ C : Code, C.packet 0 = P ∧ C.prime 0 = p ∧ (∀ z : (C.packet 0).Tag, ∀ j : ZMod 3,
      z.val.val = principal 3 ^ j.val → (C.encode 0 z).val.val = (r^160%p)^j.val % p) ∧
      (∀ i, C.packet (i+1) = D.packet i) ∧ (∀ i, C.prime (i+1) = D.prime i) ∧
      ∀ i, ∀ z : (C.packet (i+1)).Tag, ∃ w : (D.packet i).Tag,
        z.val.val = w.val.val ∧ (C.encode (i+1) z).val.val = (D.encode i w).val.val := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : ∃ e : P.Tag →* (ZMod p)ˣ, Function.Injective e ∧ ∀ z : P.Tag, ∀ j : ZMod 3,
      z.val.val = principal 3 ^ j.val → (e z).val.val = (r^160%p)^j.val % p := by
    unfold Packet.Tag
    rw [hw]
    refine ⟨embedding hr,embedding_inj hr,fun z j hj => ?_⟩
    rw [embedding_cubic hr z j hj,← Nat.cast_pow,← ZMod.natCast_zmod_val ((r^160 : ℕ) : ZMod p),
      ZMod.val_natCast,← Nat.cast_pow,ZMod.val_natCast]
  obtain ⟨e,hi,he⟩ := he
  exact ⟨D.prepend P p hp h e hi,rfl,rfl,he,fun _ => rfl,fun _ => rfl,fun _ z => ⟨z,rfl,rfl⟩⟩

/-- These three exact moduli and rotations coexist with a universal tail. -/
lemma exists_prefix (P : ZMod 3 → Packet) (hw : ∀ j, (P j).width = 480) : ∃ C, Prefix P C := by
  obtain ⟨D⟩ := codes_exist
  obtain ⟨E,_,_,he,_⟩ := codes_exist_for D.packet D.exhaustive (fun _ => 10^23)
  obtain ⟨D₂,h₂,p₂,e₂,t₂,q₂,_⟩ := attach E (P 2) 5281 171 (by norm_num1)
    (fun i => (show 5281 < 10^23 by decide).trans (he i)) (hw _) root₂
  have hg (i) : 4801 < D₂.prime i := by
    cases i with
    | zero => rw [p₂]; decide
    | succ i => rw [q₂]; exact (show 4801 < 10^23 by decide).trans (he i)
  obtain ⟨D₁,h₁,p₁,e₁,t₁,q₁,s₁⟩ := attach D₂ (P 1) 4801 40 (by norm_num1) hg (hw _) root₁
  have hl (i) : 3361 < D₁.prime i := by
    cases i with
    | zero => rw [p₁]; decide
    | succ i => rw [q₁]; exact (show 3361 < 4801 by decide).trans (hg i)
  obtain ⟨C,h₀,p₀,e₀,t₀,q₀,s₀⟩ := attach D₁ (P 0) 3361 11 (by norm_num1) hl (hw _) root₀
  refine ⟨C,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact h₀
    · exact (t₀ 0).trans h₁
    · exact (t₀ 1).trans ((t₁ 0).trans h₂)
  · intro i hi
    interval_cases i
    · exact p₀
    · exact (q₀ 0).trans p₁
    · exact (q₀ 1).trans ((q₁ 0).trans p₂)
  · intro i hi z j hj
    interval_cases i
    · exact e₀ z j hj
    · obtain ⟨w,hw,hv⟩ := s₀ 0 z
      exact hv.trans (e₁ w j (hw.symm.trans hj))
    · obtain ⟨w,hw,hv⟩ := s₀ 1 z
      obtain ⟨u,hu,ht⟩ := s₁ 0 w
      exact hv.trans (ht.trans (e₂ u j (hu.symm.trans (hw.symm.trans hj))))
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3,by omega⟩
    rw [q₀,q₁,q₂]; exact he j

end Concrete
end TorsionFields.RayWave
