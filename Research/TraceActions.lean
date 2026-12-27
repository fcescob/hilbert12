import Research.System

/-! Multiplicative realization of normalized trace followed by a Galois action
on arbitrary finite sets of raw integer samples. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet BigOperators
open Finset IntermediateField

variable (C : Code)

/-- Rotate the matching tags, retaining just the specified packets. -/
def filteredRotation (X : ℂ) (n : ℕ) (keep : ℕ → Prop) (z : C.Labels) : ℂ :=
  ∑ i ∈ (C.factors n).filter keep, (scale i (C.packet i) : ℂ) * ∑ a : (C.packet i).Tag,
    if C.Hit n i a then (C.packet i).value X (z i * a) else 0

/-- Raise the product of the discarded primes to an exponent at least two
that makes it one modulo every retained prime. This leaves the prescribed
unit labels unchanged and cannot introduce a new prime of valuation one. -/
theorem filter_multiplier_exists (S : Finset ℕ) (keep : ℕ → Prop) (z : C.Labels) :
    ∃ b, C.Multiplier (S.filter keep) z b ∧ ∀ i ∈ S, ¬keep i → C.prime i ^ 2 ∣ b := by
  obtain ⟨b,hb⟩ := C.multiplier_exists (S.filter keep) z
  let a := ∏ j ∈ S.filter (fun j => ¬keep j), C.prime j
  let d := ∏ j ∈ S.filter keep, (C.prime j - 1)
  have ha : 0 < a := prod_pos fun j _ => (C.isPrime j).pos
  have hd : 0 < d := prod_pos fun j _ => Nat.sub_pos_of_lt (C.isPrime j).one_lt
  have he : 2 ≤ d * 2 := by omega
  refine ⟨a ^ (d * 2) * b, ⟨mul_pos (pow_pos ha _) hb.1, ?_, ?_⟩, ?_⟩
  · intro i hi
    let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
    have hc : a.Coprime (C.prime i) := Nat.Coprime.prod_left fun j hj =>
      (Nat.coprime_primes (C.isPrime j) (C.isPrime i)).mpr (C.distinct.ne (by
        rintro rfl; exact (mem_filter.mp hj).2 (mem_filter.mp hi).2))
    have hn : (a : ZMod (C.prime i)) ≠ 0 := (ZMod.unitOfCoprime a hc).ne_zero
    have hdiv : C.prime i - 1 ∣ d * 2 :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => C.prime j - 1) hi) _
    obtain ⟨m,hm⟩ := hdiv
    rw [Nat.cast_mul, hb.2.1 i hi, Nat.cast_pow, hm, pow_mul,
      ZMod.pow_card_sub_one_eq_one hn, one_pow, one_mul]
  · intro i h
    rcases (C.isPrime i).dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd_of_le ((C.isPrime i).dvd_of_dvd_pow h) he) _
    · exact dvd_mul_of_dvd_right (hb.2.2 i h) _
  · intro i hi h
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd_of_le
      (dvd_prod_of_mem C.prime (mem_filter.mpr ⟨hi,h⟩)) he) _

variable {S : Finset ℕ} {keep : ℕ → Prop} {z : C.Labels} {b n : ℕ}
  (hb : C.Multiplier (S.filter keep) z b) (hd : ∀ i ∈ S, ¬keep i → C.prime i ^ 2 ∣ b)
  (hs : C.factors n ⊆ S)

include hb hd hs in
lemma hit_filter_mul (i : ℕ) (a : (C.packet i).Tag) :
    C.Hit (b*n) i (z i * a) ↔ keep i ∧ C.Hit n i a := by
  by_cases hi : i ∈ C.factors n
  · by_cases hk : keep i
    · obtain ⟨u,hu⟩ := ((C.mem_factors n i).mp hi).1
      let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
      rw [and_iff_right hk, hu, mul_left_comm, C.hit_at_multiple, C.hit_at_multiple,
        Nat.cast_mul, hb.2.1 i (mem_filter.mpr ⟨hs hi,hk⟩), map_mul, Units.val_mul]
      exact ⟨mul_left_cancel₀ (C.encode i (z i)).ne_zero, congrArg (_ * ·)⟩
    · exact iff_of_false (fun h => (C.hit_order h).2 (dvd_mul_of_dvd_left (hd i (hs hi) hk) _))
        (fun h => hk h.1)
  · refine iff_of_false (fun h => hi ?_) (fun h => hi (C.hit_mem h.2))
    obtain ⟨hp,h2⟩ := C.hit_order h
    have hn : n ≠ 0 := fun e => h2 (by rw [e,mul_zero]; exact dvd_zero _)
    exact (C.mem_factors n i).mpr ⟨((C.isPrime i).dvd_mul.mp hp).resolve_left
      (fun h => h2 (dvd_mul_of_dvd_left (hb.2.2 i h) _)),hn⟩

include hb hd hs in
/-- The arithmetic filter works without a disk bound or a mark hypothesis. -/
theorem wave_filter_mul (X : ℂ) :
    C.wave X (↑(b*n : ℕ)) = C.filteredRotation X n keep z := by
  have ht (i : ℕ) : C.term i X (↑(b*n : ℕ)) = (scale i (C.packet i) : ℂ) *
      ∑ a : (C.packet i).Tag, if keep i ∧ C.Hit n i a then (C.packet i).value X (z i * a) else 0 := by
    unfold term
    symm
    refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft (z i)) _ _ fun a => ?_)
    rw [kernel_hit _ (pow_pos (C.isPrime i).pos _), ite_mul, one_mul, zero_mul]
    exact if_congr (C.hit_filter_mul hb hd hs i a).symm rfl rfl
  rw [wave, tsum_eq_sum (s := (C.factors n).filter keep)]
  · refine sum_congr rfl fun i hi => ?_
    simp only [ht, (mem_filter.mp hi).2, true_and]
  · intro i hi
    rw [ht, sum_eq_zero, mul_zero]
    exact fun _ _ => ite_eq_right fun h => hi (mem_filter.mpr ⟨C.hit_mem h.2,h.1⟩)

variable {K : Type} [Field K] [Algebra K ℂ] {x : K} (hx : ‖algebraMap K ℂ x‖ < 1)
  (M : IntermediateField K ℂ)

/-- This is the kernel condition in `support_iff`, without the first-occurrence
restriction: repeated packets must be traced as well. -/
abbrev Survives (i : ℕ) := M.fixingSubgroup ≤ ((C.packet i).character x hx).ker

lemma map_packet (i : ℕ) (a : (C.packet i).Tag) (σ : Gal(ℂ/K)) :
    σ ((C.packet i).value (algebraMap K ℂ x) a) =
      (C.packet i).value (algebraMap K ℂ x) (C.rotations hx σ i * a) := by
  apply (C.packet i).value_action x hx σ
  rw [mul_comm]; rfl

/-- The normalized trace of any tagged packet is either the packet itself or
zero. Every exponent in the packet is coprime to its width, so a single
nontrivial rotation of the fixing subgroup kills every harmonic. -/
theorem trace_packet (i : ℕ) (a : (C.packet i).Tag) :
    (tracePoint M ((C.packet i).value (algebraMap K ℂ x) a) : ℂ) =
      if C.Survives hx M i then (C.packet i).value (algebraMap K ℂ x) a else 0 := by
  let r : Gal(ℂ/K) →* (C.packet i).Tag := (Pi.evalMonoidHom _ i).comp (C.rotations hx)
  rw [trace_mean M r ((C.packet i).value_integral x hx a).isAlgebraic
    (fun t => (C.packet i).value (algebraMap K ℂ x) (t * a)) (C.map_packet hx i a)]
  split
  next h =>
    refine Eq.trans ?_ (Fintype.expect_const (ι := M.fixingSubgroup.map r) _)
    refine expect_congr rfl fun t _ => ?_
    obtain ⟨τ,hτ,ht⟩ := t.property
    have he : r τ = 1 := rootsOfUnity.coe_injective (MonoidHom.mem_ker.mp (h hτ))
    rw [← ht, he, one_mul]
  next h =>
    obtain ⟨τ,hτ,ht⟩ := Set.not_subset.mp h
    let u : M.fixingSubgroup.map r := ⟨r τ,τ,hτ,rfl⟩
    unfold Packet.value
    rw [expect_sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_expect]
    apply mul_eq_zero_of_right
    by_contra hn
    apply ht
    apply MonoidHom.mem_ker.mpr
    refine (pow_eq_one_iff_of_coprime (ZMod.val_coe_unit_coprime j)).mp
      ⟨?_,(C.packet i).character_pow x hx τ⟩
    apply (mul_eq_right₀ hn).mp
    rw [mul_expect]
    refine Fintype.expect_equiv (Equiv.mulLeft u) _ _ fun t => ?_
    change _ = (u.val * t.val * a).val.val ^ j.val.val
    rw [mul_assoc, ← mul_pow]
    rfl

/-- Compute the normalized trace on the common finite image of the rotations
at the factors of `n`, then project each summand on that same image. -/
theorem trace_wave (n : ℕ) :
    (tracePoint M (C.wave (algebraMap K ℂ x) n) : ℂ) =
      C.filteredRotation (algebraMap K ℂ x) n (C.Survives hx M) 1 := by
  let y := C.wave (algebraMap K ℂ x) n
  let : FiniteDimensional K K⟮y⟯ := (C.samples_abelian hx n).1
  have hy : IsAlgebraic K y :=
    (Algebra.IsAlgebraic.isAlgebraic (AdjoinSimple.gen K y)).algHom K⟮y⟯.val
  let G := ∀ i : ↥(C.factors n), (C.packet i.val).Tag
  let r : Gal(ℂ/K) →* G := MonoidHom.pi fun i =>
    (Pi.evalMonoidHom _ i.val).comp (C.rotations hx)
  let f (g : G) := ∑ i : ↥(C.factors n), (scale i.val (C.packet i.val) : ℂ) *
    ∑ a : (C.packet i.val).Tag, if C.Hit n i.val a then
      (C.packet i.val).value (algebraMap K ℂ x) (g i * a) else 0
  have hf (τ : Gal(ℂ/K)) : τ y = f (r τ) := by
    rw [show y = _ from C.wave_natural _ n, C.map_rotation hx, mul_one, rotation, ← sum_coe_sort]
    rfl
  have he (i : ↥(C.factors n)) (a : (C.packet i.val).Tag) :
      (𝔼 t : M.fixingSubgroup.map r, if C.Hit n i.val a then
        (C.packet i.val).value (algebraMap K ℂ x) (t.val i * a) else 0) =
      if C.Survives hx M i.val then
        (if C.Hit n i.val a then (C.packet i.val).value (algebraMap K ℂ x) a else 0) else 0 := by
    by_cases ha : C.Hit n i.val a
    · simp only [ha, ite_true]
      rw [← trace_mean M r ((C.packet i.val).value_integral x hx a).isAlgebraic
        (fun g => (C.packet i.val).value (algebraMap K ℂ x) (g i * a))
        (C.map_packet hx i.val a), C.trace_packet hx]
    · simp [ha]
  rw [trace_mean M r hy f hf, filteredRotation, sum_filter, ← sum_coe_sort]
  unfold f
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_expect, expect_sum_comm]
  simp only [he, Pi.one_apply, one_mul]
  by_cases hi : C.Survives hx M i.val <;> simp [hi]

theorem map_trace_wave (σ : Gal(ℂ/K)) (n : ℕ) :
    σ (tracePoint M (C.wave (algebraMap K ℂ x) n) : ℂ) =
      C.filteredRotation (algebraMap K ℂ x) n (C.Survives hx M) (C.rotations hx σ) := by
  rw [C.trace_wave hx M, filteredRotation, filteredRotation, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, map_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  rw [Pi.one_apply, one_mul]
  split
  · exact C.map_packet hx i a σ
  · exact map_zero _

include hx in
/-- One positive multiplier implements the normalized trace followed by `σ`
on every sample in the finite set, including zero and unmarked arguments.
The target need not be finite, abelian, or contained in a sample field. -/
theorem simultaneous_trace (σ : Gal(ℂ/K)) (s : Finset ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ n ∈ s,
      C.wave (algebraMap K ℂ x) (↑(b*n : ℕ)) = σ (tracePoint M (C.wave (algebraMap K ℂ x) n) : ℂ) := by
  obtain ⟨b,hb,hd⟩ := C.filter_multiplier_exists (s.biUnion C.factors)
    (C.Survives hx M) (C.rotations hx σ)
  refine ⟨b,hb.1,fun n hn => ?_⟩
  have hs : C.factors n ⊆ s.biUnion C.factors := fun _ h => mem_biUnion.mpr ⟨n,hn,h⟩
  rw [C.wave_filter_mul hb hd hs, C.map_trace_wave hx]

#print axioms simultaneous_trace
end TorsionFields.RayWave.Code
