import Research.Direct
import Universal.FixedField

/-! All natural-number samples, including unmarked ones, are abelian.
One positive integer translates an arbitrary finite collection of samples
at once, without choosing a ray quotient or enlarging their fields. -/
noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet
open Finset IntermediateField
variable (C : Code)

/-- The factor list for 0 is empty; it has no congruences of valuation 1. -/
def factors (n : ℕ) : Finset ℕ := n.divisors.preimage C.prime C.distinct.injOn

lemma mem_factors (n i : ℕ) : i ∈ C.factors n ↔ C.prime i ∣ n ∧ n ≠ 0 := by
  rw [factors,mem_preimage,Nat.mem_divisors]

lemma hit_order {i n : ℕ} {a : (C.packet i).Tag} (h : C.Hit n i a) :
    C.prime i ∣ n ∧ ¬ C.prime i^2 ∣ n := by
  have hd := (Nat.ModEq.dvd_iff h (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr
    (dvd_mul_right _ _)
  obtain ⟨k,rfl⟩ := hd
  have he := (C.hit_at_multiple i k a).mp h
  let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
  refine ⟨dvd_mul_right _ _,fun h2 => (C.encode i a).ne_zero (he.symm.trans ?_)⟩
  rw [sq,Nat.mul_dvd_mul_iff_left (C.isPrime i).pos] at h2
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h2

lemma hit_mem {i n : ℕ} {a : (C.packet i).Tag} (h : C.Hit n i a) : i ∈ C.factors n :=
  (C.mem_factors n i).mpr ⟨(C.hit_order h).1,fun e => (C.hit_order h).2 (e ▸ dvd_zero _)⟩

lemma hit_after_mul {S : Finset ℕ} {z : C.Labels} {b n : ℕ}
    (hb : C.Multiplier S z b) (hS : C.factors n ⊆ S) (i : ℕ) (a : (C.packet i).Tag) :
    C.Hit (b*n) i (z i * a) ↔ C.Hit n i a := by
  by_cases hi : i ∈ C.factors n
  · obtain ⟨u,hu⟩ := ((C.mem_factors n i).mp hi).1
    let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
    rw [hu,mul_left_comm,C.hit_at_multiple,C.hit_at_multiple,Nat.cast_mul,
      hb.2.1 i (hS hi),map_mul,Units.val_mul]
    exact ⟨mul_left_cancel₀ (C.encode i (z i)).ne_zero,congrArg (_ * ·)⟩
  · refine iff_of_false (fun h => hi ?_) (fun h => hi (C.hit_mem h))
    obtain ⟨hd,h2⟩ := C.hit_order h
    have hn : n ≠ 0 := fun e => h2 (by rw [e,mul_zero]; exact dvd_zero _)
    exact (C.mem_factors n i).mpr ⟨((C.isPrime i).dvd_mul.mp hd).resolve_left
      (fun he => h2 (dvd_mul_of_dvd_left (hb.2.2 i he) _)),hn⟩

/-- A finite sum, also defined for integers with inactive residue cosets. -/
def rotation (X : ℂ) (n : ℕ) (z : C.Labels) : ℂ :=
  ∑ i ∈ C.factors n, (scale i (C.packet i) : ℂ) * ∑ a : (C.packet i).Tag,
    if C.Hit n i a then (C.packet i).value X (z i * a) else 0

private lemma term_nat (X : ℂ) (n i : ℕ) : C.term i X n =
    (scale i (C.packet i) : ℂ) * ∑ a : (C.packet i).Tag,
      if C.Hit n i a then (C.packet i).value X a else 0 := by
  unfold term
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  rw [kernel_hit _ (pow_pos (C.isPrime i).pos _),ite_mul,one_mul,zero_mul]
  exact if_congr Iff.rfl rfl rfl

lemma wave_rotation (X : ℂ) {S : Finset ℕ} {z : C.Labels} {b n : ℕ}
    (hb : C.Multiplier S z b) (hS : C.factors n ⊆ S) :
    C.wave X (↑(b*n : ℕ)) = C.rotation X n z := by
  have ht (i : ℕ) : C.term i X (↑(b*n : ℕ)) = (scale i (C.packet i) : ℂ) *
      ∑ a : (C.packet i).Tag, if C.Hit n i a then (C.packet i).value X (z i * a) else 0 := by
    rw [term_nat]
    symm
    refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft (z i)) _ _ fun a => ?_)
    exact if_congr (C.hit_after_mul hb hS i a).symm rfl rfl
  rw [wave,tsum_eq_sum (s := C.factors n)]
  · exact sum_congr rfl fun i _ => ht i
  · intro i hi
    rw [ht,sum_eq_zero,mul_zero]
    exact fun _ _ => ite_eq_right fun h => hi (C.hit_mem h)

lemma wave_natural (X : ℂ) (n : ℕ) : C.wave X n = C.rotation X n 1 := by
  rw [wave,tsum_eq_sum (s := C.factors n)]
  · simp only [rotation,Pi.one_apply,one_mul,term_nat]
  · intro i hi
    rw [term_nat,sum_eq_zero,mul_zero]
    exact fun _ _ => ite_eq_right fun h => hi (C.hit_mem h)

@[simp] theorem wave_zero (X : ℂ) : C.wave X 0 = 0 := by
  simpa [rotation,factors] using C.wave_natural X 0

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}
  (hx : ‖algebraMap K ℂ x‖ < 1)

/-- Galois acts on the entire stream of auxiliary residue labels. -/
def rotations : Gal(ℂ/K) →* C.Labels where
  toFun σ i := rootsOfUnity.mkOfPowEq _ ((C.packet i).character_pow x hx σ)
  map_one' := funext fun i => rootsOfUnity.coe_injective (map_one ((C.packet i).character x hx))
  map_mul' σ τ := funext fun i => rootsOfUnity.coe_injective (map_mul ((C.packet i).character x hx) σ τ)

lemma map_rotation (n : ℕ) (z : C.Labels) (σ : Gal(ℂ/K)) :
    σ (C.rotation (algebraMap K ℂ x) n z) = C.rotation (algebraMap K ℂ x) n (C.rotations hx σ * z) := by
  rw [rotation,rotation,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_ratCast,map_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  split
  · apply (C.packet i).value_action x hx σ
    rw [Pi.mul_apply,mul_assoc,mul_comm (C.rotations hx σ i)]; rfl
  · exact map_zero _

include hx in
theorem samples_abelian (n : ℕ) :
    let t := C.wave (algebraMap K ℂ x) n
    FiniteDimensional K K⟮t⟯ ∧ IsAbelianGalois K K⟮t⟯ := by
  rw [wave_natural]
  apply finite_abelian_of_complex_commute
  · apply IsIntegral.isAlgebraic
    refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (IsIntegral.sum _ fun a _ => ?_)
    · rw [← map_ratCast (algebraMap K ℂ)]; exact isIntegral_algebraMap
    · split
      · exact (C.packet i).value_integral x hx _
      · exact isIntegral_zero
  · intro σ τ
    rw [C.map_rotation hx,C.map_rotation hx,C.map_rotation hx,C.map_rotation hx,
      mul_one,mul_one,mul_comm]

include hx in
/-- One multiplier works for every nonnegative sample in a prescribed finite
list, even when the samples have not been programmed to be normal generators. -/
theorem simultaneous (σ : Gal(ℂ/K)) (s : Finset ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ n ∈ s,
      σ (C.wave (algebraMap K ℂ x) n) = C.wave (algebraMap K ℂ x) (↑(b*n : ℕ)) := by
  obtain ⟨b,hb⟩ := C.multiplier_exists (s.biUnion C.factors) (C.rotations hx σ)
  refine ⟨b,hb.1,fun n hn => ?_⟩
  have hs : C.factors n ⊆ s.biUnion C.factors := fun _ h => mem_biUnion.mpr ⟨n,hn,h⟩
  rw [C.wave_rotation _ hb hs,C.wave_natural,C.map_rotation hx,mul_one]

end TorsionFields.RayWave.Code
