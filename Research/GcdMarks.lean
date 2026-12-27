import Research.Coding
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet
open Finset

variable (C : Code)

/-- Faithfulness forces the code primes into the class `1 mod 4`. -/
private lemma prime_mod_four (i : ℕ) : C.prime i ≡ 1 [MOD 4] := by
  let : Fact (C.prime i).Prime := ⟨C.isPrime i⟩
  have hd := Subgroup.card_dvd_of_injective (C.encode i) (C.faithful i)
  rw [Packet.Tag, Complex.card_rootsOfUnity, Nat.card_units, Nat.card_eq_fintype_card,
    ZMod.card] at hd
  exact ((Nat.modEq_iff_dvd' (C.isPrime i).one_lt.le).mpr
    ((dvd_mul_right 4 (C.packet i).k.factorial).trans hd)).symm

private abbrev Extra := {p : ℕ // p.Prime ∧ p ≡ 3 [MOD 4]}

private lemma prime_ne_extra (i : ℕ) (q : Extra) : C.prime i ≠ q.val := by
  intro he
  have h := C.prime_mod_four i
  rw [he] at h
  exact (by decide : ¬ (1 ≡ 3 [MOD 4])) (h.symm.trans q.property.2)

/-- A fresh prime can realize any tuple of units at the selected code primes. -/
private lemma extra_lift (S : Finset ℕ) (u : ∀ i, (ZMod (C.prime i))ˣ) (N : ℕ) :
    ∃ q : Extra, N < q.val ∧ ∀ i ∈ S, (q.val : ZMod (C.prime i)) = (u i).val := by
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun i => (u i).val.val) C.prime S
    (fun i _ => (C.isPrime i).ne_zero) (fun i _ j _ h =>
      (Nat.coprime_primes (C.isPrime i) (C.isPrime j)).mpr (C.distinct.ne h))
  let D := ∏ i ∈ S, C.prime i
  have hd : D.Coprime 4 := Nat.Coprime.prod_left fun i _ => by
    rw [Nat.coprime_iff_gcd_eq_one, (C.prime_mod_four i).gcd_eq]; decide
  obtain ⟨r, hr, h4⟩ := Nat.chineseRemainder hd a 3
  have hu (i : ℕ) (hi : i ∈ S) : (r : ZMod (C.prime i)) = (u i).val := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((hr.of_dvd (dvd_prod_of_mem C.prime hi)).trans (ha i hi)), ZMod.natCast_zmod_val]
  have hc : r.Coprime (D * 4) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.prod_right fun i hi => ?_) ?_
    · rw [← ZMod.isUnit_iff_coprime, hu i hi]; exact (u i).isUnit
    · rw [Nat.coprime_iff_gcd_eq_one, h4.gcd_eq]; decide
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (C.isPrime i).ne_zero
  obtain ⟨p, hp, hprime, he⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (mul_ne_zero hD (by decide)) hc
  refine ⟨⟨p, hprime, (he.of_dvd (dvd_mul_left 4 D)).trans h4⟩, hp, fun i hi => ?_⟩
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd
    (dvd_mul_of_dvd_left (dvd_prod_of_mem C.prime hi) 4))).trans (hu i hi)

/-- Only the primes assigned to strict subsets enter the cofactor to be inverted. -/
private lemma extra_step (S : Finset ℕ) (q : Finset ℕ → Extra) (N : ℕ) :
    ∃ p : Extra, N < p.val ∧ ∀ i ∈ S, C.Hit
      ((∏ j ∈ S, C.prime j) * ((∏ T ∈ S.ssubsets, (q T).val) * p.val)) i 1 := by
  let v (i : ℕ) := ZMod.unitOfCoprime
    ((∏ j ∈ S.erase i, C.prime j) * ∏ T ∈ S.ssubsets, (q T).val)
    (show Nat.Coprime _ (C.prime i) from Nat.Coprime.mul_left
      (Nat.Coprime.prod_left fun j hj =>
        (Nat.coprime_primes (C.isPrime j) (C.isPrime i)).mpr (C.distinct.ne (mem_erase.mp hj).1))
      (Nat.Coprime.prod_left fun T _ =>
        (Nat.coprime_primes (q T).property.1 (C.isPrime i)).mpr (C.prime_ne_extra i (q T)).symm))
  obtain ⟨p, hp, hu⟩ := C.extra_lift S (fun i => (v i)⁻¹) N
  refine ⟨p, hp, fun i hi => ?_⟩
  rw [← mul_prod_erase S C.prime hi, mul_assoc, ← mul_assoc _ _ p.val, C.hit_at_multiple,
    Nat.cast_mul, hu i hi, map_one, Units.val_one]
  change (v i).val * ((v i)⁻¹).val = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Colexicographic order puts every proper subset first. Requiring each new
prime to exceed its predecessor separates even incomparable supports. -/
private lemma extra_family :
    ∃ q : Finset ℕ → Extra, Function.Injective (fun S => (q S).val) ∧
      ∀ S : Finset ℕ, ∀ i ∈ S,
        C.Hit ((∏ j ∈ S, C.prime j) * ∏ T ∈ S.powerset, (q T).val) i 1 := by
  choose step hbound hhit using C.extra_step
  let e := equivBitIndices
  let seed : Extra := ⟨3, Nat.prime_three, Nat.ModEq.refl _⟩
  let extend (n : ℕ) (g : ∀ m < n, Extra) (m : ℕ) := if h : m < n then g m h else seed
  let F (n : ℕ) (g : ∀ m < n, Extra) :=
    step (e n) (extend n g ∘ e.symm) (extend n g (n - 1)).val
  let f : ℕ → Extra := fun n => Nat.strongRecOn n F
  let prev (n m : ℕ) := if m < n then f m else seed
  have hf (n : ℕ) : f n = step (e n) (prev n ∘ e.symm) (prev n (n - 1)).val :=
    Nat.strongRecOn_eq F n
  have hmono : StrictMono (fun n => (f n).val) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hf (n + 1), Nat.add_sub_cancel,
      show prev (n + 1) n = f n from ite_eq_left (Nat.lt_succ_self n)]
    exact hbound _ _ _
  refine ⟨f ∘ e.symm, hmono.injective.comp e.symm.injective, fun S i hi => ?_⟩
  have hprod : (∏ T ∈ S.ssubsets, (prev (e.symm S) (e.symm T)).val) =
      ∏ T ∈ S.ssubsets, (f (e.symm T)).val := by
    refine prod_congr rfl fun T hT => ?_
    have hlt : e.symm T < e.symm S :=
      (geomSum_lt_geomSum_iff_toColex_lt_toColex (n := 2) le_rfl).mpr
        (Colex.toColex_lt_toColex_of_ssubset (mem_ssubsets.mp hT))
    simp only [prev, ite_eq_left hlt]
  have he := hf (e.symm S)
  rw [e.apply_symm_apply] at he
  dsimp only [Function.comp_apply]
  rw [← prod_erase_mul S.powerset (fun T => (f (e.symm T)).val) (mem_powerset_self S),
    ← ssubsets, he, ← hprod]
  exact hhit _ _ _ i hi

/-- Squarefree identity marks can be chosen simultaneously, with intersection
of supports represented by the ordinary greatest common divisor. -/
theorem gcd_marks : ∃ n : Finset ℕ → ℕ, (∀ S, C.Mark S 1 (n S)) ∧
    (∀ S T, (n S).gcd (n T) = n (S ∩ T)) ∧ (∀ S, Squarefree (n S)) := by
  obtain ⟨q, hq, hhit⟩ := C.extra_family
  let Q (T : Finset ℕ) := (q T).val
  let A (S : Finset ℕ) := S.image C.prime ∪ S.powerset.image Q
  let n (S : Finset ℕ) := ∏ p ∈ A S, p
  have hd (S T : Finset ℕ) : Disjoint (S.image C.prime) (T.powerset.image Q) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨B, _, he⟩ := mem_image.mp hp'
    exact C.prime_ne_extra i (q B) he.symm
  have hp (S : Finset ℕ) (p : ℕ) (h : p ∈ A S) : p.Prime := by
    rcases mem_union.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact C.isPrime i
    · obtain ⟨B, _, rfl⟩ := mem_image.mp h
      exact (q B).property.1
  have hsq (S : Finset ℕ) : Squarefree (n S) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p h q' h' hne => ?_)
      fun p h => (hp S p h).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp S p h) (hp S q' h')).mpr hne)
  have hfac (S : Finset ℕ) : (n S).primeFactors = A S := Nat.primeFactors_prod (hp S)
  refine ⟨n, fun S => ⟨Nat.pos_of_ne_zero (hsq S).ne_zero, ?_, ?_⟩, fun S T => ?_, hsq⟩
  · intro i hi
    unfold n A
    rw [prod_union (hd S S), prod_image C.distinct.injOn, prod_image hq.injOn]
    exact hhit S i hi
  · intro i hi hdiv
    have h := (C.isPrime i).mem_primeFactors hdiv (hsq S).ne_zero
    rw [hfac] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨j, hj, he⟩ := mem_image.mp h
      exact (hi (C.distinct he ▸ hj)).elim
    · obtain ⟨B, _, he⟩ := mem_image.mp h
      exact (C.prime_ne_extra i (q B) he.symm).elim
  · have hps : (S ∩ T).powerset = S.powerset ∩ T.powerset := by
      ext; simp only [mem_powerset, mem_inter, subset_inter_iff]
    have hmeet : A S ∩ A T = A (S ∩ T) := by
      unfold A
      rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left,
        disjoint_iff_inter_eq_empty.mp (hd S T), disjoint_iff_inter_eq_empty.mp (hd T S).symm,
        union_empty, empty_union, hps, image_inter S T C.distinct, image_inter _ _ hq]
    have hg := (hsq S).squarefree_of_dvd (Nat.gcd_dvd_left (n S) (n T))
    rw [← Nat.prod_primeFactors_of_squarefree hg,
      Nat.primeFactors_gcd (hsq S).ne_zero (hsq T).ne_zero, hfac, hfac, hmeet]

#print axioms gcd_marks
end TorsionFields.RayWave.Code
