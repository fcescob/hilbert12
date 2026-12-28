import Research.Combined.GroundBooks

noncomputable section
namespace TorsionFields.Combined
open NumberField

lemma Idx.prime {p : ℕ → ℕ} (hp : Idx p) : Test (fun n => (p n).Prime) := by
  suffices Test (fun n => 2 ≤ p n ∧ ∀ m : ℕ, m ∣ p n → m = 1 ∨ m = p n) from
    this.congr fun _ => Nat.prime_def.symm
  apply ((Idx.const 2).le hp).and
  apply Test.all
  refine Test.imp ?_ ((Idx.right.eq (.const 1)).or (Idx.right.eq (hp.comp .left)))
  exact Test.ex (r := fun n k => p n.unpair.1 = n.unpair.2 * k)
    (((hp.comp .left).comp .left).eq ((Idx.right.comp .left).mul .right))

variable {K : Type} [Field K] [NumberField K]

/-- At prime cardinality the natural residues are a complete system of representatives.
Conversely, a complete system gives the cardinality even without assuming finiteness. -/
private lemma prime_norm_iff (I : Ideal (𝓞 K)) {p : ℕ} (hp : p.Prime) :
    p = I.absNorm ↔
      (∀ a < p, ∀ b < p, (a : 𝓞 K) - b ∈ I → a = b) ∧
      (∀ x : 𝓞 K, ∃ a < p, x - a ∈ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  constructor
  · intro h
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (h ▸ hp.ne_zero)
    let := Fintype.ofFinite (𝓞 K ⧸ I)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (Nat.card_eq_fintype_card.symm.trans h.symm)
    constructor
    · intro a ha b hb hab
      have he := Ideal.Quotient.eq.mpr hab
      rw [map_natCast, map_natCast, ← map_natCast e, ← map_natCast e] at he
      simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
        congrArg ZMod.val (e.injective he)
    · intro x
      obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk I x)
      refine ⟨a.val, a.val_lt, Ideal.Quotient.eq.mp ?_⟩
      rw [map_natCast, ← map_natCast e, ZMod.natCast_zmod_val, ha]
  · rintro ⟨hi, hs⟩
    let f : Fin p → 𝓞 K ⧸ I := fun i => Ideal.Quotient.mk I (i.val : 𝓞 K)
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        exact Fin.ext (hi _ a.isLt _ b.isLt (Ideal.Quotient.eq.mp hab))
      · intro y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, ha, hax⟩ := hs x
        exact ⟨⟨a, ha⟩, (Ideal.Quotient.eq.mpr hax).symm⟩
    exact (Nat.card_fin p).symm.trans (Nat.card_congr (Equiv.ofBijective f hf))

lemma prime_norm_test (I : ℕ → Ideal (𝓞 K)) (p : ℕ → ℕ) (hp : Idx p)
    (h : ∀ (i : ℕ → ℕ) (x : ℕ → 𝓞 K), Idx i → Listed (integers K) x →
      Test (fun n => x n ∈ I (i n))) :
    Test (fun n => p n = (I n).absNorm ∧ (p n).Prime) := by
  let : Algebra K ℂ := (Classical.choice (inferInstance : Nonempty (K →+* ℂ))).toAlgebra
  have hnat {i : ℕ → ℕ} (hi : Idx i) : Listed (integers K) (fun n => (i n : 𝓞 K)) := by
    apply Scalar.to_integer
    exact hi.row.congr fun n => by simp
  have hsub {i j : ℕ → ℕ} {x : ℕ → 𝓞 K} (hi : Idx i) (hx : Listed (integers K) x)
      (hj : Idx j) : Test (fun n => x n - j n ∈ I (i n)) := by
    refine h i _ hi (Scalar.to_integer ?_)
    exact (hx.integer.row.sub hj.row).congr fun n => by simp
  have hi : Test (fun n => ∀ a < p n, ∀ b < p n, (a : 𝓞 K) - b ∈ I n → a = b) := by
    apply Test.all
    apply (Idx.right.lt (hp.comp .left)).imp
    apply Test.all
    apply (Idx.right.lt ((hp.comp .left).comp .left)).imp
    exact (hsub (Idx.left.comp .left) (hnat (Idx.right.comp .left)) .right).imp
      ((Idx.right.comp .left).eq .right)
  have hs : Test (fun n => ∀ x : 𝓞 K, ∃ a < p n, x - a ∈ I n) := by
    apply Test.allBook (integers K)
    apply Test.ex
    exact (Idx.right.lt ((hp.comp .left).comp .left)).and
      (hsub (Idx.left.comp .left) (Listed.read (integers K) (Idx.right.comp .left)) .right)
  exact ((hi.and hs).and hp.prime).congr fun n =>
    and_congr_left fun hn => (prime_norm_iff (I n) hn).symm

end TorsionFields.Combined
