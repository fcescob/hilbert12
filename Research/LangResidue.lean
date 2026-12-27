import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Frobenius descent over the algebraic closure of a prime field. Each vector
has finite orbit. Twisted trace sums over the field of that period are fixed;
independence of the Frobenius powers recovers the original vector in their span. -/
namespace TorsionFields.Rigidity

open Function Module

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [IsAlgClosure (ZMod p) k]

/-- The `m`-th Frobenius power does not fix the entire field of size `p^n`
when `0 < m < n`. -/
private lemma exists_moved (k : Type*) [Field k] [Algebra (ZMod p) k]
    [IsAlgClosure (ZMod p) k] {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    ∃ b : k, b ^ (p ^ n) = b ∧ b ^ (p ^ m) ≠ b := by
  have := IsAlgClosure.isAlgClosed (ZMod p) (K := k)
  have hn := (hm.trans hmn).ne'
  let L := GaloisField p n
  let _ : Fintype L := Fintype.ofFinite _
  let e : L →ₐ[ZMod p] k := IsAlgClosed.lift
  have hex : ∃ a : L, a ^ (p ^ m) ≠ a := by
    by_contra! h
    have he : FiniteField.frobeniusAlgHom (ZMod p) L ^ m = 1 := by
      apply DFunLike.ext
      intro a
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
      exact h a
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [FiniteField.orderOf_frobeniusAlgHom, GaloisField.finrank p hn] at hd
    exact hmn.not_ge (Nat.le_of_dvd hm hd)
  obtain ⟨a, ha⟩ := hex
  refine ⟨e a, ?_, ?_⟩
  · rw [← map_pow, ← GaloisField.card p n hn, Nat.card_eq_fintype_card (α := L),
      FiniteField.pow_card]
  · rw [← map_pow]
    exact fun h => ha (e.injective h)

/-- Vector-valued character independence modulo a subspace. Subtract the
relation at `a`, scaled by the last character of `b`, from that at `a*b`. -/
private lemma first_mem_of_traces (S : Submodule k V) {m n : ℕ} (hm : m < n)
    (w : ℕ → V) (h : ∀ a : k, a ^ (p ^ n) = a →
      ∑ i ∈ Finset.range (m + 1), a ^ (p ^ i) • w i ∈ S) : w 0 ∈ S := by
  induction m generalizing w with
  | zero => simpa using h 1 (by simp)
  | succ m ih =>
    obtain ⟨b, hb, hne⟩ := exists_moved (p := p) k (Nat.succ_pos m) hm
    let c := b ^ (p ^ (m + 1))
    have h0 : b - c ≠ 0 := sub_ne_zero.mpr hne.symm
    apply (S.smul_mem_iff h0).mp
    let u : ℕ → V := fun i => (b ^ (p ^ i) - c) • w i
    suffices u 0 ∈ S by simpa [u] using this
    apply ih (Nat.lt_of_succ_lt hm) u
    intro a ha
    have hs := S.sub_mem (h (a * b) (by rw [mul_pow, ha, hb])) (S.smul_mem c (h a ha))
    have eq : ∑ i ∈ Finset.range (m + 1 + 1), a ^ (p ^ i) • u i =
        (∑ i ∈ Finset.range (m + 1 + 1), (a * b) ^ (p ^ i) • w i) -
          c • ∑ i ∈ Finset.range (m + 1 + 1), a ^ (p ^ i) • w i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [u]
      rw [mul_pow, ← mul_smul, mul_sub, sub_smul, mul_comm _ c, mul_smul c]
    rw [← eq, Finset.sum_range_succ] at hs
    have hu : u (m + 1) = 0 := by simp [u, c]
    simpa only [hu, smul_zero, add_zero] using hs

variable [CharP k p]

/-- The coordinates of the vector and the entries of the semilinear map
lie in a common finite field. The map permutes the corresponding finite set. -/
private lemma periodic_of_frobenius (b : Basis ι k V) (F : V →ₛₗ[frobenius k p] V)
    (hinj : Injective F) (v : V) : v ∈ periodicPts F := by
  let s := Set.range (fun i => b.repr v i) ∪
    Set.range (fun ij : ι × ι => b.repr (F (b ij.1)) ij.2)
  have : Finite s := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  let L := IntermediateField.adjoin (ZMod p) s
  have : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite (ZMod p)
  let T := {x : V // ∀ i, b.repr x i ∈ L}
  let coord : T → ι → L := fun x i => ⟨b.repr x.1 i, x.2 i⟩
  have : Finite T := Finite.of_injective coord fun x y h =>
    Subtype.ext (b.repr.injective (Finsupp.ext fun i => congrArg Subtype.val (congrFun h i)))
  have stable (x : T) (j : ι) : b.repr (F x.1) j ∈ L := by
    rw [← b.sum_repr x.1, map_sum, map_sum, Finsupp.finsetSum_apply]
    apply L.sum_mem
    intro i _
    rw [F.map_smulₛₗ, frobenius_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact L.mul_mem (pow_mem (x.2 i) p)
      (IntermediateField.subset_adjoin _ s (Or.inr ⟨(i, j), rfl⟩))
  let f : T → T := fun x => ⟨F x.1, stable x⟩
  have hi : Injective f := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
  let x : T := ⟨v, fun i => IntermediateField.subset_adjoin _ s (Or.inl ⟨i, rfl⟩)⟩
  obtain ⟨n, hn, he⟩ := mem_periodicPts.mp (hi.mem_periodicPts x)
  have hc : Semiconj (Subtype.val : T → V) f F := fun _ => rfl
  exact mem_periodicPts.mpr ⟨n, hn, ((hc.iterate_right n) x).symm.trans
    (congrArg Subtype.val he)⟩

/-- Every injective Frobenius-semilinear endomorphism of a finite dimensional
space over `F̅_p` has a basis of fixed vectors, indexed like the supplied basis. -/
theorem exists_frobenius_fixed_basis (b : Basis ι k V) (F : V →ₛₗ[frobenius k p] V)
    (hinj : Injective F) : ∃ c : Basis ι k V, ∀ i, F (c i) = c i := by
  let S := {v : V | F v = v}
  have hs : ⊤ ≤ Submodule.span k S := by
    intro v _
    obtain ⟨n, hn, hv⟩ := mem_periodicPts.mp (periodic_of_frobenius b F hinj v)
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ m =>
      apply first_mem_of_traces (p := p) (Submodule.span k S) (Nat.lt_succ_self m) (F^[·] v)
      intro a ha
      apply Submodule.subset_span
      let t := fun i : ℕ => a ^ (p ^ i) • F^[i] v
      change F (∑ i ∈ Finset.range (m + 1), t i) = ∑ i ∈ Finset.range (m + 1), t i
      have ht (i : ℕ) : F (t i) = t (i + 1) := by
        simp only [t, F.map_smulₛₗ, frobenius_def, iterate_succ_apply', pow_succ p, pow_mul]
      rw [← sub_eq_zero, map_sum]
      simp_rw [ht]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub t]
      change F^[m + 1] v = v at hv
      simp [t, ha, hv]
  let c := Basis.ofSpan hs
  refine ⟨c.reindex (c.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)

open Matrix

/-- Row-matrix form of Frobenius descent. -/
theorem exists_residue_lang_matrix [DecidableEq ι] (A : Matrix ι ι k) (hA : IsUnit A) :
    ∃ B : Matrix ι ι k, IsUnit B ∧ B.map (frobenius k p) * A = B := by
  let f := frobenius k p
  let F : (ι → k) →ₛₗ[f] (ι → k) :=
    { toFun := fun v => (f ∘ v) ᵥ* A
      map_add' := by
        intro v w
        rw [← add_vecMul]
        exact congrArg (· ᵥ* A) (funext fun i => map_add f (v i) (w i))
      map_smul' := by
        intro a v
        rw [← smul_vecMul]
        exact congrArg (· ᵥ* A) (funext fun i => map_mul f a (v i)) }
  have hinj : Injective F := by
    intro v w h
    have he : f ∘ v = f ∘ w := vecMul_injective_of_isUnit hA h
    exact funext fun i => frobenius_inj k p (congrFun he i)
  obtain ⟨b, hb⟩ := exists_frobenius_fixed_basis (Pi.basisFun k ι) F hinj
  exact ⟨Matrix.of b, linearIndependent_rows_iff_isUnit.mp b.linearIndependent,
    Matrix.ext fun i j => congrFun (hb i) j⟩

end TorsionFields.Rigidity

namespace TorsionFields.Rigidity
open Matrix Polynomial

variable {k ι : Type*} [Field k] [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime]

private lemma exists_artin_schreier (a : k) : ∃ x : k, x ^ p - x = a := by
  have hd : 0 < (X ^ p - X - C a).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, FiniteField.X_pow_card_sub_X_natDegree_eq k
      hp.out.one_lt]
    · exact hp.out.pos
    · rw [natDegree_C, FiniteField.X_pow_card_sub_X_natDegree_eq k hp.out.one_lt]
      exact hp.out.pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨x, by simpa [IsRoot.def, sub_eq_zero] using hx⟩

/-- A fixed basis conjugates the additive correction operator to entrywise
Artin–Schreier. No algebraicity over the prime field is needed in this step. -/
theorem surjective_lang_correction [CharP k p] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι k} (hB : IsUnit B) (h : B.map (frobenius k p) * A = B) :
    Function.Surjective fun X : Matrix ι ι k => X.map (frobenius k p) * A - X := by
  intro C
  let D := C * B⁻¹
  choose x hx using fun i j => exists_artin_schreier (p := p) (D i j)
  let E := Matrix.of x
  have he : E.map (frobenius k p) - E = D := Matrix.ext hx
  refine ⟨E * B, ?_⟩
  change (E * B).map (frobenius k p) * A - E * B = C
  rw [Matrix.map_mul, Matrix.mul_assoc, h, ← sub_mul, he]
  exact (Matrix.mul_assoc _ _ _).trans (by rw [Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hB), Matrix.mul_one])

end TorsionFields.Rigidity
