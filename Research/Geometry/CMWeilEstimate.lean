import Research.Geometry.CMArithmeticBox
import Research.Geometry.CMSeparation

/-! Integral coordinates of bounded order scalars and the Archimedean estimate for Frobenius. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New NumberField
open scoped MonoidalCategory

variable {k : Type} [Field k] {A : Over (Spec (.of k))} [IsAbelianScheme A]
  {ι : Type} {L : LineBundle A.left ι} {I : Type*} [Fintype I]
  {O : Type} [CommRing O] [ModuleObj O A]

/-- The extra summand in the comparison class pays for the original scalar, while
all the basis pullbacks together pay for the rounding error. -/
private theorem bounded_rounded_difference [IsAlgClosed k]
    (hL : L.IsLinearSystem) (hl : L.picClass.ParallelogramLaw)
    (F : I → (A ⟶ A)) (f : A ⟶ A) (e : I → ℤ) {t C B n r : ℕ}
    (hC : 0 < C) (hsize : t * 2 * 2 ^ Fintype.card I ≤ C ^ 2)
    (hf : Bounded (A := A) (L.picClass.pull f.left) (B ^ 2 • L.picClass))
    (hr : C * r * B ≤ n) (he : ∀ i, C * (e i).natAbs ≤ n) :
    Bounded (A := A) (t • L.picClass.pull (r • f - ∑ i, e i • F i).left)
      (n ^ 2 • (L.picClass + ∑ i, L.picClass.pull (F i).left)) := by
  have scale {D P : Pic A.left} {q : ℕ} (h : Bounded (A := A) D (q • P))
      (hP : Effective (A := A) P) (hq : q ≤ 2 ^ Fintype.card I * (n / C) ^ 2) :
      Bounded (A := A) (t • 2 • D) (n ^ 2 • P) := by
    refine ((h.nsmul 2).nsmul t).trans ?_
    rw [smul_smul 2 q, smul_smul t, ← Nat.mul_assoc]
    apply hP.bounded_nsmul
    calc
      _ ≤ t * 2 * (2 ^ Fintype.card I * (n / C) ^ 2) := Nat.mul_le_mul_left _ hq
      _ ≤ C ^ 2 * (n / C) ^ 2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hsize
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.mul_div_le n C) 2
  have hsub := (Bounded.pull_sub hL hl (r • f) (∑ i, e i • F i)).nsmul t
  rw [pull_nsmul hl, smul_add] at hsub
  rw [smul_add]
  refine hsub.trans (Bounded.add ?_ ?_)
  · have hb := hf.nsmul (r ^ 2)
    rw [smul_smul, ← mul_pow] at hb
    have hrB : r * B ≤ n / C := by
      rw [Nat.le_div_iff_mul_le hC, Nat.mul_comm, ← Nat.mul_assoc]
      exact hr
    exact scale hb (Effective.of_isLinearSystem hL) ((Nat.pow_le_pow_left hrB 2).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  · have he' (i : I) : (e i).natAbs ≤ n / C := by
      rw [Nat.le_div_iff_mul_le hC, Nat.mul_comm]
      exact he i
    have hb := Bounded.pull_finset_sum_zsmul hL hl Finset.univ F e (fun i _ => he' i)
    rw [Finset.card_univ] at hb
    exact scale hb (Effective.sum _ _ fun i _ => Effective.pull_linearSystem hL (F i)) le_rfl

/-- On a faithful order action the integral coordinates of a scalar are `O(B)`
whenever its pullback is bounded by the `B²`-th power of the projective class.
No positivity of a pairing on the endomorphism ring is assumed. -/
theorem exists_scalar_coefficient_bound [IsAlgClosed k] [Finite ι] {p : ℕ} [CharP k p]
    (b : Module.Basis I ℤ O) (hp : p.Prime) (emb : L.IsProjEmbedding A.hom)
    (hl : L.picClass.ParallelogramLaw) (faithful : Function.Injective (fun a : O => a • 𝟙 A)) :
    ∃ M : ℕ, ∀ (a : O) (B : ℕ), 0 < B →
      Bounded (A := A) (L.picClass.pull (a • 𝟙 A).left) (B ^ 2 • L.picClass) →
      ∀ i, (b.repr a i).natAbs ≤ M * B := by
  let F (i : I) := b i • 𝟙 A
  have hP : Pic.ParallelogramLaw (A := A) (L.picClass + ∑ i, L.picClass.pull (F i).left) := by
    let G (i : Option I) : A ⟶ A := i.elim (𝟙 A) F
    have hG : ∀ i, IsAdditive (G i) := by
      rintro (_ | i)
      · exact inferInstanceAs (IsAdditive (𝟙 A))
      · exact inferInstanceAs (IsAdditive (b i • 𝟙 A))
    simpa only [Fintype.sum_option, G, Option.elim, Over.id_left, Pic.pull_id] using
      parallelogramLaw_sum_pull hl G hG
  obtain ⟨t, ht, sep⟩ := exists_separation emb hl hP
  let C := t * 2 * 2 ^ Fintype.card I
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨M, hM⟩ := exists_coefficient_modulus I hC hp
  refine ⟨M, fun a B hB ha i => ?_⟩
  by_contra! hi
  obtain ⟨n, r, c, e, hn, _, hcop, hc, hce, hr, he⟩ := hM (b.repr a) B hB
    (Finset.lt_sup_iff.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have heq : r • a = n • b.equivFun.symm c + b.equivFun.symm e := by
    apply b.equivFun.injective
    rw [map_nsmul, map_add, map_nsmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Module.Basis.equivFun_apply]
    exact hce j
  have hzero : n • b.equivFun.symm c = 0 := by
    apply faithful
    simp only [zero_smul]
    apply sep n (coprime_cast_ne_zero k hp hcop) ((n • b.equivFun.symm c) • 𝟙 A) inferInstance
    · intro x hx
      rw [ModuleObj.comp_smul, Category.comp_id, smul_assoc, smul_comm n, hx, smul_zero]
    · rw [← sub_eq_of_eq_add heq, sub_smul, smul_assoc r, b.equivFun_symm_apply, Finset.sum_smul]
      simp only [smul_assoc]
      exact bounded_rounded_difference emb.isLinearSystem hl F _ e hC
        (Nat.le_self_pow (by decide : 2 ≠ 0) C) ha hr he
  have hnc : n • c = 0 := by
    simpa only [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] using congrArg b.equivFun hzero
  exact hc ((smul_eq_zero.mp hnc).resolve_left hn.ne')

/-- The pullback eigenvalue of `[a] = m • g` is `m² Q`; iterating the scalar
composes the pullbacks, without any need to divide endomorphisms by `m`. -/
theorem pull_scalar_pow (hl : L.picClass.ParallelogramLaw) {a : O} {m : ℤ} {Q : ℕ}
    {g : A ⟶ A} (ha : a • 𝟙 A = m • g) (hg : L.picClass.pull g.left = Q • L.picClass)
    (j : ℕ) : L.picClass.pull (a ^ j • 𝟙 A).left = (m.natAbs ^ 2 * Q) ^ j • L.picClass := by
  induction j with
  | zero => rw [pow_zero, one_smul, Over.id_left, Pic.pull_id, pow_zero, one_smul]
  | succ j ih =>
    have comp : a ^ (j + 1) • 𝟙 A = (a ^ j • 𝟙 A) ≫ (a • 𝟙 A) := by
      rw [ModuleObj.comp_smul, Category.comp_id, smul_smul, pow_succ']
    rw [comp, Over.comp_left, Pic.pull_comp, ha, pull_zsmul_natAbs hl, hg,
      map_nsmul, map_nsmul, ih, smul_smul, smul_smul, pow_succ' _ j]

/-- The Frobenius upper bound at every complex embedding. The comparison may
have a denominator divisible by the characteristic. -/
theorem norm_conjugate_le_sqrt [IsAlgClosed k] [Finite ι] {p : ℕ} [CharP k p]
    {E : Type} [Field E] [NumberField E] [ModuleObj (𝓞 E) A]
    (hp : p.Prime) (emb : L.IsProjEmbedding A.hom) (hl : L.picClass.ParallelogramLaw)
    (faithful : Function.Injective (fun a : 𝓞 E => a • 𝟙 A))
    {a : 𝓞 E} {m : ℤ} {Q : ℕ} {g : A ⟶ A} (hm : m ≠ 0) (hQ : 0 < Q)
    (ha : a • 𝟙 A = m • g) (hg : L.picClass.pull g.left = Q • L.picClass)
    (σ : E →+* ℂ) : ‖σ ((a : E) / (m : E))‖ ≤ Real.sqrt Q := by
  let b := RingOfIntegers.basis E
  obtain ⟨M, hM⟩ := exists_scalar_coefficient_bound b hp emb hl faithful
  rw [map_div₀, map_intCast]
  refine norm_div_le_sqrt_of_even_pow_coeff_bound b (σ.comp (algebraMap (𝓞 E) E)) a
    (M := M) hm hQ (fun j _ i => ?_)
  refine hM _ _ (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Int.natAbs_pos.mpr hm)) hQ)) ?_ i
  rw [pull_scalar_pow hl ha hg, Nat.mul_comm 2 j, pow_mul]
  exact Bounded.refl _

#print axioms exists_scalar_coefficient_bound
#print axioms pull_scalar_pow
#print axioms norm_conjugate_le_sqrt

end TorsionFields.Geometry.CMModel
