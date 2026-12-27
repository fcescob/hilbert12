import Universal.Coverage
import Universal.PhaseOrbit

/-! Small representatives in the full cyclotomic algebra, including when it
is a product of fields. -/

noncomputable section
namespace TorsionFields
open Filter IntermediateField NumberField Polynomial
open scoped Classical

variable {K : Type} [Field K] {m k : ℕ}

/-- The grid polynomial in `T` after specializing `X` to `x`. -/
def Block.polynomial (p : Block k) (x : K) : K[X] :=
  (∑ i, ∑ j, Polynomial.C ((p.num i j : K) * x ^ i.val) * X ^ j.val) *
    Polynomial.C (((8 : K) ^ k)⁻¹)

lemma Block.eval₂_polynomial (p : Block k) (x : K) (φ : K →+* ℂ) (t : ℂ) :
    (p.polynomial x).eval₂ φ t = p.eval (φ x) t := by
  simp only [polynomial, Block.eval, eval₂_mul, eval₂_finsetSum, eval₂_C, eval₂_X_pow,
    map_mul φ, map_intCast φ, map_inv₀ φ, map_pow φ, map_ofNat φ, div_eq_mul_inv]

/-- Evaluation of the quadratic-order component at its real root `-1`. -/
def quadraticValue (h : m = 2) : AdjoinRoot (cyclotomic m K) →+* K :=
  AdjoinRoot.lift (RingHom.id K) (-1) (by rw [h, cyclotomic_two]; simp)

private lemma primitive_eval_iff [NeZero m] (φ : K →+* ℂ) (t : ℂ) :
    (cyclotomic m K).eval₂ φ t = 0 ↔ IsPrimitiveRoot t m := by
  rw [← eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]

/-- The complementary factor of `Φ_m` in `X^m - 1` is coprime to it, so
one may prescribe the value `1` on all the other components. -/
private lemma extend_primitive [CharZero K] [NeZero m] (u : AdjoinRoot (cyclotomic m K)) :
    ∃ W : K[X], AdjoinRoot.mk (cyclotomic m K) W = u ∧
      ∀ (φ : K →+* ℂ) (t : ℂ), t ^ m = 1 → ¬ IsPrimitiveRoot t m → W.eval₂ φ t = 1 := by
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨Q, hQ⟩ := cyclotomic.dvd_X_pow_sub_one m K
  have hs : (cyclotomic m K * Q).Separable := by
    rw [← hQ]
    exact separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (NeZero.ne m)) one_ne_zero
  obtain ⟨A, B, hAB⟩ := hs.isCoprime
  refine ⟨1 + B * Q * (F - 1), ?_, ?_⟩
  · have h := congrArg (AdjoinRoot.mk (cyclotomic m K)) hAB
    rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
    rw [map_add, map_one, map_mul, h, one_mul, map_sub, map_one, add_sub_cancel]
  · intro φ t ht hnp
    have h := congrArg (eval₂ φ t) hQ
    rw [eval₂_sub, eval₂_X_pow, ht, eval₂_one, sub_self, eval₂_mul] at h
    have hz := (mul_eq_zero.mp h.symm).resolve_left (mt (primitive_eval_iff φ t).mp hnp)
    rw [eval₂_add, eval₂_one, eval₂_mul, eval₂_mul, hz, mul_zero, zero_mul, add_zero]

variable {x : K}

private lemma scalable_extension [NumberField K] (hm : 2 ≤ m)
    (U : (AdjoinRoot (cyclotomic m K))ˣ)
    (hpos : ∀ h : m = 2, ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v (quadraticValue h U)) :
    ∃ W : K[X], AdjoinRoot.mk (cyclotomic m K) W = ↑U ∧ Scalable x m W := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨W, hW, hrest⟩ := extend_primitive (m := m) (K := K) U
  refine ⟨W, hW, fun φ t ht => ?_⟩
  by_cases hp : IsPrimitiveRoot t m
  · have hroot := (primitive_eval_iff φ t).mpr hp
    have hu := (U.isUnit.map (AdjoinRoot.lift φ t hroot)).ne_zero
    rw [← hW, AdjoinRoot.lift_mk] at hu
    refine ⟨hu, fun hx hφ hc => ?_⟩
    have hs := Complex.mul_conj t
    rw [hc, ← sq, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one ht (NeZero.ne m), one_pow, Complex.ofReal_one] at hs
    have h2 := le_antisymm (Nat.le_of_dvd (by decide) (hp.dvd_of_pow_eq_one 2 hs)) hm
    have ht' : t = -1 := (sq_eq_one_iff.mp hs).resolve_left (hp.ne_one hm)
    have hr := ComplexEmbedding.isReal_iff.mpr hφ
    have hv : |hr.embedding x| ≤ 1 := by
      rwa [← Real.norm_eq_abs, ← Complex.norm_real, hr.coe_embedding_apply]
    have h := hpos h2 hr.embedding hv
    rw [← hW, quadraticValue, AdjoinRoot.lift_mk, eval₂_id] at h
    rw [ht', show (-1 : ℂ) = φ (-1) by simp, eval₂_at_apply]
    exact h
  · rw [hrest φ t ht hp]
    simp

variable [Algebra K ℂ]

private lemma mk_eq_of_primitive [NeZero m] {P Q : K[X]}
    (h : ∀ t : ℂ, IsPrimitiveRoot t m →
      P.eval₂ (algebraMap K ℂ) t = Q.eval₂ (algebraMap K ℂ) t) :
    AdjoinRoot.mk (cyclotomic m K) P = AdjoinRoot.mk (cyclotomic m K) Q := by
  rw [AdjoinRoot.mk_eq_mk, ← map_dvd_map' (algebraMap K ℂ), map_cyclotomic,
    cyclotomic_eq_prod_X_sub_primitiveRoots (principal_primitive m)]
  refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hne =>
    pairwise_coprime_X_sub_C (Function.injective_id (α := ℂ)) hne) fun t ht => ?_
  rw [dvd_iff_isRoot, IsRoot.def, eval_map, eval₂_sub, sub_eq_zero]
  exact h t ((mem_primitiveRoots (NeZero.pos m)).mp ht)

/-- A grid radicand is a unit on every primitive component, since the
coefficient bound rules out vanishing at each of its complex points. -/
lemma Block.isUnit_radicand (p : Block k) (hx : ‖algebraMap K ℂ x‖ < 1) :
    IsUnit (AdjoinRoot.mk (cyclotomic p.m K) (1 + p.polynomial x)) := by
  have hc : IsCoprime (1 + p.polynomial x) (cyclotomic p.m K) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K ℂ _ _).mpr fun t => ?_
    by_cases ht : IsPrimitiveRoot t p.m
    · left
      obtain ⟨j, hj, hcop, rfl⟩ := (principal_primitive p.m).isPrimitiveRoot_iff.mp ht
      rw [aeval_def, eval₂_add, eval₂_one, eval₂_polynomial]
      simpa only [arg, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hj] using
        p.radicand_ne_zero hx (ZMod.unitOfCoprime j hcop)
    · exact Or.inr (mt (primitive_eval_iff (algebraMap K ℂ) t).mp ht)
  simpa only [AdjoinRoot.mk_self, isCoprime_zero_right] using
    hc.map (AdjoinRoot.mk (cyclotomic p.m K))

/-- Small representatives for arbitrary units of `K[T]/Φ_m`. The only
sign condition is at small real places in order two. -/
theorem primitive_representatives [NumberField K] (hgen : ℚ⟮x⟯ = ⊤)
    (hx : ‖algebraMap K ℂ x‖ < 1)
    (m : ℕ) (hm : 2 ≤ m) (U : (AdjoinRoot (cyclotomic m K))ˣ)
    (hpos : ∀ h : m = 2, ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v (quadraticValue h U)) :
    ∀ᶠ k in atTop, ∃ p : Block k, p.m = m ∧ ∃ V : (AdjoinRoot (cyclotomic m K))ˣ,
      1 + AdjoinRoot.mk (cyclotomic m K) (p.polynomial x) =
        ↑U * (V : AdjoinRoot (cyclotomic m K)) ^ m := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨W, hW, hscale⟩ := scalable_extension hm U hpos
  filter_upwards [small_representatives hgen m hm W hscale] with k hk
  obtain ⟨p, hp, V, hV⟩ := hk
  have he : AdjoinRoot.mk (cyclotomic m K) (1 + p.polynomial x) =
      AdjoinRoot.mk (cyclotomic m K) (W * V ^ m) := by
    apply mk_eq_of_primitive
    intro t ht
    rw [eval₂_add, eval₂_one, Block.eval₂_polynomial, eval₂_mul, eval₂_pow]
    exact hV t ht.pow_eq_one
  rw [map_add, map_one, map_mul, hW, map_pow] at he
  have hu := p.isUnit_radicand hx
  rw [hp, map_add, map_one, he, (Commute.all _ _).isUnit_mul_iff,
    isUnit_pow_iff (NeZero.ne m)] at hu
  exact ⟨p, hp, hu.2.unit, he⟩

#print axioms primitive_representatives
end TorsionFields
