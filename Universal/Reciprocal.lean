import Universal.Grid

/-! Conjugate-compatible root choices and interpolation on all roots of unity. -/

noncomputable section
namespace TorsionFields
open NumberField Polynomial
open scoped Classical ComplexConjugate

/-- On each two-element orbit choose a root on one side and reflect it.
At fixed points use the nonnegative real root. -/
lemma equivariant_roots {α : Type*} (c : α → α) (hc : Function.Involutive c)
    (u : α → ℂ) (hu : ∀ a, u (c a) = conj (u a))
    (hreal : ∀ a, c a = a → 0 ≤ (u a).re) {m : ℕ} (hm : 0 < m) :
    ∃ r : α → ℂ, (∀ a, r (c a) = conj (r a)) ∧ ∀ a, r a ^ m = u a := by
  have hex : ∀ a, ∃ z : ℂ, z ^ m = u a ∧ (c a = a → conj z = z) := by
    intro a
    by_cases h : c a = a
    · have he : ((u a).re : ℂ) = u a := Complex.conj_eq_iff_re.mp (by rw [← hu, h])
      refine ⟨↑((u a).re ^ (m : ℝ)⁻¹), ?_, fun _ => Complex.conj_ofReal _⟩
      rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (hreal a h) hm.ne', he]
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u a) hm
      exact ⟨z, hz, fun e => (h e).elim⟩
  choose r hr hfix using hex
  let : LinearOrder α := linearOrderOfSTO WellOrderingRel
  refine ⟨fun a => if a ≤ c a then r a else conj (r (c a)), ?_, ?_⟩
  · intro a
    dsimp only
    rw [hc a]
    rcases lt_trichotomy a (c a) with h | h | h
    · rw [ite_eq_right h.not_ge, ite_eq_left h.le]
    · rw [← h, ite_eq_left le_rfl, hfix a h.symm]
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge, starRingEnd_self_apply]
  · intro a
    dsimp only
    split
    · exact hr a
    · rw [← map_pow, hr, hu, starRingEnd_self_apply]

def inverseFourier {m : ℕ} (f : ℂ → ℂ) (i : Fin m) : ℂ :=
  ∑ s ∈ nthRootsFinset m (1 : ℂ), (f s / m) * (s⁻¹)^i.val

lemma inverseFourier_conj {m : ℕ} {f g : ℂ → ℂ}
    (h : ∀ s, g (conj s) = conj (f s)) (i : Fin m) :
    inverseFourier g i = conj (inverseFourier f i) := by
  unfold inverseFourier
  rw [map_sum]
  symm
  refine Finset.sum_nbij' conj conj
    (fun _ hs => map_mem_nthRootsFinset_one hs (starRingEnd ℂ))
    (fun _ hs => map_mem_nthRootsFinset_one hs (starRingEnd ℂ))
    (fun _ _ => starRingEnd_self_apply _) (fun _ _ => starRingEnd_self_apply _) ?_
  intro s _
  rw [h, map_mul, map_div₀, map_natCast, map_pow, map_inv₀]

/-- The geometric kernel is supported only at the evaluation point. -/
lemma inverseFourier_eval {m : ℕ} (hm : 0 < m) (f : ℂ → ℂ) {t : ℂ} (ht : t^m = 1) :
    ∑ i : Fin m, inverseFourier f i * t^i.val = f t := by
  have hmem := (mem_nthRootsFinset hm _).mpr ht
  simp only [inverseFourier, Finset.sum_mul, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem t hmem]
  · rw [inv_mul_cancel₀ (ne_zero_of_mem_nthRootsFinset one_ne_zero hmem)]
    simp [hm.ne']
  · intro s hs hne
    have hs0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hs
    have hst : s⁻¹ * t ≠ 1 := mt (inv_mul_eq_one₀ hs0).mp hne
    have hg := geom_sum_mul (s⁻¹ * t) m
    rw [Finset.sum_range, mul_pow, inv_pow, (mem_nthRootsFinset hm _).mp hs,
      ht, inv_one, mul_one, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hst), mul_zero]

/-- At small embeddings interpolate reciprocal roots; at large embeddings the
whole table is zero. Conjugation acts simultaneously on the embedding and root. -/
theorem reciprocal_table {K : Type} [Field K] [NumberField K] {x : K} {m : ℕ}
    (hm : 2 ≤ m) {U : Polynomial K} (hU : Scalable x m U) : ReciprocalTable x m U := by
  have hm' : 0 < m := by omega
  let c : (K →+* ℂ) × ℂ → (K →+* ℂ) × ℂ := fun p =>
    (ComplexEmbedding.conjugate p.1, conj p.2)
  let u : (K →+* ℂ) × ℂ → ℂ := fun p =>
    if p.2^m = 1 ∧ ‖p.1 x‖ ≤ 1 then U.eval₂ p.1 p.2 else 0
  have hc : Function.Involutive c := fun p =>
    Prod.ext (ComplexEmbedding.involutive_conjugate K p.1) (starRingEnd_self_apply p.2)
  have hu : ∀ p, u (c p) = conj (u p) := by
    rintro ⟨φ, t⟩
    have ht : (conj t)^m = 1 ↔ t^m = 1 := by
      rw [← map_pow, map_eq_one_iff _ (starRingEnd ℂ).injective]
    simp only [u, c, ht, ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
    split
    · exact (U.hom_eval₂ φ (starRingEnd ℂ) t).symm
    · exact (map_zero _).symm
  have hreal : ∀ p, c p = p → 0 ≤ (u p).re := by
    intro p hp
    unfold u
    split
    · next h =>
      exact ((hU _ _ h.1).2 h.2 (congrArg Prod.fst hp) (congrArg Prod.snd hp)).le
    · exact le_rfl
  obtain ⟨r, hr, hrpow⟩ := equivariant_roots c hc u hu hreal hm'
  let f (φ : K →+* ℂ) (t : ℂ) := (r (φ, t))⁻¹
  refine ⟨fun i φ => inverseFourier (f φ) i, ?_, ?_⟩
  · intro i φ
    apply inverseFourier_conj
    intro t
    change (r (c (φ, t)))⁻¹ = conj (r (φ, t))⁻¹
    rw [hr, map_inv₀]
  · intro φ t ht hφ
    rw [inverseFourier_eval hm' _ ht]
    change U.eval₂ φ t * ((r (φ, t))⁻¹)^m = 1
    rw [inv_pow, hrpow, show u (φ, t) = U.eval₂ φ t from ite_eq_left ⟨ht, hφ⟩]
    exact mul_inv_cancel₀ (hU φ t ht).1

end TorsionFields
