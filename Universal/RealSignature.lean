import Universal.Spectrum
import Universal.Grid

/-! Real conjugation on the individual phases and the quadratic sign correction. -/

noncomputable section
open Complex NumberField Hilbert12.Circular
open scoped Classical ComplexConjugate
namespace TorsionFields

variable {K : Type} [Field K] [Algebra K ℂ] {v : K →+* ℝ} {σ : Gal(ℂ/K)} {x : K}

/-- Transport ordinary conjugation along an extension of the real embedding. -/
theorem exists_realAction [NumberField K] (v : K →+* ℝ) :
    ∃ σ : Gal(ℂ/K), realAction K v σ := by
  obtain ⟨t, ht⟩ := exists_complex_aut_of_embedding ((algebraMap ℝ ℂ).comp v)
  change ∀ a, t (algebraMap K ℂ a) = (v a : ℂ) at ht
  let σ : Gal(ℂ/K) := AlgEquiv.ofRingEquiv
    (f := (t.trans (starRingAut (R := ℂ))).trans t.symm) (by
      intro a
      apply t.symm_apply_eq.mpr
      change conj (t (algebraMap K ℂ a)) = _
      rw [ht, conj_ofReal])
  exact ⟨σ, t, ht, fun _ => t.apply_symm_apply _⟩

lemma realAction.eps_eq_neg_one (hσ : realAction K v σ) : eps σ.toRingEquiv = -1 := by
  obtain ⟨t, _, ht⟩ := hσ
  have hI : t I ^ 2 = I ^ 2 := by rw [← map_pow, I_sq, map_neg, map_one]
  change σ I / I = -1
  rw [div_eq_iff I_ne_zero, neg_one_mul]
  apply t.injective
  rw [ht, map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI with h | h <;> simp [h]

private lemma conj_fixed_of_sq_pos {z : ℂ} (he : conj (z ^ 2) = z ^ 2)
    (hp : 0 < (z ^ 2).re) : conj z = z := by
  rw [map_pow] at he
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right fun h => ?_
  have hn := mul_conj z
  rw [h, mul_neg, ← sq] at hn
  have hneg := congrArg Complex.re hn
  rw [neg_re, ofReal_re] at hneg
  exact (not_lt.mpr (normSq_nonneg z)) (hneg ▸ neg_lt_zero.mpr hp)

section Phases

variable {m : ℕ} [NeZero m] {r : (ZMod m)ˣ → ℂ}

/-- A nontrivial involution of the primitive indices has two-element orbits.
Use the root at the smaller index, and its image at the other index. -/
private lemma phaseOf_involution (ρ : RingAut ℂ) (hinv : ∀ z, ρ (ρ z) = z)
    (hc : cyc m ρ ≠ 1) (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, ρ (r i ^ m) = r (cyc m ρ * i) ^ m) : phaseOf r ρ = 1 := by
  let c := cyc m ρ
  have hρ : ρ * ρ = 1 := RingEquiv.ext hinv
  have hcc (i : (ZMod m)ˣ) : c * (c * i) = i := by
    rw [← mul_assoc, show c * c = 1 by rw [← map_mul, hρ, map_one], one_mul]
  let s (i : (ZMod m)ˣ) := if i.val.val < (c * i).val.val then r i else ρ (r (c * i))
  have hs (i) : s i ^ m = r i ^ m := by
    dsimp only [s]
    split
    · rfl
    · rw [← map_pow, he, hcc]
  have hn (i) : s i ≠ 0 := by
    dsimp only [s]
    split
    · exact hr _
    · exact (map_ne_zero ρ).mpr (hr _)
  rw [← phaseOf_change hr hs ρ]
  apply phaseOf_eq_one_of_equivariant hn
  intro i
  have hne : i.val.val ≠ (c * i).val.val := by
    intro h
    have hi : c * i = i := Units.ext (ZMod.val_injective m h.symm)
    exact hc (mul_right_cancel (hi.trans (one_mul i).symm))
  change ρ (s i) = s (c * i)
  simp only [s, hcc]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, hinv]

/-- The only possible fixed primitive index has order two. Its square root
is already fixed when the radicand has positive real part at this embedding. -/
lemma phaseOf_conjugation (hm : 2 ≤ m) (ρ t : RingAut ℂ)
    (ht : ∀ z, t (ρ z) = conj (t z)) (hr : ∀ i, r i ≠ 0)
    (he : ∀ i, ρ (r i ^ m) = r (cyc m ρ * i) ^ m)
    (hp : m = 2 → ∀ i, 0 < (t (r i ^ m)).re) : phaseOf r ρ = 1 := by
  by_cases hc : cyc m ρ = 1
  · have hζ := (principal_primitive m).pow_eq_one
    have hf : ρ (principal m) = principal m := by
      rw [cyc_spec ρ hζ, hc, Units.val_one, (ZMod.val_eq_one hm _).mpr rfl, pow_one]
    have hn : ‖t (principal m)‖ = 1 :=
      norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (NeZero.ne m)
    have hs := mul_conj (t (principal m))
    rw [← ht, hf, ← sq, normSq_eq_norm_sq, hn, one_pow, ofReal_one, ← map_pow] at hs
    have h2 : m = 2 := le_antisymm (Nat.le_of_dvd (by decide)
      ((principal_primitive m).dvd_of_pow_eq_one 2 (t.injective (hs.trans (map_one t).symm)))) hm
    apply phaseOf_eq_one_of_equivariant hr
    intro i
    rw [hc, one_mul]
    apply t.injective
    rw [ht]
    apply conj_fixed_of_sq_pos
    · have h := he i
      rw [hc, one_mul, h2] at h
      rw [← map_pow, ← ht, h]
    · have h := hp h2 i
      rwa [h2, map_pow] at h
  · exact phaseOf_involution ρ (fun z => t.injective (by rw [ht, ht, starRingEnd_self_apply]))
      hc hr he

/-- A scalable table contributes no sign at a small real place, for any
choice of its roots. -/
theorem phaseOf_realAction (hm : 2 ≤ m) {U : Polynomial K}
    (hr : ∀ w, r w ^ m = U.eval₂ (algebraMap K ℂ) (principal m ^ w.val.val))
    (hU : Scalable x m U) (hv : |v x| ≤ 1) (hσ : realAction K v σ) :
    phaseOf r σ.toRingEquiv = 1 := by
  obtain ⟨t, ht, hconj⟩ := hσ
  have hζ (i : (ZMod m)ˣ) : (principal m ^ i.val.val) ^ m = 1 := by
    rw [pow_right_comm, (principal_primitive m).pow_eq_one, one_pow]
  apply phaseOf_conjugation hm σ.toRingEquiv t hconj
  · intro i h
    apply (hU (algebraMap K ℂ) _ (hζ i)).1
    rw [← hr, h, zero_pow (NeZero.ne m)]
  · intro i
    change σ.toAlgHom.toRingHom (r i ^ m) = _
    rw [hr, hr, Polynomial.hom_eval₂,
      show σ.toAlgHom.toRingHom.comp (algebraMap K ℂ) = algebraMap K ℂ from RingHom.ext σ.commutes]
    exact congrArg (fun z => U.eval₂ (algebraMap K ℂ) z)
      (cyc_pow σ.toRingEquiv (principal_primitive m).pow_eq_one i.val)
  · intro hm2 i
    let φ := t.toRingHom.comp (algebraMap K ℂ)
    have hφ (a) : φ a = (v a : ℂ) := ht a
    have hz : t (principal m ^ i.val.val) ^ m = 1 := by rw [← map_pow, hζ, map_one]
    change 0 < (t.toRingHom (r i ^ m)).re
    rw [hr, Polynomial.hom_eval₂]
    apply (hU φ _ hz).2
    · simpa only [hφ, norm_real, Real.norm_eq_abs] using hv
    · exact RingHom.ext fun a => by rw [ComplexEmbedding.conjugate_coe_eq, hφ, conj_ofReal]
    · subst m
      rcases sq_eq_one_iff.mp hz with h | h <;> simp [h]

theorem Slot.phaseOf_realAction (s : Slot x) (hv : |v x| ≤ 1) (hσ : realAction K v σ) :
    phaseOf s.r σ.toRingEquiv = 1 :=
  TorsionFields.phaseOf_realAction s.lo s.pow s.admissible hv hσ

end Phases

section Blocks

variable {k : ℕ}

/-- The coefficient bound also holds on the boundary of the disk. -/
private lemma Block.pos_radicand_closed (p : Block k) {X : ℂ} (hx : ‖X‖ ≤ 1)
    (i : (ZMod p.m)ˣ) : 0 < (1 + p.arg X i).re := by
  have hclosed : IsClosed {z : ℂ | ‖p.arg z i‖ ≤ 1 / (100 * (k : ℝ)^3)} := by
    apply isClosed_le _ continuous_const
    unfold Block.arg Block.eval
    fun_prop
  have hb : X ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact hx
  have h : ‖p.arg X i‖ ≤ 1 / (100 * (k : ℝ)^3) :=
    closure_minimal (fun _ hz => norm_arg p (mem_ball_zero_iff.mp hz) i) hclosed hb
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  have hc : (2 : ℝ)^3 ≤ (k : ℝ)^3 := by gcongr
  have hlt : ‖p.arg X i‖ < 1 := h.trans_lt (by
    rw [div_lt_iff₀ (by positivity), one_mul]
    linarith)
  rw [add_re, one_re]
  linarith [(abs_le.mp (abs_re_le_norm (p.arg X i))).1]

/-- Even if the designated embedding is not small, the small real embedding
ensures that the literal radicands do not vanish. -/
theorem Block.phase_realAction (p : Block k) (hv : |v x| ≤ 1) (hσ : realAction K v σ) :
    p.phase (algebraMap K ℂ x) σ.toRingEquiv = 1 := by
  obtain ⟨t, ht, hconj⟩ := hσ
  let X := algebraMap K ℂ x
  have hpos (i) : 0 < (t (1 + p.arg X i)).re := by
    rw [map_add, map_one, p.map_arg, show t X = (v x : ℂ) from ht x]
    exact p.pos_radicand_closed (by simpa using hv) _
  have hpow (i) : p.root X 1 i ^ p.m = 1 + p.arg X i := by
    have hn : 1 + p.arg X i ≠ 0 := fun h => by
      have := hpos i
      rw [h, map_zero, zero_re] at this
      exact lt_irrefl _ this
    rw [Block.root, one_mul, ← exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p.m)), exp_log hn]
  apply phaseOf_conjugation p.lo σ.toRingEquiv t hconj (p.root_ne_zero X 1)
  · intro i
    rw [hpow, hpow, map_add, map_one, p.map_arg, show σ.toRingEquiv X = X from σ.commutes x]
  · intro _ i
    rw [hpow]
    exact hpos i

theorem mode_realAction (u : Word k) (hv : |v x| ≤ 1) (hσ : realAction K v σ) :
    mode (algebraMap K ℂ x) u σ.toRingEquiv = (-1) ^ u.1.val := by
  simp [mode, hσ.eps_eq_neg_one, Block.phase_realAction _ hv hσ]

theorem mode_evenAtSmall (x : K) (u : Word k) :
    EvenAtSmall x (fun σ => mode (algebraMap K ℂ x) u σ.toRingEquiv) := by
  intro v w hv hw σ τ hσ hτ
  exact (mode_realAction u hv hσ).trans (mode_realAction u hw hτ).symm

end Blocks

section Quadratic

variable {b : K} {s : ℂ}

lemma realAction.sqrt_sign (hσ : realAction K v σ) (hb : b ≠ 0)
    (hs : s ^ 2 = algebraMap K ℂ b) : σ s / s = 1 ↔ 0 < v b := by
  obtain ⟨t, ht, hconj⟩ := hσ
  have hn : s ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 2 ≠ 0), eq_comm, map_eq_zero] at hs
    exact hb hs
  have he : t s ^ 2 = (v b : ℂ) := by rw [← map_pow, hs, ht]
  rw [div_eq_iff hn, one_mul, ← t.injective.eq_iff, hconj]
  constructor
  · intro h
    have hf := mul_conj (t s)
    rw [h, ← sq, he, ofReal_inj] at hf
    rw [hf]
    exact normSq_pos.mpr ((map_ne_zero t).mpr hn)
  · intro h
    exact conj_fixed_of_sq_pos (by rw [he, conj_ofReal]) (by rwa [he, ofReal_re])

lemma phaseOf_two (s : ℂ) (ρ : RingAut ℂ) :
    phaseOf (m := 2) (fun _ => s) ρ = ρ s / s := by
  have hr : R (m := 2) (fun _ => s) 1 = s := by
    rw [R, Fintype.prod_unique, show (default : (ZMod 2)ˣ) = 1 from Subsingleton.elim _ _,
      inv_one, Units.val_one, one_mul, (ZMod.val_eq_one (by decide : 1 < 2) _).mpr rfl, pow_one]
  rw [phaseOf, show cyc 2 ρ = 1 from Subsingleton.elim _ _, inv_one, Units.val_one, hr]

variable [NumberField K]

private def squareSlot (hb : b ≠ 0) (hs : s ^ 2 = algebraMap K ℂ b)
    (hp : ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v b) : Slot x where
  m := 2
  lo := le_rfl
  U := Polynomial.C b
  admissible := by
    intro φ z _
    rw [Polynomial.eval₂_C]
    refine ⟨(map_ne_zero φ).mpr hb, fun hx hφ _ => ?_⟩
    have h := ComplexEmbedding.isReal_iff.mpr hφ
    apply hp h.embedding
    rwa [← Real.norm_eq_abs, ← norm_real, h.coe_embedding_apply]
  r := fun _ => s
  pow := fun _ => by rw [Polynomial.eval₂_C, hs]

/-- A constant quadratic radicand either is already positive at every small
real place, or becomes so after the single global twist by `-1`. -/
theorem quadratic_slot (hb : b ≠ 0) (hs : s ^ 2 = algebraMap K ℂ b)
    (heven : EvenAtSmall x (fun σ => σ s / s)) :
    ∃ e : Fin 2, ∃ t : Slot x, ∀ σ : Gal(ℂ/K),
      σ s / s = eps σ.toRingEquiv ^ e.val * phaseOf t.r σ.toRingEquiv := by
  by_cases h : ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v b
  · refine ⟨0, squareSlot hb hs h, fun σ => ?_⟩
    rw [Fin.val_zero, pow_zero, one_mul]
    exact (phaseOf_two s σ.toRingEquiv).symm
  · push Not at h
    obtain ⟨w, hw, hbw⟩ := h
    obtain ⟨τ, hτ⟩ := exists_realAction w
    have hp (v : K →+* ℝ) (hv : |v x| ≤ 1) : 0 < v (-b) := by
      obtain ⟨σ, hσ⟩ := exists_realAction v
      rw [map_neg, neg_pos]
      refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) ((map_ne_zero v).mpr hb)
      exact (not_lt.mpr hbw) ((hτ.sqrt_sign hb hs).mp
        ((heven v w hv hw σ τ hσ hτ).symm.trans ((hσ.sqrt_sign hb hs).mpr h)))
    have hs' : (I * s) ^ 2 = algebraMap K ℂ (-b) := by rw [mul_pow, I_sq, hs, neg_one_mul, map_neg]
    refine ⟨1, squareSlot (neg_ne_zero.mpr hb) hs' hp, fun σ => ?_⟩
    change σ.toRingEquiv s / s = eps σ.toRingEquiv ^ (1 : Fin 2).val *
      phaseOf (m := 2) (fun _ => I * s) σ.toRingEquiv
    rw [Fin.val_one, pow_one, phaseOf_two, map_mul, mul_div_mul_comm]
    change _ = eps σ.toRingEquiv * (eps σ.toRingEquiv * _)
    rw [← mul_assoc, ← sq, eps_sq, one_mul]

end Quadratic
end TorsionFields
