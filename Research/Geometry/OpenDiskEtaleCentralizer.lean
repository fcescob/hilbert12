import Research.Geometry.OpenDiskEtale

/-! A pointed centralizer is determined by its differential. On degree `n ≥ 2`,
pullback gains at least two factors of the linear scale, whereas cancellation
of the differential costs just one. No diagonalization is needed. -/
namespace TorsionFields.Geometry.OpenDisk

open IsLocalRing MvPowerSeries Rigidity.Chart
open scoped Classical

variable {O : Type} [CommRing O] [IsDomain O] {J : Type} [Fintype J]
  {g h : R O J →ₐ[O] R O J}

local notation "I" => PrimeSpectrum.asIdeal (origin O J)

private lemma preserves_origin (hg : ∀ i, constantCoeff (g (X i)) = 0) : Ideal.map g I ≤ I := by
  apply Ideal.map_le_iff_le_comap.mpr
  refine le_trans origin_eq_span.le (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact hg i

/-- Once two maps agree through order `< n`, improving the variables improves
all functions modulo any ideal containing terms of degree `n + 1`. -/
private lemma improve_all {n : ℕ} {W : Ideal (R O J)} (hh : Ideal.map h I ≤ I)
    (hn : ∀ t, g t - h t ∈ I ^ n) (hw : I ^ (n + 1) ≤ W)
    (hx : ∀ i, g (X i) - h (X i) ∈ W) (t : R O J) : g t - h t ∈ W := by
  have ht : t - C (constantCoeff t) ∈ Ideal.span (Set.range X) :=
    Disk.mem_span_X_of_constantCoeff_zero (by simp)
  suffices g (t - C (constantCoeff t)) - h (t - C (constantCoeff t)) ∈ W by
    rwa [map_sub, map_sub, show g (C _) = C (constantCoeff t) from g.commutes _,
      show h (C _) = C (constantCoeff t) from h.commutes _, sub_sub_sub_cancel_right] at this
  generalize t - C (constantCoeff t) = u at ht ⊢
  induction ht using Submodule.span_induction with
  | mem x hx' => obtain ⟨i, rfl⟩ := hx'; exact hx i
  | zero => rw [map_zero, map_zero, sub_zero]; exact W.zero_mem
  | add a b _ _ ha hb => rw [map_add, map_add, add_sub_add_comm]; exact W.add_mem ha hb
  | smul a x hx' ih =>
    have hxI : x ∈ I := origin_eq_span.ge hx'
    rw [smul_eq_mul, map_mul, map_mul, ← sub_add_sub_cancel _ (g a * h x), ← mul_sub, ← sub_mul]
    refine W.add_mem (W.mul_mem_left _ ih) (hw ?_)
    rw [pow_succ]
    exact Ideal.mul_mem_mul (hn a) (hh (Ideal.mem_map_of_mem h hxI))

omit [Fintype J] in
private lemma improve_sq {n : ℕ} (hg : Ideal.map g I ≤ I) (hh : Ideal.map h I ≤ I)
    (hn : ∀ t, g t - h t ∈ I ^ n) {t : R O J} (ht : t ∈ I ^ 2) :
    g t - h t ∈ I ^ (n + 1) := by
  rw [sq] at ht
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro a ha b hb
    rw [map_mul, map_mul, ← sub_add_sub_cancel _ (g a * h b), ← mul_sub, ← sub_mul, pow_succ]
    apply Ideal.add_mem
    · rw [mul_comm (g a)]
      exact Ideal.mul_mem_mul (hn b) (hg (Ideal.mem_map_of_mem g ha))
    · exact Ideal.mul_mem_mul (hn a) (hh (Ideal.mem_map_of_mem h hb))
  · intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb

/-- The order filtration is saturated for nonzero coefficient scalars. -/
private lemma cancel_scale {r : O} (hr : r ≠ 0) {t : R O J} {k n : ℕ}
    (ht : C r * t ∈ Ideal.span {C r} ^ (k + 1) * I ^ n ⊔ I ^ (n + 1)) :
    t ∈ Ideal.span {C r} ^ k * I ^ n ⊔ I ^ (n + 1) := by
  rw [pow_succ', mul_assoc] at ht
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨u, hu, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
  have h : C r * (t - u) ∈ I ^ (n + 1) := by rw [mul_sub, ← he, add_sub_cancel_left]; exact hb
  refine (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_left hu)).mp (Ideal.mem_sup_right ?_)
  apply (mem_origin_pow_iff _ _).mpr
  intro d hd
  have he := (mem_origin_pow_iff _ _).mp h d hd
  rw [coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hr

private lemma separated_scale [IsLocalRing O] [IsNoetherianRing O] {r : O}
    (hr : r ∈ maximalIdeal O) {t : R O J} {n : ℕ}
    (ht : ∀ k : ℕ, t ∈ Ideal.span {C r} ^ k * I ^ n ⊔ I ^ (n + 1)) : t ∈ I ^ (n + 1) := by
  apply (mem_origin_pow_iff _ _).mpr
  intro d hd
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O)
    Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro k
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ht k)
  rw [Ideal.span_singleton_pow, ← map_pow] at ha
  obtain ⟨u, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
  rw [map_add, (mem_origin_pow_iff _ _).mp hb d hd, add_zero, coeff_C_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hr k)

variable {p : ℕ} [Fact p.Prime] [IsDiscreteValuationRing O] [CharZero O] (D : OpenDisk p O J)

local notation "c" => (C ((p : O) ^ D.a) : R O J)
local notation "P" => Ideal.span {c}

private lemma f_scales : Ideal.map D.f I ≤ (P ⊔ I) * I := by
  apply Ideal.map_le_iff_le_comap.mpr
  refine le_trans origin_eq_span.le (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨B, _, hB⟩ := D.f_jacobian
  have hz (j : J) : constantCoeff (D.f (X j)) = 0 := by rw [D.f_center, constantCoeff_X]
  have he := sub_linear_mem_sq hz i
  rw [hB, show linearSubst ((p : O) ^ D.a • B) i = c * linearSubst B i by
    simp only [linearSubst, Matrix.smul_apply, smul_eq_mul, mul_smul,
      smul_eq_C_mul, Finset.mul_sum]] at he
  rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.sup_mul, ← sq]
  exact (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_left (Ideal.mul_mem_mul
    (Ideal.mem_span_singleton_self _) (show linearSubst B i ∈ I from constantCoeff_linearSubst _ _)))).mp
    (Ideal.mem_sup_right he)

private lemma gain_two {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (P ^ k * I ^ n ⊔ I ^ (n + 1)).map D.f ≤ P ^ (k + 2) * I ^ n ⊔ I ^ (n + 1) := by
  have hp : Ideal.map D.f P = P := by rw [Ideal.map_span, Set.image_singleton, D.f_scalar]
  have hi : Ideal.map D.f I ≤ I := D.f_scales.trans Ideal.mul_le_right
  have h₂ : (P ⊔ I) ^ n ≤ P ^ 2 ⊔ I := by
    refine (Ideal.pow_le_pow_right hn).trans ?_
    rw [sq, Ideal.sup_mul, Ideal.mul_sup, sq]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (Ideal.mul_le_left.trans le_sup_right)
  rw [Ideal.map_sup, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow, hp]
  refine sup_le ?_ ((Ideal.pow_right_mono hi _).trans le_sup_right)
  refine (Ideal.mul_mono le_rfl (Ideal.pow_right_mono D.f_scales n)).trans ?_
  rw [mul_pow]
  refine (Ideal.mul_mono le_rfl (Ideal.mul_mono h₂ le_rfl)).trans ?_
  rw [Ideal.sup_mul, Ideal.mul_sup, ← mul_assoc, ← pow_add, ← pow_succ']
  exact sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right)

/-- The differential is faithful on the pointed centralizer of the return map,
including commuting maps whose own differential is singular. -/
theorem eq_of_jacobian (hg : ∀ i, constantCoeff (g (X i)) = 0)
    (hh : ∀ i, constantCoeff (h (X i)) = 0)
    (cg : Commute g.toRingHom D.f) (ch : Commute h.toRingHom D.f)
    (he : jacobian (fun i => g (X i)) = jacobian (fun i => h (X i))) : g = h := by
  have hg' := preserves_origin hg
  have hh' := preserves_origin hh
  have h₁ : ∀ t, g t - h t ∈ I ^ 1 := by
    refine improve_all (n := 0) hh' (fun t => by simp) le_rfl fun i => ?_
    rw [pow_one]
    exact Ideal.sub_mem I (hg i) (hh i)
  have h₂ : ∀ t, g t - h t ∈ I ^ 2 := by
    refine improve_all hh' h₁ le_rfl fun i => ?_
    have hgi := sub_linear_mem_sq hg i
    rw [he] at hgi
    simpa only [sub_sub_sub_cancel_right] using (I ^ 2).sub_mem hgi (sub_linear_mem_sq hh i)
  have hc : (p : O) ^ D.a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hm : (p : O) ^ D.a ∈ maximalIdeal O := by
    rw [D.hp, Ideal.mem_span_singleton]
    exact dvd_pow_self _ D.pos.ne'
  have hall (n : ℕ) (hn : 2 ≤ n) : ∀ t, g t - h t ∈ I ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact h₂
    | succ n hn ih =>
      suffices ∀ k : ℕ, ∀ t, g t - h t ∈ P ^ k * I ^ n ⊔ I ^ (n + 1) from
        fun t => separated_scale hm (fun k => this k t)
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_mul]
        exact fun t => Ideal.mem_sup_left (ih t)
      | succ k hk =>
        refine improve_all hh' ih le_sup_right fun i => cancel_scale hc ?_
        obtain ⟨t, _, ht⟩ := D.f_linear_lift i
        have hs := improve_sq hg' hh' ih ht
        have eg : g (D.f t) = D.f (g t) := RingHom.congr_fun cg.eq t
        have eh : h (D.f t) = D.f (h t) := RingHom.congr_fun ch.eq t
        rw [map_sub, map_sub, sub_sub_sub_comm, eg, eh, ← map_sub, map_mul, map_mul,
          show g c = c from g.commutes _, show h c = c from h.commutes _, ← mul_sub] at hs
        exact (Submodule.sub_mem_iff_right _ (D.gain_two hn k (Ideal.mem_map_of_mem D.f (hk t)))).mp
          (Ideal.mem_sup_right hs)
  apply AlgHom.ext
  intro t
  apply sub_eq_zero.mp
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  exact (mem_origin_pow_iff _ _).mp (hall (d.degree + 2) (by omega) t) d (by omega)

#print axioms eq_of_jacobian

end TorsionFields.Geometry.OpenDisk
