import Universal.Tower
import Universal.ExactLevelsOrbit

/-! Section 6.1. The mean sees all word characters. With a fixed torsion argument,
restrict the same characters to its stabilizer before applying Fourier positivity. -/

noncomputable section
namespace TorsionFields
open IntermediateField Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]

/-- The sign and each individual block phase occur as single words, so the
common kernel of the words is exactly the prescribed arithmetic kernel. -/
theorem trivialAt_iff_modes (x : K) {n : ℕ} (hn : 2 ≤ n) (σ : Gal(ℂ/K)) :
    trivialAt x n σ ↔ ∀ (k : Levels n) (u : Word k.val),
      mode (algebraMap K ℂ x) u σ.toRingEquiv = 1 := by
  constructor
  · rintro ⟨he, hp⟩ k u
    have h := hp k.val (mem_Icc.mp k.property).2
    simp only [mode, he, h, one_pow, prod_const_one, one_mul]
  · intro h
    constructor
    · simpa [mode] using h ⟨2, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (1, fun _ => ⟨zeroBlock le_rfl, 0⟩)
    · intro k hk p
      have hlo := p.lo.trans p.hi
      let i : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hlo⟩
      have hp := h ⟨k, mem_Icc.mpr ⟨hlo, hk⟩⟩ (0, fun j => ⟨p, if j = i then 1 else 0⟩)
      simp only [mode, Fin.val_zero, pow_zero, one_mul] at hp
      rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hj])] at hp
      simpa [ZMod.val_one'' (show p.m ≠ 1 from ne_of_gt p.lo)] using hp

private lemma mem_fixing_simple_iff (z : ℂ) (σ : Gal(ℂ/K)) :
    σ ∈ K⟮z⟯.fixingSubgroup ↔ σ z = z := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (mem_adjoin_simple_self K z), ?_⟩
  intro h y hy
  have he : σ.toAlgHom.comp K⟮z⟯.val = K⟮z⟯.val :=
    adjoin_algHom_ext K (by rintro _ rfl; exact h)
  exact DFunLike.congr_fun he ⟨y, hy⟩

/-- Passing to a surjective finite image preserves the stabilizer test. -/
lemma fix_iff_translation {G R : Type} [Group G] [Group R]
    (ρ : G →* Gal(ℂ/K)) (π : G →* R) (hπ : Function.Surjective π)
    (z c : ℂ) (f : R → ℂ) (hf : ∀ g, ρ g z = c + f (π g)) (σ : G) :
    ρ σ z = z ↔ ∀ a, f (a * π σ) = f a := by
  constructor
  · intro hs a
    obtain ⟨g, rfl⟩ := hπ a
    rw [← map_mul]
    exact add_left_cancel ((hf (g * σ)).symm.trans (by rw [map_mul, AlgEquiv.mul_apply, hs, hf]))
  · intro hs
    have h : f (π σ) = f (π 1) := by simpa only [one_mul, map_one] using hs 1
    rw [hf, h, ← hf, map_one, AlgEquiv.one_apply]

variable (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

include hx in
theorem fix_primitiveMean_iff (n : ℕ) [NeZero n] (hn : 2 ≤ n) (σ : Gal(ℂ/K)) :
    σ (primitiveMean (algebraMap K ℂ x) n) = primitiveMean (algebraMap K ℂ x) n ↔
      trivialAt x n σ := by
  obtain ⟨R, _, _, ⟨M⟩⟩ := exists_model x hx ⊥ n
  refine (fix_iff_translation (MonoidHom.id _) M.read M.onto _ 0 M.avg
    (fun g => (M.map_primitiveMean hx g).trans (zero_add _).symm) σ).trans ?_
  rw [M.avg_stabilizer hx, trivialAt_iff_modes x hn]
  simp only [M.mode_read]

include hx in
/-- On the subgroup fixing `q`, the chord weights are positive real numbers.
Even words that restrict to the same character cannot cancel. -/
theorem fix_F_iff_of_fix_argument {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {q : ℂ} (hq : IsPrimitiveRoot q n) (σ : Gal(ℂ/K)) (hσ : σ q = q) :
    σ (F (algebraMap K ℂ x) q) = F (algebraMap K ℂ x) q ↔ trivialAt x n σ := by
  obtain ⟨R, _, _, ⟨M⟩⟩ := exists_model x hx ⊥ n
  let G := K⟮q⟯.fixingSubgroup
  let π := M.read.comp G.subtype
  let H := π.range
  let I := Σ k : Levels n, Word k.val
  let χ (i : I) := (M.modeAt i.1 i.2).comp H.subtype
  let c (i : I) := (↑(d i.1.val * Hilbert12.TorsionSeparation.W q i.1.val) : ℂ) *
    weight (algebraMap K ℂ x) i.2
  let f (a : H) := ∑ i : I, c i * χ i a
  have hc (i : I) : 0 < (c i).re + (c i).im := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp i.1.property
    have hd := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hlo
    have hw := lt_of_le_of_ne (Hilbert12.TorsionSeparation.W_nonneg q _)
      (Hilbert12.TorsionSeparation.W_ne_zero_of_primitive hq hhi).symm
    simpa only [c, Complex.re_ofReal_mul, Complex.im_ofReal_mul, l, mul_add] using
      mul_pos (mul_pos hd hw) (weight_pos hlo hx i.2)
  have hf (g : G) : G.subtype g (F (algebraMap K ℂ x) q) = 2 + q + f (π.rangeRestrict g) := by
    have hg : G.subtype g q = q := (mem_fixing_simple_iff q g.val).mp g.property
    rw [F_orbit x hx (NeZero.pos n) hq.pow_eq_one, hg]
    dsimp only [f, I]
    rw [Fintype.sum_sigma]
    have he (k : Levels n) (u : Word k.val) :
        χ ⟨k, u⟩ (π.rangeRestrict g) = mode (algebraMap K ℂ x) u (G.subtype g).toRingEquiv :=
      M.mode_read k u (G.subtype g)
    simp only [c, he, Complex.ofReal_mul, W_unit (hq.norm'_eq_one (NeZero.ne _)), mul_sum,
      mul_assoc]
  let s : G := ⟨σ, (mem_fixing_simple_iff q σ).mpr hσ⟩
  refine (fix_iff_translation G.subtype π.rangeRestrict π.rangeRestrict_surjective
    _ (2 + q) f hf s).trans ?_
  rw [Hilbert12.stabilizer_expansion (f := f) (χ := χ) (fun _ => rfl) hc,
    trivialAt_iff_modes x hn]
  change (∀ i : I, M.modeAt i.1 i.2 (M.read σ) = 1) ↔ _
  simp only [I, Sigma.forall, M.mode_read]

/-- The algebraic part of the fixed field suffices although `ℂ/K` itself is not algebraic. -/
lemma eq_algebraic_fixed {E : IntermediateField K ℂ} (ha : E ≤ algebraicClosure K ℂ) :
    E = algebraicClosure K ℂ ⊓ fixedField E.fixingSubgroup := by
  refine le_antisymm (le_inf ha ((IntermediateField.le_iff_le _ _).mpr le_rfl)) ?_
  intro z hz
  obtain ⟨hz', hf⟩ := IntermediateField.mem_inf.mp hz
  exact (mem_iff_fixingSubgroup_complex E (mem_algebraicClosure_iff.mp hz')).mpr
    ((mem_fixedField_iff _ _).mp hf)

private lemma root_adjoin_le (K : Type) [Field K] [Algebra K ℂ] {n : ℕ} [NeZero n]
    {q : ℂ} (hq : IsPrimitiveRoot q n) : K⟮q⟯ ≤ algebraicClosure K ℂ := by
  apply adjoin_simple_le_iff.mpr
  apply mem_algebraicClosure_iff.mpr
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow (NeZero.pos n)
  rw [hq.pow_eq_one]
  exact isIntegral_one

/-- The mean, the joint field at any primitive argument, and the single value at
the principal argument give the three exact field identities. -/
theorem exact_fields (n : ℕ) [NeZero n] (hn : 2 ≤ n) : ExactFields x hx n := by
  have hY : K⟮primitiveMean (algebraMap K ℂ x) n⟯ ≤ algebraicClosure K ℂ :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr (isAlgebraic_primitiveMean n x hx))
  have mean : K⟮primitiveMean (algebraMap K ℂ x) n⟯ = levelField x hx n := by
    rw [eq_algebraic_fixed hY, levelField]
    congr 2
    ext σ
    rw [mem_fixing_simple_iff, fix_primitiveMean_iff x hx n hn, mem_levelKernel]
  have joint (q : ℂ) (hq : IsPrimitiveRoot q n) :
      IntermediateField.adjoin K ({q, F (algebraMap K ℂ x) q} : Set ℂ) = levelField x hx n ⊔ K⟮q⟯ := by
    have hq' := root_adjoin_le K hq
    have hF : K⟮F (algebraMap K ℂ x) q⟯ ≤ algebraicClosure K ℂ :=
      adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr
        (isAlgebraic_F x hx ⟨n, NeZero.pos n, hq.pow_eq_one⟩))
    rw [← Set.singleton_union, adjoin_union, ← mean, eq_algebraic_fixed (sup_le hq' hF),
      eq_algebraic_fixed (sup_le hY hq')]
    congr 2
    ext σ
    simp only [fixingSubgroup_sup, Subgroup.mem_inf, mem_fixing_simple_iff,
      fix_primitiveMean_iff x hx n hn]
    exact (and_congr_right (fix_F_iff_of_fix_argument x hx hn hq σ)).trans and_comm
  refine ⟨mean, joint, ?_⟩
  have hp := principal_primitive n
  have hle : K⟮principal n⟯ ≤ K⟮F (algebraMap K ℂ x) (principal n)⟯ := by
    apply adjoin_simple_le_iff.mpr
    have ha := mem_algebraicClosure_iff.mp (adjoin_simple_le_iff.mp (root_adjoin_le K hp))
    apply (mem_iff_fixingSubgroup_complex _ ha).mpr
    intro σ hσ
    exact fix_principal_of_fix_F x hx n σ ((mem_fixing_simple_iff _ _).mp hσ)
  rw [← joint _ hp, ← Set.singleton_union, adjoin_union, sup_eq_right.mpr hle]

theorem levelField_mono : Monotone (levelField x hx) := by
  intro n n' hle
  refine inf_le_inf_left _ (fixedField_le ?_)
  intro σ hσ
  obtain ⟨he, hp⟩ := (mem_levelKernel x hx n' σ).mp hσ
  exact (mem_levelKernel x hx n σ).mpr ⟨he, fun k hk => hp k (hk.trans hle)⟩

include hx in
/-- Principal-value fields form a tower for divisibility of positive orders. -/
theorem principal_field_mono {n n' : ℕ} [NeZero n'] (hn : 2 ≤ n) (hd : n ∣ n') :
    K⟮F (algebraMap K ℂ x) (principal n)⟯ ≤ K⟮F (algebraMap K ℂ x) (principal n')⟯ := by
  let : NeZero n := ⟨by omega⟩
  have hle := Nat.le_of_dvd (NeZero.pos n') hd
  rw [(exact_fields x hx n hn).single, (exact_fields x hx n' (hn.trans hle)).single]
  refine sup_le_sup (levelField_mono x hx hle) (adjoin_simple_le_iff.mpr ?_)
  obtain ⟨i, _, hi⟩ := (principal_primitive n').eq_pow_of_pow_eq_one
    (((principal_primitive n).pow_eq_one_iff_dvd n').mpr hd)
  rw [← hi]
  exact pow_mem (mem_adjoin_simple_self K _) _

end TorsionFields
