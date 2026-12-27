import Universal.PhaseFields

noncomputable section
namespace TorsionFields.Ground
open IntermediateField NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {x : K} {k : ℕ} {p : Block k}

/-- An exponent-one congruence fixes the chosen radicals: their reductions are
nonzero, and reduction is injective on the possible root-of-unity factors. -/
private lemma fixes_radical {σ : Gal(ℂ/K)} {R F : Type} [CommRing R] [IsDomain R] [Field F]
    (hx : ‖algebraMap K ℂ x‖ < 1) (M : LocalFrobenius.Model p x σ 1 R F) :
    σ.toAlgHom.comp (radicalField x p).val = (radicalField x p).val := by
  have hc : cyc p.m σ.toRingEquiv = 1 := by
    apply Units.ext
    rw [M.cyc_eq, Nat.cast_one, Units.val_one]
  apply adjoin_algHom_ext K
  rintro _ (rfl | ⟨i, rfl⟩)
  · change σ.toRingEquiv (principal p.m) = principal p.m
    rw [cyc_spec σ.toRingEquiv (principal_primitive p.m).pow_eq_one, hc,
      ← map_one (cyc p.m), ← cyc_spec (1 : RingAut ℂ) (principal_primitive p.m).pow_eq_one]
    rfl
  · let r := p.root (algebraMap K ℂ x) 1 i
    change σ r = r
    have hr : r ≠ 0 := p.root_ne_zero _ _ i
    have hd : (σ r / r) ^ p.m = 1 := by
      rw [div_pow, ← map_pow, p.map_root_pow x hx σ i, hc, one_mul,
        div_self (pow_ne_zero _ hr)]
    obtain ⟨j, hj, hjr⟩ := (principal_primitive p.m).eq_pow_of_pow_eq_one hd
    have hred := M.frob (M.roots i) (M.zeta ^ j * M.roots i) (by
      rw [map_mul, map_pow, M.zeta_spec, M.roots_spec, hjr, div_mul_cancel₀ _ hr])
    have hp : M.roots i ^ p.m = p.localB M.point M.eighth (M.zeta ^ i.val.val) := by
      apply M.inj
      rw [map_pow, M.roots_spec, p.root_pow hx, p.map_localB, M.point_spec, M.eighth_spec,
        map_pow, M.zeta_spec, p.localB_complex]
      rfl
    have hu := M.units i
    rw [← hp, map_pow] at hu
    have hn : M.red (M.roots i) ≠ 0 := fun h => hu (by rw [h, zero_pow (NeZero.ne p.m)])
    rw [map_mul, map_pow, pow_one] at hred
    have hj0 : j = 0 := M.primitive.pow_inj hj (NeZero.pos _) (by
      rw [pow_zero]
      exact mul_right_cancel₀ hn (hred.trans (one_mul _).symm))
    apply (div_eq_one_iff_eq hr).mp
    rw [← hjr, hj0, pow_zero]

variable [NumberField K]

/-- Trivial inertia at every prime over a good ground prime. -/
theorem unramified_radical (hx : ‖algebraMap K ℂ x‖ < 1) (A : Budget.Data x) (p : Block k)
    [FiniteDimensional K (radicalField x p)] [IsGalois K (radicalField x p)]
    (e : 𝓞 K) (hex : Exclusion A p e) (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hD : (A.D : 𝓞 K) ∉ v.asIdeal)
    (hm : (p.m : 𝓞 K) ∉ v.asIdeal) (he : e ∉ v.asIdeal) :
    Unramified (radicalField x p) v.asIdeal := by
  let E := radicalField x p
  have : NumberField E := NumberField.of_module_finite K E
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  intro Q hQ hQv
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  let w : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : Q.IsMaximal := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have G := goodPrime A p e hex (holds_radical x p) v w h2 hD hm he
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(E/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) v.asIdeal Q,
    ← Subgroup.eq_bot_iff_card, Subgroup.eq_bot_iff_forall]
  intro τ hτ
  obtain ⟨σ, hσ⟩ := exists_complex_lift τ
  let M := G.modelOfCongr hx 1 τ hσ (fun a => by
    rw [pow_one]
    exact Ideal.mem_inertia.mp hτ a)
  exact AlgEquiv.ext fun a => Subtype.ext ((hσ a).symm.trans
    (DFunLike.congr_fun (fixes_radical hx M) a))

/-- Ramification indices in a subfield divide the indices upstairs. -/
theorem Unramified.of_le {E F : IntermediateField K ℂ} [FiniteDimensional K E]
    {P : Ideal (𝓞 K)} (h : Unramified E P) (hFE : F ≤ E) : Unramified F P := by
  let := (inclusion hFE).toAlgebra
  have : IsScalarTower K F E := .of_algebraMap_eq' rfl
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField F := NumberField.of_tower K E F
  intro Q hQ hQP
  have : Q.LiesOver P := ⟨hQP.symm⟩
  obtain ⟨R, hR, hRQ⟩ : Nonempty (Q.primesOver (𝓞 E)) := inferInstance
  have : R.LiesOver P := .trans R Q P
  have hd := Ideal.ramificationIdx_below_dvd (R := 𝓞 K) Q R
  rw [h R hR (R.over_def P).symm] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- In particular, the period field is unramified outside the ground exclusions. -/
theorem unramified_period (hx : ‖algebraMap K ℂ x‖ < 1) (A : Budget.Data x) (p : Block k)
    [FiniteDimensional K (radicalField x p)] [IsGalois K (radicalField x p)]
    (e : 𝓞 K) (hex : Exclusion A p e) (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hD : (A.D : 𝓞 K) ∉ v.asIdeal)
    (hm : (p.m : 𝓞 K) ∉ v.asIdeal) (he : e ∉ v.asIdeal) :
    Unramified (periodField x p) v.asIdeal :=
  (unramified_radical hx A p e hex v h2 hD hm he).of_le (period_le_radical x p)

end TorsionFields.Ground
